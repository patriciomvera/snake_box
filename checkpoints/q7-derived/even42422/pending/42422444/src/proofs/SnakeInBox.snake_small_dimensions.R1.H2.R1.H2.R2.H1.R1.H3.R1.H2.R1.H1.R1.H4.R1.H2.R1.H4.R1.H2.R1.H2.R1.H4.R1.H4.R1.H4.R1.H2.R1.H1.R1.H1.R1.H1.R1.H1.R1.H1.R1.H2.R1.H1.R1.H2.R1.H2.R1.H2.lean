import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26617 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 837761900606865448) (lf 286731) (lf 286731)) (node (lf 128104447402149) (lf 10335035418) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416017) (lf 7305658335394219212826) (lf 5436416017) (lf 5436416017)) (lf 3326211)) (node (node (lf 25840603766799) (lf 1080976068271767587) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 738665113867026440) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901657) (lf 13556596786) (lf 8120901657) (lf 8120901657)) (lf 3309863)) (node (node (lf 1252047979033067543) (lf 6346436649659320827928) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091037) (lf 6051225688587089690638) (lf 16980091037) (lf 16980091037)) (lf 66528037642281) (lf 3375457)) (node (node (lf 1302559) (lf 7527109338470707314718) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8187691028) (lf 1663051) (lf 1663051)) (lf 68727597867093) (lf 837759150552727568))) (node (node (node (lf 9740205152083657228297) (lf 918828887084204067) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 130304812884133) (lf 13557309514) (lf 130304812884133) (lf 130304812884133)) (node (lf 1522266157712302146) (lf 891797396802551834) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3211535)) (node (node (lf 113811198828687) (lf 1135026961187029059) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 7453376393276635529224) (lf 1515577) (lf 1515577)) (node (lf 52232909905995) (lf 13556990026) (lf 52232909905995) (lf 52232909905995)) (lf 3359031)) (node (node (lf 48929945346069) (lf 7895918118056491204636) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548473) (lf 9530458126) (lf 1548473) (lf 1548473)) (lf 8255266891) (lf 3244397)) (node (node (lf 270367) (lf 8043618178033072422952) (lf 270367) (lf 270367)) (node (lf 129207314784459) (lf 84672461881366) (lf 129207314784459) (lf 129207314784459)) (lf 1135041812513849524) (lf 774708756306296856))) (node (node (node (lf 5033385995) (lf 900818892459933748) (lf 5033385995) (lf 5033385995)) (node (lf 3288719405) (lf 639585915219591176) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230484) (lf 134151425392676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3277079)) (node (node (lf 82209907429036952849072136) (lf 7379400270195359711248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 675616913275142156) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 1062964968028782642) (lf 8389369947) (lf 8389369947)) (lf 3260743)) (node (node (lf 50029859676187) (lf 6863008536317934354460) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 909809593067159572) (lf 1630279) (lf 1630279)) (lf 130307900154029) (lf 3424633)) (node (node (lf 10773132750418941878306) (lf 8043618184630142189620) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15906480331) (lf 747680009703178262) (lf 15906480331) (lf 15906480331)) (lf 16711884985) (lf 1134996726496591896))) (node (node (node (lf 9887797112474236461066) (lf 927843788759089210) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686377) (lf 6124994647185017716744) (lf 16174686377) (lf 16174686377)) (node (lf 14564384967) (lf 8707809048879858073636) (lf 14564384967) (lf 14564384967)) (lf 3522845)) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 9396240396) (lf 4094124061) (lf 4094124061)) (lf 1056863) (lf 3359055)) (node (node (lf 8043618172539944263818) (lf 8043744272225569259548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12101532535098593320968) (lf 90168141053972) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1695919) (lf 3539325)) (node (node (lf 100066833784994) (lf 1098966828892192776) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027448519) (lf 8560181045397803286550) (lf 14027448519) (lf 14027448519)) (lf 16980541676) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 954855490918711336) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 11006148641) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948559) (lf 115459056353306) (lf 16174948559) (lf 16174948559)) (lf 3514795)) (node (node (lf 43432789794827) (lf 1135019264605519939) (lf 43432789794827) (lf 43432789794827)) (node (lf 134153036538020) (lf 8560036922513145774088) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885015) (lf 16375513138) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 118208171548823) (lf 7822194189957278826520) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 90169483231246) (lf 4228309039) (lf 4228309039)) (lf 1621361843598065704) (lf 3490145)) (node (node (lf 34636696870927) (lf 8855274911780210950174) (lf 34636696870927) (lf 34636696870927)) (node (lf 58829979623499) (lf 1062958370958917652) (lf 58829979623499) (lf 58829979623499)) (lf 1675405039931916340) (lf 927831143100301328))) (node (node (node (lf 110512261243017) (lf 981879287706239020) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 15838576673) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 133605361361107) (lf 9003056027753991962650) (lf 133605361361107) (lf 133605361361107)) (lf 3440913)) (node (node (lf 927837191354318991) (lf 1135043456478969976) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 8560199052099731406856) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 14093860946) (lf 50033349713947) (lf 50033349713947)) (lf 3522875)) (node (node (lf 84628054252200188107210772) (lf 9297870667660967264284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515681) (lf 78073513263118) (lf 1515681) (lf 1515681)) (lf 1941613) (lf 3441009)) (node (node (lf 1319071) (lf 7379508371979579588652) (lf 1319071) (lf 1319071)) (node (lf 1053955576194228362) (lf 8559982887014198624278) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1990839) (lf 837759151089598488))) (node (node (node (lf 10403045515) (lf 963869287243235380) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 7305550239107557474312) (lf 3288703017) (lf 3288703017)) (node (lf 16443449557) (lf 945846087204618276) (lf 16443449557) (lf 16443449557)) (lf 3424537)) (node (node (lf 114908697059465) (lf 6198817656675055681552) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232307) (lf 693631311784656908) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820701) (lf 1099008059235991602) (lf 6241820701) (lf 6241820701)) (lf 3424585)) (node (node (lf 50031738707979) (lf 7600896313666168111132) (lf 50031738707979) (lf 50031738707979)) (node (lf 1468220762355195970) (lf 738675003700232212) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 139104127393965) (lf 3539321)) (node (node (lf 99517413531813) (lf 8043708259921224646714) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432077) (lf 115458787917846) (lf 14027432077) (lf 14027432077)) (lf 67627146502203) (lf 774708756574732316))) (node (node (node (lf 95118293049483) (lf 981886979388497978) (lf 95118293049483) (lf 95118293049483)) (node (lf 1378133375302656034) (lf 675614719083724808) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14430134423) (lf 11140481062) (lf 14430134423) (lf 14430134423)) (lf 3473695)) (node (node (lf 1243039678521868309) (lf 6198808653873847435288) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094009373) (lf 9002902897670079692812) (lf 4094009373) (lf 4094009373)) (lf 1777825) (lf 3227987)) (node (node (lf 15944730714125) (lf 6346436652957855711262) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512009) (lf 1098969576328445972) (lf 13490512009) (lf 13490512009)) (lf 13577380161132188794928) (lf 684626310546522128)) (node (node (lf 31338833174565) (lf 891801246301208588) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 1098960780638715926) (lf 113813078204559) (lf 113813078204559)) (lf 1056893) (lf 819744752982736926)))) (node (node (node (node (lf 22541666230281) (lf 1116985077504344104) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 11141390374) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432081) (lf 10335764506) (lf 14027432081) (lf 14027432081)) (lf 3227913)) (node (node (lf 9961593097067841052682) (lf 981901277938794580) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 34638307680295) (lf 115457848393736) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 127556637229126) (lf 14564368537) (lf 14564368537)) (lf 3457327)) (node (node (lf 819742003801809042) (lf 6198817663272125448220) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 516153) (lf 8560036925811680657422) (lf 516153) (lf 516153)) (lf 136904835670185) (lf 3195235)) (node (node (lf 86441664369572614550798350) (lf 7896125284738862252062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 58829174300683) (lf 1098989367538040852) (lf 58829174300683) (lf 58829174300683)) (lf 139104664576213) (lf 1116971880478695440))) (node (node (node (lf 109962438312073) (lf 1135001675037114412) (lf 109962438312073) (lf 109962438312073)) (node (lf 1360121175547961358) (lf 1319034) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 981902380739747986) (lf 7305658340891777351716) (lf 981902380739747986) (lf 981902380739747986)) (lf 3178773)) (node (node (lf 26939175854093) (lf 6346364587667236257808) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639513) (lf 1044909888528777224) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 134156257230956) (lf 120410684874907) (lf 120410684874907)) (lf 3440961)) (node (node (lf 828750302635278472) (lf 6862963500321660567580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 614467) (lf 909805198242299918) (lf 614467) (lf 614467)) (lf 68727060930605) (lf 3539313)) (node (node (lf 1335331) (lf 7896017206044386557996) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 738672805616582678) (lf 59928551710733) (lf 59928551710733)) (lf 13872528070710125068344) (lf 927825091357073432))) (node (node (node (lf 15944059559947) (lf 1135006073083625524) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 747672307484491784) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 7453376408669798318116) (lf 52232641470535) (lf 52232641470535)) (lf 3244315)) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 91268860657676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087639) (lf 8707773038774536716358) (lf 6376087639) (lf 6376087639)) (lf 3260747)) (node (node (lf 10404369013426501148682) (lf 8855274910680699322396) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13826064583) (lf 1044919782924828692) (lf 13826064583) (lf 13826064583)) (lf 1135037413930401964) (lf 3277179)) (node (node (lf 98967590576290) (lf 9150566947541339553850) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535523139655) (lf 10067329046) (lf 44535523139655) (lf 44535523139655)) (lf 1702428286225432634) (lf 837755297094647836))) (node (node (node (lf 774704907479523466) (lf 1135009369000796218) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538661834773) (lf 7748326140072920563720) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401685) (lf 127554489745446) (lf 5973401685) (lf 5973401685)) (lf 3195173)) (node (node (lf 10182981059645553180693) (lf 7379400274593406222360) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12685107373) (lf 891790796242714638) (lf 12685107373) (lf 12685107373)) (lf 876579) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 6862963501421172195358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638077641) (lf 14093533204) (lf 15638077641) (lf 15638077641)) (lf 16175177937) (lf 734173610343907344)) (node (node (lf 57727112241161) (lf 91270269943828) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 7453223280784909303834) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 981874339568369694)))) (node (node (node (node (lf 1188972293469110281) (lf 810742495423397932) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 1318962) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8855378520966094717072) (lf 1098962979258777626) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195149)) (node (node (lf 87420906365067) (lf 981902377450422358) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107859607) (lf 9127804936) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150562459341049888920) (lf 115462277578826) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227955)) (node (node (lf 963870386419851410) (lf 7379409283991684235292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499761) (lf 115458251046926) (lf 499761) (lf 499761)) (lf 136355079848104) (lf 3342691)) (node (node (lf 87971601793174) (lf 8855419026968287068190) (lf 87971601793174) (lf 87971601793174)) (node (lf 99740291179273090748661770) (lf 127551536955412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104664330421) (lf 702645109250031640))) (node (node (node (lf 1812045835) (lf 927837191689322542) (lf 1812045835) (lf 1812045835)) (node (lf 11879702671) (lf 1044946175029739594) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 111061680865316) (lf 1744981) (lf 1744981)) (lf 3293461)) (node (node (lf 44533509398537) (lf 7895891089861657165840) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622839) (lf 675616911396077580) (lf 16711622839) (lf 16711622839)) (node (lf 14698496154) (lf 945864778902454322) (lf 14698496154) (lf 14698496154)) (lf 3547567)) (node (node (lf 972878685320454280) (lf 6715398554930970476572) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14228750536) (lf 747680004065902612) (lf 14228750536) (lf 14228750536)) (lf 13429734148749316948012) (lf 3342709)) (node (node (lf 1351843) (lf 9297969755648862617644) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802504204) (lf 91269531746326) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16712114393) (lf 981874339165716504))) (node (node (node (lf 42333143965709) (lf 963870386754863158) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 1044909887320129544) (lf 16174686383) (lf 16174686383)) (node (lf 12617996333166656798742) (lf 7748542328248197529636) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3391773)) (node (node (lf 14161207443) (lf 7600833256674315042832) (lf 14161207443) (lf 14161207443)) (node (lf 1532058) (lf 115458116829196) (lf 1532058) (lf 1532058)) (node (lf 6376054815) (lf 8707908146763358076998) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 120407194820755) (lf 7600977378459460927516) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729259986953) (lf 891802890870751252) (lf 57729259986953) (lf 57729259986953)) (lf 1974447) (lf 3416479)) (node (node (lf 1324087979945549858) (lf 725156514947497992) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12322848423588720623630) (lf 1098960780235522070) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 68727732019293) (lf 954852741669879836))) (node (node (node (lf 918828892453732493) (lf 1080973869248479267) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538661720085) (lf 7453223270889304653832) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 945847186716246054) (lf 8120901717) (lf 8120901717)) (lf 3326245)) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 6124994650483552600078) (lf 12685058205) (lf 12685058205)) (lf 1990819) (lf 3539287)) (node (node (lf 87971467575436) (lf 8043564129339985739806) (lf 87971467575436) (lf 87971467575436)) (node (lf 15638012041) (lf 999444) (lf 15638012041) (lf 15638012041)) (lf 2007283) (lf 774708755769425936)) (node (node (lf 89464347826477860678565896) (lf 10805755926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465169) (lf 9002749782979330211866) (lf 5436465169) (lf 5436465169)) (lf 3260675) (lf 774711505823563816))))) (node (node (node (node (node (lf 548875) (lf 900812295390167080) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 10805788698) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965201) (lf 10335174682) (lf 7583965201) (lf 7583965201)) (lf 3350935)) (node (node (lf 43432789811215) (lf 1080976071694614604) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 91268592222216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103972048106303450790821912) (lf 14093533234) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326247)) (node (node (lf 1252047979033116695) (lf 6420223625954293252120) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341815) (lf 84671925010446) (lf 4228341815) (lf 4228341815)) (lf 62129453998121) (lf 3408225)) (node (node (lf 17044242358287) (lf 7600896314765679738910) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 909835981346619412) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867061) (lf 900799095143424016))) (node (node (node (lf 92919001391241) (lf 918828892922937388) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 14093533217) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522266157846519874) (lf 8707773014585280905242) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3244303)) (node (node (lf 783713206245908618) (lf 1117024659922944112) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655849) (lf 8560181037701221892104) (lf 3825655849) (lf 3825655849)) (node (lf 52232909840411) (lf 127557442535506) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 31337759285257) (lf 8043492070646436053020) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548465) (lf 945833992576712718) (lf 1548465) (lf 1548465)) (lf 1941739) (lf 3285391)) (node (node (lf 270365) (lf 6641611587432091074604) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 7305604289999667413014) (lf 120410282221707) (lf 120410282221707)) (lf 2040051) (lf 810737553325326360))) (node (node (node (lf 9597722763) (lf 918833290969448500) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 5534662808028219293704) (lf 3288719401) (lf 3288719401)) (node (lf 14564368595) (lf 11006853156) (lf 14564368595) (lf 14564368595)) (lf 3293463)) (node (node (lf 82209907429036952849055752) (lf 7600761199080276983824) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 7305586270103599759372) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 1098993765584617522) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 32437539397643) (lf 8043600157037493141532) (lf 32437539397643) (lf 32437539397643)) (node (lf 47834058006599) (lf 1062931982679457812) (lf 47834058006599) (lf 47834058006599)) (lf 139104396091597) (lf 3449251)) (node (node (lf 1315075283132653602) (lf 8043618185729653817398) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 13758980237) (lf 10066739222) (lf 13758980237) (lf 13758980237)) (lf 1121530463204868280) (lf 1134990677303123992))) (node (node (node (lf 9887797121270329483274) (lf 954865386523361338) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 82472499068936) (lf 16174686353) (lf 16174686353)) (node (lf 14564384919) (lf 945846089889234980) (lf 14564384919) (lf 14564384919)) (lf 3359007)) (node (node (lf 46732801155093) (lf 7600977371862391160848) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 945832893065084940) (lf 8389107771) (lf 8389107771)) (lf 761937) (lf 3457359)) (node (node (lf 8043618171440365453450) (lf 8855419025868775440412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14027399367) (lf 11140382740) (lf 14027399367) (lf 14027399367)) (lf 131957100495022) (lf 3383707)) (node (node (lf 100067236438178) (lf 725157614727577612) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912858267791) (lf 8707754997987748134934) (lf 114912858267791) (lf 114912858267791)) (lf 139104597409980) (lf 756694358199435294)))) (node (node (node (node (lf 1335443) (lf 963862690173468712) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 1044925284308811812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448465) (lf 127553684439066) (lf 14027448465) (lf 14027448465)) (lf 3547567)) (node (node (lf 43433863536651) (lf 981897979403911246) (lf 43433863536651) (lf 43433863536651)) (node (lf 1098981675520925860) (lf 9127215112) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 999474) (lf 14564384921) (lf 14564384921)) (lf 3506477)) (node (node (lf 100615985488019) (lf 7896026202248525037592) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 738668407570071566) (lf 4228309023) (lf 4228309023)) (lf 136905372803273) (lf 3514795)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 58829040082955) (lf 1098987168514752532) (lf 58829040082955) (lf 58829040082955)) (lf 1675407238955171892) (lf 963859940119330832))) (node (node (node (lf 92369178460297) (lf 1080958476085461027) (lf 92369178460297) (lf 92369178460297)) (node (lf 1062952877965025420) (lf 15839010924) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120410819158163) (lf 1044919784133427226) (lf 120410819158163) (lf 120410819158163)) (lf 3457297)) (node (node (lf 927837191354310794) (lf 5756068777307456864272) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 9002920909869565952008) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 129757942218856) (lf 67626072694811) (lf 67626072694811)) (lf 3350935)) (node (node (lf 84628054252200188107210760) (lf 6862945485923151052828) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 7453376396575170412558) (lf 1450145) (lf 1450145)) (lf 62129722712141) (lf 3457393)) (node (node (lf 1319069) (lf 7527082324569524437036) (lf 1319069) (lf 1319069)) (node (lf 1053962173263995018) (lf 9002704744784033169430) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1761463) (lf 900809545872900120))) (node (node (node (lf 13624270987) (lf 981883685752750132) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 7748272096877392019464) (lf 3288702993) (lf 3288702993)) (node (lf 134154915848402) (lf 1044925280483164196) (lf 134154915848402) (lf 134154915848402)) (lf 3473689)) (node (node (lf 114910844559503) (lf 6346391609265000529936) (lf 114910844559503) (lf 114910844559503)) (node (lf 67624059232283) (lf 90169349013516) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369933) (lf 129750560243762) (lf 8389369933) (lf 8389369933)) (lf 3457353)) (node (node (lf 10404368998033204142090) (lf 7822257242551085383708) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1468220762757849154) (lf 10334978068) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1135039063399416012) (lf 3187075)) (node (node (lf 810742502202319010) (lf 8043735281518988918842) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906480269) (lf 127553416003606) (lf 15906480269) (lf 15906480269)) (lf 1702428837122228314) (lf 810737553593761820))) (node (node (node (lf 112710479126669) (lf 1080966176089964602) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375436873762) (lf 6051225685288554807304) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14430036119) (lf 108862791794726) (lf 14430036119) (lf 14430036119)) (lf 3490079)) (node (node (lf 10182981059645553180693) (lf 6346382606463792283672) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8389107757) (lf 891789700221157388) (lf 8389107757) (lf 8389107757)) (lf 1712289) (lf 3277139)) (node (node (lf 33537051025429) (lf 6862945487022662680606) (lf 33537051025429) (lf 33537051025429)) (node (lf 128107132035271) (lf 409620) (lf 128107132035271) (lf 128107132035271)) (lf 13577380161131920359472) (lf 734170311808974864)) (node (node (lf 22542605918217) (lf 1098966829160628236) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197967) (lf 90170288537626) (lf 13893197967) (lf 13893197967)) (lf 1056889) (lf 837759151492251678)))) (node (node (node (node (lf 40133852274697) (lf 1134999476013858856) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 11141128230) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 891797393312727066) (lf 16174948553) (lf 16174948553)) (lf 3260681)) (node (node (lf 9961593105863934074890) (lf 1117009266760155220) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 30239992635415) (lf 127552476479496) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 129755660517446) (lf 16711885001) (lf 16711885001)) (lf 3506479)) (node (node (lf 963857191877664914) (lf 6346391615862070296604) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516145) (lf 9529868302) (lf 516145) (lf 516145)) (lf 136355549880520) (lf 3228003)) (node (node (lf 86441664369572614550765582) (lf 8043699237328807100446) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 58829979607051) (lf 1044950569250865172) (lf 58829979607051) (lf 58829979607051)) (lf 139104664576181) (lf 1134986279256350736))) (node (node (node (lf 900812294652559497) (lf 810743601377476654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142112670088899641358) (lf 1056890) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1089988771796639890) (lf 7748380198661611896868) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3195157)) (node (node (lf 26939175854089) (lf 6715299469142098378768) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 6051171644292049518604) (lf 12416639157) (lf 12416639157)) (node (lf 14698561738) (lf 15838691436) (lf 14698561738) (lf 14698561738)) (lf 3473729)) (node (node (lf 972865490711134344) (lf 7600833263271384809500) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 680003) (lf 8560235084195285319694) (lf 680003) (lf 680003)) (lf 62129722466349) (lf 3178869)) (node (node (lf 303139) (lf 8043591158634331406380) (lf 303139) (lf 303139)) (node (lf 12249124504285802504266) (lf 7748371183765775745046) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 13872528070709319761976) (lf 954852741401444376))) (node (node (node (lf 42332338626571) (lf 837769597188259894) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702701) (lf 9126969352) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 8560181053094384680996) (lf 47834326425623) (lf 47834326425623)) (lf 3277083)) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12617998490) (lf 9395650572) (lf 12617998490) (lf 12617998490)) (node (lf 6376087631) (lf 9002920943954426413126) (lf 6376087631) (lf 6376087631)) (lf 3293515)) (node (node (lf 102815008792731) (lf 9150422815860589019164) (lf 102815008792731) (lf 102815008792731)) (node (lf 14362935495) (lf 1062934181702746132) (lf 14362935495) (lf 14362935495)) (lf 1135039063399170220) (lf 3309947)) (node (node (lf 1368103) (lf 9298140900131284402234) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 909809593067388950) (lf 43435743043599) (lf 43435743043599)) (lf 2072701) (lf 900809546141335580))) (node (node (node (lf 918820095555379338) (lf 918844280247222307) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 8559982879317617229832) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 129753513033766) (lf 5973401673) (lf 5973401673)) (lf 3227941)) (node (node (lf 1237015) (lf 7526974227183351070744) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 1044913185855012878) (lf 12685107357) (lf 12685107357)) (lf 194620672196642) (lf 3359063)) (node (node (lf 85837127663781805736280076) (lf 7527046288075924013086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027399305) (lf 15570108436) (lf 14027399305) (lf 14027399305)) (lf 16175177905) (lf 756683904920084496)) (node (node (lf 57727649128485) (lf 270356) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465229) (lf 7748371185964799000602) (lf 5436465229) (lf 5436465229)) (lf 3219847) (lf 981871586225709086)))) (node (node (node (node (lf 1188989885655154697) (lf 837764099630121004) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318390243469) (lf 13288128545) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8560181047596826542106) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 96217938927759) (lf 1080983768276009050) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639127) (lf 1044909887320375304) (lf 12416639127) (lf 12416639127)) (node (lf 1794139) (lf 127556905664586) (lf 1794139) (lf 1794139)) (lf 3277107)) (node (node (lf 1253401) (lf 7526983236581629083676) (lf 1253401) (lf 1253401)) (node (lf 466993) (lf 127552879132686) (lf 466993) (lf 466993)) (lf 1925227) (lf 3211625)) (node (node (lf 87971601793166) (lf 9150566932148176764958) (lf 87971601793166) (lf 87971601793166)) (node (lf 99740291233316286277107722) (lf 1099008059235991572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1135043461982863572) (lf 734173610880778264))) (node (node (node (lf 5033271307) (lf 981880387217866798) (lf 5033271307) (lf 5033271307)) (node (lf 11745419407) (lf 76974940848136) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 115459727441956) (lf 51132995624981) (lf 51132995624981)) (lf 3326229)) (node (node (lf 82208726765350394861289480) (lf 5829873768000938803216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 9395404812) (lf 12416622761) (lf 12416622761)) (node (lf 120410617757850) (lf 1044943972181000242) (lf 120410617757850) (lf 120410617757850)) (lf 3162439)) (node (node (lf 1269787) (lf 6862972507520915324956) (lf 1269787) (lf 1269787)) (node (lf 1671368) (lf 10066509844) (lf 1671368) (lf 1671368)) (lf 13429788191944845393964) (lf 3252619)) (node (node (lf 1368227) (lf 8043618180232095678508) (lf 1368227) (lf 1368227)) (node (lf 14027432139) (lf 7748380190965030502422) (lf 14027432139) (lf 14027432139)) (lf 16712114361) (lf 981868287690825752))) (node (node (node (lf 42334217707533) (lf 981884785264377910) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 1098953083653881864) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 8707773020082839044132) (lf 119311441748167) (lf 119311441748167)) (lf 3440925)) (node (node (lf 14161240211) (lf 7895981161854204739600) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 127552744914956) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 1098987168917782598) (lf 6375989279) (lf 6375989279)) (lf 3440973)) (node (node (lf 6862900449933387776138) (lf 8043699236229295472668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12101460473106039095304) (lf 945846087204503572) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16174932143) (lf 3441021)) (node (node (lf 1324087980348203042) (lf 74775447896072) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12322848423588720590862) (lf 82471559774230) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727732019261) (lf 963859940924637212))) (node (node (node (lf 1171471) (lf 1080973872671359048) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7748371176069194350600) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 1044926379994791974) (lf 5973385241) (lf 5973385241)) (lf 3162407)) (node (node (lf 47832447049751) (lf 6198817661073102192664) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 82472901722126) (lf 16980091061) (lf 16980091061)) (lf 16242262178) (lf 3211609)) (node (node (lf 103364831715482) (lf 6863008537417445982238) (lf 103364831715482) (lf 103364831715482)) (node (lf 128107132035209) (lf 108856349179924) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547) (lf 783715955024183312)) (node (node (lf 97318121824421) (lf 1062938032812687382) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448841) (lf 738675009471676442) (lf 5436448841) (lf 5436448841)) (lf 3285391) (lf 783718705078321192))))) (node (node (node (node (node (lf 141841429446666) (lf 918826693899681832) (lf 141841429446666) (lf 141841429446666)) (node (lf 101716168319113) (lf 891801247240732698) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 108861986488346) (lf 14027448525) (lf 14027448525)) (lf 3449251)) (node (node (lf 43433863553039) (lf 1135019264605519907) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036562613) (lf 747672308289945608) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 15570108466) (lf 14564384981) (lf 14564384981)) (lf 3522857)) (node (node (lf 87421443301523) (lf 6641602569237720039448) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341807) (lf 7748326143371455447054) (lf 4228341807) (lf 4228341807)) (lf 66527500509225) (lf 3440993)) (node (node (lf 34636696870935) (lf 7896044219945569435678) (lf 34636696870935) (lf 34636696870935)) (node (lf 58829174317131) (lf 945864778902454292) (lf 58829174317131) (lf 58829174317131)) (lf 66528305913909) (lf 900809545336029200))) (node (node (node (lf 110511187435657) (lf 927836092177694764) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 14094180434) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410953392339) (lf 8560235090792355086362) (lf 120410953392339) (lf 120410953392339)) (lf 3375377)) (node (node (lf 927828394321764490) (lf 1135039055815114787) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 9002902895471056437256) (lf 3825655833) (lf 3825655833)) (node (lf 67626341195803) (lf 129756465823826) (lf 67626341195803) (lf 67626341195803)) (lf 3359035)) (node (node (lf 48929945329673) (lf 8855148809891132719132) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548449) (lf 1044913185855258638) (lf 1548449) (lf 1548449)) (lf 15906726091) (lf 3375473)) (node (node (lf 270361) (lf 6715425585324827770924) (lf 270361) (lf 270361)) (node (lf 1053962173398221003) (lf 7453178242589612261398) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2040023) (lf 810731500307120152))) (node (node (node (lf 10403029131) (lf 927840490224205876) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 6124958618387998687240) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771155) (lf 891802890870865956) (lf 134704738771155) (lf 134704738771155)) (lf 3326231)) (node (node (lf 79724190736521) (lf 7895909104260166680592) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 6051225687487578062860) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 115456908869682) (lf 6241820749) (lf 6241820749)) (lf 3342663)) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512367419458) (lf 1098960780235292692) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 139104396091565) (lf 3473785)) (node (node (lf 1315079681179164706) (lf 8043681238323460374586) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 130305886871693) (lf 108861718052886) (lf 130305886871693) (lf 130305886871693)) (lf 68727732002907) (lf 734173611149213724))) (node (node (node (lf 9887797121271134789642) (lf 963872585778118714) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 7305586267904576503816) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 9003074047650059616292) (lf 14430134471) (lf 14430134471)) (lf 3408159)) (node (node (lf 46732801187861) (lf 7896125277042280857616) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 7453376395475658784780) (lf 4094074909) (lf 4094074909)) (lf 106390194915959185433296928) (lf 3162451)) (node (node (lf 8043618172539877081226) (lf 9150566931048665137180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14564270279) (lf 945847186716147732) (lf 14564270279) (lf 14564270279)) (lf 1974385) (lf 94568939282476)) (node (node (lf 1384489) (lf 9395511308) (lf 1384489) (lf 1384489)) (node (lf 14027448463) (lf 9002902903167637831702) (lf 14027448463) (lf 14027448463)) (lf 16980541628) (lf 783715955963707422)))) (node (node (node (node (lf 10872832138) (lf 981877088682983464) (lf 10872832138) (lf 10872832138)) (node (lf 8560118005452542083208) (lf 1098968479837356068) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432137) (lf 129752707727386) (lf 14027432137) (lf 14027432137)) (lf 3178761)) (node (node (lf 43433863667727) (lf 1135020366734786638) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 108860778528776) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 111063962566726) (lf 14564368585) (lf 14564368585)) (lf 3522861)) (node (node (lf 118209782145171) (lf 8043618169236979400728) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 8560027918612425900046) (lf 4228243487) (lf 4228243487)) (lf 136905372803241) (lf 3539297)) (node (node (lf 52231030431771) (lf 9297996769550045495326) (lf 52231030431771) (lf 52231030431771)) (node (lf 58829979639883) (lf 108859839004692) (lf 58829979639883) (lf 58829979639883)) (lf 139104933028083) (lf 981874338628845584))) (node (node (node (lf 109961364504713) (lf 1080958479508570156) (lf 109961364504713) (lf 109961364504713)) (node (lf 1062952877763625100) (lf 16375513121) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 133605361344659) (lf 91270471270436) (lf 133605361344659) (lf 133605361344659)) (lf 3490065)) (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 8560235080896750436360) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 134155988795496) (lf 67626072629275) (lf 67626072629275)) (lf 3375425)) (node (node (lf 84628054252200188107194376) (lf 8043537106642709839900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366442483872) (lf 891790799732785166) (lf 103366442483872) (lf 103366442483872)) (lf 68726792478765) (lf 3482023)) (node (node (lf 1319065) (lf 7600869300864496861228) (lf 1319065) (lf 1319065)) (node (lf 1053962173398212746) (lf 6125057705276382412822) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 136355683942582) (lf 918817891968114712))) (node (node (node (lf 13624369291) (lf 1080962877555081268) (lf 13624369291) (lf 13624369291)) (node (lf 3288670225) (lf 9002650693891923230728) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1062939679261081636) (lf 1761367) (lf 1761367)) (lf 3490073)) (node (node (lf 6493974569610265067656) (lf 6862900443329807499280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 7748371178268217606156) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241755165) (lf 134148606820402) (lf 6241755165) (lf 6241755165)) (lf 3195211)) (node (node (lf 10404369013426501156891) (lf 7896044218846057807900) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 118211393167559) (lf 84665750994964) (lf 118211393167559) (lf 118211393167559)) (lf 1135039063399415980) (lf 3219847)) (node (node (lf 94569275629730) (lf 8043744288718243676218) (lf 94569275629730) (lf 94569275629730)) (node (lf 1062963875027697804) (lf 129752439291926) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1702428837122228282) (lf 819744752848519196))) (node (node (node (lf 112711552868493) (lf 1116994973108994106) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 84671522357256) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 111061815083046) (lf 972895731106496662) (lf 972895731106496662)) (lf 3522847)) (node (node (lf 1243039680132481045) (lf 6715317487938654404632) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107741) (lf 9529622542) (lf 8389107741) (lf 8389107741)) (lf 14497218720) (lf 3293523)) (node (node (lf 33537051025421) (lf 8043537107742221467678) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912455614601) (lf 13288128532) (lf 114912455614601) (lf 114912455614601)) (lf 111225898279994892218925104) (lf 684626312694005776)) (node (node (lf 57727112241189) (lf 9529729038) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165199) (lf 738675004639838234) (lf 13893165199) (lf 13893165199)) (lf 1056881) (lf 927831144039825438)))) (node (node (node (node (lf 40134926016521) (lf 1134999473396146216) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 1044926383820439590) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 945840589646479386) (lf 14027399313) (lf 14027399313)) (lf 3293449)) (node (node (lf 9961593105864873607183) (lf 1135023665269669972) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 11437260579666835947542) (lf 129751499767816) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564270233) (lf 134153707094086) (lf 14564270233) (lf 14564270233)) (lf 3162419)) (node (node (lf 963870386017198226) (lf 6420178592157042720796) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1056831) (lf 108861181181966) (lf 1056831) (lf 1056831)) (lf 136355549880488) (lf 3260771)) (node (node (lf 87421577519247) (lf 8043708244528061857822) (lf 87421577519247) (lf 87421577519247)) (node (lf 99740291233317385855918146) (lf 1098993765584617492) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 139104933028053) (lf 1134986279256612880))) (node (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 909835981346619425) (lf 97318524477583) (lf 97318524477583)) (node (lf 1089990970819895442) (lf 11006263332) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3227925)) (node (node (lf 26939175837705) (lf 7526956208386795044880) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 78074720927756) (lf 12416639145) (lf 12416639145)) (node (lf 120410617757850) (lf 16375562356) (lf 120410617757850) (lf 120410617757850)) (lf 3506497)) (node (node (lf 972878685320454294) (lf 8043555121041219354652) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14295867593) (lf 1062927585573175310) (lf 14295867593) (lf 14295867593)) (lf 68726792233005) (lf 3277173)) (node (node (lf 319523) (lf 8855247897879028072492) (lf 319523) (lf 319523)) (node (lf 12249052440094493458444) (lf 8560027923010472411158) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 113643749955257345633878072) (lf 954846689523949592))) (node (node (node (lf 24740957888523) (lf 900819991971561526) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702697) (lf 74770146295816) (lf 11879702697) (lf 11879702697)) (node (lf 12617996333166656897094) (lf 8707755005684329529380) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3293467)) (node (node (lf 7674638256168252833928) (lf 6641602564839673528336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1540283) (lf 108861046964236) (lf 1540283) (lf 1540283)) (node (lf 6376087583) (lf 909835984567877702) (lf 6376087583) (lf 6376087583)) (lf 3342667)) (node (node (lf 120407194837147) (lf 9297996768450533867548) (lf 120407194837147) (lf 120407194837147)) (node (lf 14362984647) (lf 1098962979258581012) (lf 14362984647) (lf 14362984647)) (lf 1974507) (lf 3342715)) (node (node (lf 30239724216359) (lf 88520082333708) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104534031) (lf 945838390623223830) (lf 52232104534031) (lf 52232104534031)) (lf 68727732084845) (lf 918823944650850332))) (node (node (node (lf 918828891648401546) (lf 927851479636181027) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 90169080578056) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 134151559610406) (lf 8120901719) (lf 8120901719)) (lf 3260709)) (node (node (lf 30238650343447) (lf 7600761203478323494936) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 1098956382188765198) (lf 16980091067) (lf 16980091067)) (lf 1990891) (lf 3424599)) (node (node (lf 85837127663781805736230924) (lf 8043555122140730982430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638143177) (lf 15838576660) (lf 15638143177) (lf 15638143177)) (lf 16175145169) (lf 756694357259911184)) (node (node (lf 57727112224777) (lf 108862456250388) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 8560027925209495666714) (lf 5436465225) (lf 5436465225)) (lf 3227907) (lf 1116979577060089886)))) (node (node (node (node (lf 1188989886728896521) (lf 900814488306286627) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304007577765) (lf 13288874054) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033618231379) (lf 8707755000186771390490) (lf 50033618231379) (lf 50033618231379)) (lf 3326221)) (node (node (lf 113810124972175) (lf 1117012565295038554) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282290327) (lf 1098953083654127624) (lf 12282290327) (lf 12282290327)) (node (lf 51133398212635) (lf 129755928952906) (lf 51133398212635) (lf 51133398212635)) (lf 3309875)) (node (node (lf 13745439023113) (lf 7600770212876601507868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1056817) (lf 129751902421006) (lf 1056817) (lf 1056817)) (lf 8255283307) (lf 3309929)) (node (node (lf 87971601760398) (lf 9298140884738121613342) (lf 87971601760398) (lf 87971601760398)) (node (lf 99740291233317385788735498) (lf 134148606820372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1135043461982863540) (lf 711652308504789016))) (node (node (node (lf 1812062219) (lf 819754099167117364) (lf 1812062219) (lf 1812062219)) (node (lf 96768768655502) (lf 8559919828922833928200) (lf 96768768655502) (lf 96768768655502)) (node (lf 64327135158293) (lf 127554355527716) (lf 64327135158293) (lf 64327135158293)) (lf 3162391)) (node (node (lf 82209907356971112272592904) (lf 6715317483540607893520) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 891789696731086860) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 1098987168514752562) (lf 6241869909) (lf 6241869909)) (lf 3211591)) (node (node (lf 17044376608779) (lf 8043564128240474112028) (lf 17044376608779) (lf 17044376608779)) (node (lf 1736904) (lf 82466727706644) (lf 1736904) (lf 1736904)) (lf 139104127639757) (lf 3375481)) (node (node (lf 1351717) (lf 7600977387255553949740) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 8560036930209727168534) (lf 130306155323595) (lf 130306155323595)) (lf 16712016089) (lf 1116982327987077144))) (node (node (node (lf 42334217805837) (lf 900822190994817082) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 74774978134024) (lf 11879686289) (lf 11879686289)) (node (lf 14564384979) (lf 9002920925262728740900) (lf 14564384979) (lf 14564384979)) (lf 3473693)) (node (node (lf 115459056910483) (lf 9297933711458680799248) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124085) (lf 129751768203276) (lf 4094124085) (lf 4094124085)) (node (lf 778333) (lf 1099005860615454824) (lf 778333) (lf 778333)) (lf 3457357)) (node (node (lf 8043492070650799079562) (lf 8043708243428550230044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101532535098123534344) (lf 1062939679260966932) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1925327) (lf 3473789)) (node (node (lf 100617059377319) (lf 9127075848) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448523) (lf 7453376400973216923670) (lf 14027448523) (lf 14027448523)) (lf 114852675792889672121417788) (lf 981874339434151964))) (node (node (node (lf 25839664226315) (lf 1117002669690388552) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025317) (lf 8560027915313891016712) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 8707755006783841157158) (lf 8120901705) (lf 8120901705)) (lf 3211559)) (node (node (lf 1252030385236410391) (lf 6862900447727854010392) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 8559964868217642598414) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 3359067)) (node (node (lf 846764701413228684) (lf 8043600158137004769310) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128107668906121) (lf 127550328553492) (lf 128107668906121) (lf 128107668906121)) (lf 1990867) (lf 810737552788455440)) (node (node (lf 101716168335525) (lf 1098966829831716886) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448785) (lf 91269800181786) (lf 5436448785) (lf 5436448785)) (lf 3293443) (lf 810740302842593320))))) (node (node (node (node (node (lf 1204363) (lf 927833893154439208) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 747687708901818404) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448521) (lf 111061009776666) (lf 14027448521) (lf 14027448521)) (lf 3482023)) (node (node (lf 25840603750411) (lf 1135019267223158860) (lf 25840603750411) (lf 25840603750411)) (node (lf 134152768102564) (lf 7453232278088559411208) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384969) (lf 15838576690) (lf 14564384969) (lf 14564384969)) (lf 3391789)) (node (node (lf 100615985504407) (lf 7527046284777389129752) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 6125057700878335901710) (lf 4228341791) (lf 4228341791)) (lf 1621357445551554600) (lf 3473761)) (node (node (lf 52228882915351) (lf 8043618172535514284062) (lf 52228882915351) (lf 52228882915351)) (node (lf 43435877294091) (lf 1044943972181000212) (lf 43435877294091) (lf 43435877294091)) (lf 68727329169461) (lf 918823943845543952))) (node (node (node (lf 110512261177481) (lf 963864889196724268) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 15570108449) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 118211795902611) (lf 9002956948562189631514) (lf 118211795902611) (lf 118211795902611)) (lf 3408145)) (node (node (lf 927837190414786698) (lf 1135039058432458864) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 891787501197901832) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 134154512400466) (lf 67626072694859) (lf 67626072694859)) (lf 3473723)) (node (node (lf 84626873552489231146975240) (lf 9150296715071022415900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515697) (lf 1098956382189010958) (lf 1515697) (lf 1515697)) (lf 1925323) (lf 3408241)) (node (node (lf 270353) (lf 6862999537914772619308) (lf 270353) (lf 270353)) (node (lf 981897982156300426) (lf 7748326147769501958166) (lf 981897982156300426) (lf 981897982156300426)) (lf 2039991) (lf 819744752580083736))) (node (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 78074452492296) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 909817289648783396) (lf 16443416787) (lf 16443416787)) (lf 3408153)) (node (node (lf 114908697059469) (lf 8043483056850111528976) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 84671790792716) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 127551536955442) (lf 8389369941) (lf 8389369941)) (lf 3408201)) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468216364308684866) (lf 82471559544852) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 132507057627309) (lf 3506553)) (node (node (lf 1315079681447600162) (lf 8043699252721969889338) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 15906513101) (lf 111060741341206) (lf 15906513101) (lf 15906513101)) (lf 68727731871803) (lf 711654507528044572))) (node (node (node (lf 9887797121271134814221) (lf 981886984287633466) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1378131176279400482) (lf 8559964864919107715080) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 118211661586583) (lf 1062939680201080868) (lf 118211661586583) (lf 118211661586583)) (lf 3440927)) (node (node (lf 1243022086335823893) (lf 5829873772398985314328) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8389107765) (lf 8707754992490189996044) (lf 8389107765) (lf 8389107765)) (lf 1777873) (lf 3195219)) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 15638012103) (lf 1044926379994693652) (lf 15638012103) (lf 15638012103)) (lf 13577380161132188991568) (lf 138549404860483)) (node (node (lf 26940786663461) (lf 10805673996) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 891795197779296278) (lf 13893198023) (lf 13893198023)) (lf 16980476092) (lf 810737553727979550)))) (node (node (node (node (lf 1122313) (lf 1080956280485314600) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 11140382753) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948557) (lf 134150754304026) (lf 16174948557) (lf 16174948557)) (lf 3211529)) (node (node (lf 9961448981879765196810) (lf 1135020364117164099) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339772796967) (lf 111059801817096) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 115462009143366) (lf 16711885013) (lf 16711885013)) (lf 3359023)) (node (node (lf 118209782210711) (lf 7896125281440327368728) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 91268994875406) (lf 516157) (lf 516157)) (lf 132506789159081) (lf 3162467)) (node (node (lf 86441664369572614550798358) (lf 8043681222930297585694) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 50033081278475) (lf 1062960569982205972) (lf 50033081278475) (lf 50033081278475)) (lf 136905641320661) (lf 1080943082922598416))) (node (node (node (lf 109962438246537) (lf 1135001672419213347) (lf 109962438246537) (lf 109962438246537)) (node (lf 1433647) (lf 999457) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 747687701452734500) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3522833)) (node (node (lf 9346855575561) (lf 6198790635077291409424) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 8707908112678497615880) (lf 8120639529) (lf 8120639529)) (node (lf 104575551798932480008470554) (lf 15570255976) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3408193)) (node (node (lf 119307280507017) (lf 6641602571436743295004) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 8707773007988211138574) (lf 581699) (lf 581699)) (lf 68727060930637) (lf 3506545)) (node (node (lf 1319057) (lf 7822230229749414133804) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 90170020102166) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 927831143637172248))) (node (node (node (lf 1155085) (lf 1116991674574110772) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 738665108095533064) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 90168141168676) (lf 48934106587159) (lf 48934106587159)) (lf 3522841)) (node (node (lf 7674566190327676371080) (lf 7526983229984559317008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 738667312890281996) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 7748542346939895201862) (lf 8389369885) (lf 8389369885)) (lf 3244363)) (node (node (lf 10404369013426366930954) (lf 8043618171436002656284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 117661570236615) (lf 891797393312530452) (lf 117661570236615) (lf 117661570236615)) (lf 1080994218401956012) (lf 3244411)) (node (node (lf 98967322140834) (lf 8855419042361449857082) (lf 98967322140834) (lf 98967322140834)) (node (lf 1695823) (lf 134150485868566) (lf 1695823) (lf 1695823)) (lf 13946297033705294348346) (lf 837759151358033948))) (node (node (node (lf 112711552966797) (lf 1135009371618508858) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661834789) (lf 7305604282303086018568) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 115459861659686) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 1243039680132513813) (lf 6862891440528599253016) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107381) (lf 78068681179150) (lf 12685107381) (lf 12685107381)) (lf 876611) (lf 3342675)) (node (node (lf 85835946946058649289785356) (lf 6641602572536254922782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119310502125705) (lf 13556596756) (lf 119310502125705) (lf 119310502125705)) (lf 16175177961) (lf 734172510832263184)) (node (node (lf 26940786663433) (lf 10805690382) (lf 26940786663433) (lf 26940786663433)) (node (lf 936862535504150670) (lf 7305649328194964455450) (lf 936862535504150670) (lf 936862535504150670)) (lf 3162371) (lf 963859941058854942)))) (node (node (node (node (lf 40134926082057) (lf 810742501865848876) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 409633) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948497) (lf 1044919782925025306) (lf 16174948497) (lf 16174948497)) (lf 3326217)) (node (node (lf 9961593105864873598986) (lf 1135023662652096579) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437260579666835849238) (lf 134149546344456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711884953) (lf 13288554566) (lf 16711884953) (lf 16711884953)) (lf 3195187)) (node (node (lf 963870386419859607) (lf 6862900449926877265948) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 499769) (lf 111060204470286) (lf 499769) (lf 499769)) (lf 131957033337000) (lf 3309923)) (node (node (lf 720663361889681550) (lf 8043744273325080887326) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 99739700883462732043010058) (lf 115456908869652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905641074869) (lf 734172511369134104))) (node (node (node (lf 1006739467) (lf 837765199141748782) (lf 1006739467) (lf 1006739467)) (node (lf 11879702695) (lf 909835985037639750) (lf 11879702695) (lf 11879702695)) (node (lf 1089990970954113170) (lf 108862657576996) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3277077)) (node (node (lf 44531361882121) (lf 7600743184681767469072) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639129) (lf 639588116256112652) (lf 12416639129) (lf 12416639129)) (node (lf 14698561690) (lf 909835981346619442) (lf 14698561690) (lf 14698561690)) (lf 3522881)) (node (node (lf 7969822190145161576584) (lf 9297933718055750565916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14228750536) (lf 693636807732150292) (lf 14228750536) (lf 14228750536)) (lf 13429788193594314408012) (lf 3309941)) (node (node (lf 417827) (lf 9150395803058917769260) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 738672810448420886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712114409) (lf 963859940656201752))) (node (node (node (lf 24740957921293) (lf 927841589735833654) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 891787497707831304) (lf 11879702673) (lf 11879702673)) (node (lf 12617996333166656897046) (lf 9002902910864219226148) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3375389)) (node (node (lf 10403111059) (lf 6715389541134645952528) (lf 10403111059) (lf 10403111059)) (node (lf 12617998490) (lf 111060070252556) (lf 12617998490) (lf 12617998490)) (node (lf 6376054863) (lf 9002956972751445442630) (lf 6376054863) (lf 6376054863)) (lf 3375437)) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 11006148628) (lf 1646665) (lf 1646665)) (lf 1974479) (lf 3391869)) (node (node (lf 1324083581899038754) (lf 134151224172660) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 100948774286038799349235726) (lf 1062931982679687190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727732084797) (lf 927831143905607708))) (node (node (node (lf 918828892453707914) (lf 981894680869027912) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 738665109035188232) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401625) (lf 11141070886) (lf 5973401625) (lf 5973401625)) (lf 3309861)) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 5682272792713718054926) (lf 12685058221) (lf 12685058221)) (lf 1925283) (lf 3473751)) (node (node (lf 103914386186381) (lf 6862972508620426952734) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564270217) (lf 16375513108) (lf 14564270217) (lf 14564270217)) (lf 1085497268139327664) (lf 774698303698001936)) (node (node (lf 89464347826477860678582280) (lf 10066599958) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965263) (lf 8707601877799440515098) (lf 7583965263) (lf 7583965263)) (lf 3252619) (lf 1134993975838007326)))) (node (node (node (node (lf 1188989886728962057) (lf 900814494413422636) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 13556596769) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522263958689046594) (lf 9002902905366661087258) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3162383)) (node (node (lf 113811198713999) (lf 1135026963804553306) (lf 113811198713999) (lf 113811198713999)) (node (lf 101167352037526) (lf 74774978379784) (lf 101167352037526) (lf 101167352037526)) (node (lf 67626206978075) (lf 134153975529546) (lf 67626206978075) (lf 67626206978075)) (lf 3326259)) (node (node (lf 31337759301653) (lf 7822131141761518780444) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788214909369626001440) (lf 134149948997646) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 7315742795) (lf 3342697)) (node (node (lf 1318945) (lf 6641602578033813061672) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 6051225692985136201750) (lf 120410416455883) (lf 120410416455883)) (lf 1117027414004367540) (lf 756694357796782104))) (node (node (node (lf 5033287691) (lf 837768497676632116) (lf 5033287691) (lf 5033287691)) (node (lf 1450033) (lf 8707493781512778776584) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 129753378816036) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211543)) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 82472767504396) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 1098989367538040882) (lf 6241869901) (lf 6241869901)) (lf 3227975)) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 1736908) (lf 891795194289242132) (lf 1736908) (lf 1736908)) (lf 139104127639725) (lf 3408249)) (node (node (lf 29140078370853) (lf 8043618181331607306286) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 9002758787979561713686) (lf 114912724082829) (lf 114912724082829)) (lf 16712016057) (lf 1116976278525206552))) (node (node (node (lf 9887652997286160605194) (lf 918836589504331834) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879653521) (lf 6051207670890045292552) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748119) (lf 909817292870205476) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 29139004497941) (lf 7527091316375616405520) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 134149814779916) (lf 4094124077) (lf 4094124077)) (lf 778321) (lf 3490125)) (node (node (lf 8043618172539944263826) (lf 8043735265026314502172) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 99135754527527676485877768) (lf 1098968476816801812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1925295) (lf 3506557)) (node (node (lf 95668787273890) (lf 10805641224) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912858300559) (lf 7748524306153106620438) (lf 114912858300559) (lf 114912858300559)) (lf 114852675792886373586534460) (lf 1134992876326117404))) (node (node (node (lf 43431850270731) (lf 1135017065582231619) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702859460773) (lf 9002749773083725561864) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 13288128562) (lf 5973286937) (lf 5973286937)) (lf 3260711)) (node (node (lf 1252047977422454807) (lf 8043492068447412797464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 675618017618608142) (lf 16980091053) (lf 16980091053)) (lf 66528037642313) (lf 3318163)) (node (node (lf 103364831715468) (lf 7379535385880762466334) (lf 103364831715468) (lf 103364831715468)) (node (lf 8560262142083443769480) (lf 129749620244500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007157) (lf 819744752043212816)) (node (node (lf 92919941079177) (lf 747686059164614682) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965257) (lf 747682203894595610) (lf 7583965257) (lf 7583965257)) (lf 3318163) (lf 819747502097350696))))))
set_option maxRecDepth 524288 in
private def p26617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139237dc70509c91ad638184e48d671c0427244838df6120a18fc6b5063d1806359831e800b1804002441f8666107a211c3330845063e0d0818e832306840c840c1834e0302684c1b71a1109a60db826883b306d40ec41d7836a075a1a5c32f0695064e0d081929b8b06bc6e74db5835e37126d9c1ad1b650b9e1738db49b5b069c6d64dbb898636ea6c3c5ed1b0d35d60d98d749a830aec6a040d5835e0352067c1af019d03360d780cc81a706bc06940d1835e03420bcc1ab02f105f60d5817c833b06a40ce419983520662670c5ed19c104e60d68138826706b40994135835a04d20efc1bb03bd07860dd81e083c706ec0f141cd837207320e5c1b9039507460dc81d0833706a40cd4d53835e3732384c2fd0e111ade18f84e51aa61ada356c6ad063d379e18f86b90d6d37960ca80a49bc70fb41aa4de18086031403a4ddf8a42147464e4dd38092374a68ec03f1a391a0e19786828d1f1d8c3474ddd99da19c2341c1b50d05345e0db8d16868f33c41a3466f836619ba2fac03d0be91bde371872d0ded071e0d981c68ea31c8c3a8426b836e09aa35ec74d0d7a35fe19783468cdf071c2798d7f0cdd376e0b4894e8d370cbc34d81da9a0706dc6814d93836e364a6ecc2310cd61c2c3494dd781ae065408c4cf3865e33ca6eac67d03b1374e0ca80aa8e331c642794d2d836a34b2311c083010a25e22fac183012e00142fa86229ba3164427d4dcf84ba03426e6c41704c6034a6e5c3010bcd35862028d609b931034276456b8bda15aa6e3c1ad021206726e2c41501a116662cc85e482ff06ac0bf4dc385da17726e0c4871b7f101c2764dbd8a16143401743fb87f60ee26ddc1a305c205140b84db988ee03dc0944db7834e016426681749b6b17a426385870bbd2dee13a827b16f518ae158848109ca18ac0944db3891604d2341c68303b136c61e1804700e536be397862d8e1618b26d6c251080602fa6c7c0451b1d197e385865e9b5715e427d466d866a166a305c60b0cd934be697856c9b53068c096865902e1362e0248d8a9b33069426780df1b3136560d28d949b4f15ec2cd4da581ae368e022800c8d630c7c09586b10c931d0c3244da18d620c7a6b8cd71063d367e0d2812d0186367632487430c511a8e30586a28d431d8c350464d8e1619326cdc04b0019366617681749b0b160c6c24d9789ca18ae32487430e09181e303862a8cc71d8c3314d95825a19640ba4d93859e340a6c8c1ff039d099e0da8266839f06e40e7474186f20cea317c60b0c5d181618f86b10c0a1d042d8470f8e1e13ca32cc6590eb2191a395c6070e55363e06d800c9b1b1d14365c72d0d951ca639486050d920d82342c60b0d09362e06b800c9b1301340064d8784a2100c2b64d8585ce177a3abc7590ead360e2bd84fa9b030724145464f8c16193a6bfc74b0e1d35f6198803f07311bae21185f9800a1bac39185f89af70074693c67b0c1b1d2c30646838d06349c1a44d7988ce0d526bbc0db009200326bac27b038d357628685c2926f356c6ae42eb85d60b8c16f893685d724c417589549ae711d42f582a706120c7c2d98d719a9e1ac26a6cd4d02e935be02280749adb0be40bdc1ab02f535ae17c81ab02ae05ea6b4cd5f0969338e1938ce282c31234225415f82c2001c0af4d67880e3564276839f1acb123419f4d63882615da6b0c39f07dd1abe357831e9ab3101c6ac84ec9abf12e42184d5d83c6081a6adc1b90376081a6acc36507dd355e02280709aab11d46a64d538c161c326a8c1dd053d353e30287409a9b139432c87590e0534fe69f816e8d0f1d643434709835601bc0be46098c121c242724d4b85d6132c29a821907721a2c36fc70b0dbd18fe3a6863e9a93318c2548c5e9a8f05446a2c6e90ca31cec3284d438a22170a6a0c1c905ee0a0a098c1ad026134fe32f831f0c121ad247dc1a9035a23ea69eca190659347e68f863e9a77147c5ba4137835a125409b4d39835a04da0cbc1a9032d34de36786e89a6b1cec31146a58ec61a92699c7590cb134c62f6856b1a5f0c7c395872d0d651d3e39d874e8de71d8c37946e18ec61b82696c67d03ad1c4638884f29a5719fc320c7230c811a6e34d83468d871bfc3614d299a1619ea301c6030d05349e30186c48be717cc19786bd0695348e1998d228c431d343104d1d865e0f4c68e469b8d861bfc34045fb8d3617ec692c5f90009348e1a584231a431af468fc74d0dcd347628f8cfc8d9f1cec36745ef8bde001233cc6030cf1346e1e1833e88430ccc2104cf7800a33dc0e346318e9618c20a7c03902d2053a376c6ff0dd91c5627984210e2a346639186ea8cfb13cc33e874d0e21345e199842304d6345637686ff0d39340e2798d0304d5344e0b480ee9a23339c34b426784ce1a5c2f9867d03b1343e38a84f29a1b1a54685c74b0cdd342613a82689a0f09dc682c4f304d2340e38a8d018e461a6a2fac73b0be933fe0628043014d33f6675839c8da71bfc36945f787361b3c2fb8cfb8bea0012675cceb0d9d33e667686cc99df33bc33e45ff89e61c5c2fec5ff0bfa001267bc66f0e9617ba67ac043001933ce1a58cf18d7a33be2f985f18be20012676c74d0d7933ae2fb87138e2613ca674c467086d339e3a6867c83b706d40ed4ce5836e099a671c1bb047933861ff824f0a0615aa66fc1dd0411) (q (ReplayFast.packedGroup 6 0xbdc0e745538c3e088400081b709e21afc36788a50a9a154c29283af07323202452c61f0442221617d81d0910306dc0da81e318d120ae10081e08d4f0d5c1ac835118fd1a2634486a6904320ac44088210a622212415c82b0a6614bc417482b905614d4452461f836606dc61a40938002024c00e860d0c3d3c7e1ac8f1d823a007a738c4951ce13c6e2438dc89e330d942764f17821e067278ac6c30c2a35fc00e83cf015a029a789c1b7023604740888bc29e23080428c4f0f8c761bba50cc1b714313c361a683ee93ff06bc0d68f0c93e327fc0b489f09e1b07fc0154f0b88a6348a784c2d502b53c1e17d85430b320cfa782c54d1e070bec2f244ef89e213bc2f8464582060d2c30cc6450d89018e031801d0c1e1862780c521095a0e7267ec33119f933be0da829319dd378602180c51bc201cc77fc2fd02f53bf606c84690afa10ca6a1c2c31a853bee34382169df3041c09a4ef78152029c0878049033139de1e08e769deb0bfc2a485e69de7125c16281389de3098c06a4eef890e125408a4eed892e04d2775c46b06a93ba624b85c29dcf0f2c19d4ee58ade158a771c07700e6097406942898ade153a143c28906420a1a770c2f905093afe75f899c92ab05044aa4edf806e17f276ec3cf1afd3b6e0ff81e09db307940e74ed79026203c29887f89dab190407e497592b6264c09f89c692e3244c4ba814512e13b4e062802c9da305cc767cdad0c0e1972766c2b1090216cc765c56b0e561d126eac1b51ba93b260f881d69d8f15ac6d780c09d8b0a4c6724ec386ae35fa760c0491bc93afe4e9813f12cd3af61ce86cd1d7718840494eb980820e72675cceb07293ade6a786fa9d6b343c759cd0119c93ac628181c29d5f012c0554ead809a12c41d54eab930a25ec07c88fc9afb011c1e183a88d7b0f4c35e8d7c9d530fb41a84ea788960cf2752c1ff00613a8e22684229d4307b40eb4e9f83fe073274ec27b0389345668a82689d3707b40e18d299a52075a2fbc3310bed395e0f28e569d33148c27d4e978d8635fa74ac677038517463a885d09d2700f42fe4e9182160662747c1b909f53a360db84f29d17129c2114e89836a1c4a743c2931a0537e601b8df89b0b00dc6c24d159a2a1082742c1c31d0719c467381d899df33bc0ec46bd8d7a1b32740c6170d8939fe1bf833a9cfb07fc0ef4e7b889a38ba73cc525008e0f141d44e778a4a0ea273ac1a70e021bec303864901820c6c0964e7385fa08aa738c029058204e2737c365067939b612b80d49bdf08bc6f7461d8c3a1b52735c28d03c139a630d8cfa9ccf02140604e6584a60732731c323064e0a12730c25b0455397e0cc80aa9cbb0bdc129832c9cb7103c2bb4e59892204d272bc26d039d38d60ec81e51c6a073a72ac411005d37ce6768df29ca708040ef4e519bda1cca13ec27d039d393e22683529c9b0ebc19f4e4b889a0d2a724c3790679391e21c84349c8b0f847134e4387c20dac1a8474b87a61d2a6fac42f089a37d23a5c74b1afd390622683489c7f111c19e4e3d83e2076271dc447067d38e6361834a9c6f0a640f04e3584da3392719c357066d38c61ce8d37084138be3618348840708dc10181de9c5b10f420f4e2b88721082714c2b10d6d389e1b183509c4b07ac0e14e23880a0cea710c66b063d33e667c839c9c3f0d9c1a94e1d875e10e419f4e1b867a386624284ec9c2f126c2114e1584ea071a709c3571c2310e419e4e0386920d5c701833c9c1f03140174e0d86b20d220e5c1ff03951d363a684f29c170cec19f835708720d24690841e9c1317f4703c69d19c938160ca80a29c0710e420f4e0184fa07f40e74dff99ca038c20f4dfd84ee33926fdc23703f6077a6fcc0af00c537de1e98cf29beb0cf46f9c357069137c60fa81c29bdf0a340f14ded889a0f3c1aa4deb8dda19da6f4c23b03bd35461398d509b9f10f413b8dcd883e34546724dc3845e36e62b285629b0b02bc67d861b00c535466728d4d9a1a071a69fc2f10455341e34886008ec70ccc0024759837236923a6c6ed083d1d2e1cc83570e870ebc19d473b86d200b239ac3b107311cce25484228e5b0f4c1a547238ad21c8639587008e37068c6a64717834634fa385c1b71a0d18ae0d2862a898b06946dc43fb898a0fea37fc5e91b851ae62f58d848d570ad46a845b58bd616d22d9c5eb0b6505ce0d1817282e3068c0b8416f834605ba0bac1a302e902ee0d380ba817b069c05e45b18bd616c20e1c1b303850d16197834486930cbc1a441c5836607120e0c1b30381030e0d380c2817f069c05f45678bda159a2b6c5ed0ad904b60d2812c825306940944127834a049a095c1a50255177e2f485de8bbb17a42ee439986620e621cdc33107350e5e1988396872b0cc41ca439d86620e722b4c5ed0ad11aa635c86a88d1b1ae434646618d721982335c70b0cd5001635580048d3f1aac34f46458d56191231dc6ab0c751876355861c8c2f1aac30b46558dfe1952321c6ff0c8518e637f86388c2b1bfc30a46e38e5a1b8a36ec72d0db91a4639686908d131cb434446f58e861bd2378c7430de11b263a186c88db31d6436c46fd8ec61bf2386c7230e69194e39186528c6f1c8c31b47078e761c8230dc73b0c35120e3a684828e0b1d3438d460f8e9a183a381c74b0e6513ce38b84f289cb1c3427247018e0e) (ReplayFast.packedGroup 6 0x154279cc14504d13cde1b483529e6b1b541ce4f338452208a798cf1b06793cbe27a84369e5b0f0c1d34f2988860cf2790c46506a93c5622f84309b7f149c1d647158c6e19d2368c3330e2912d624d8dbf08363c5425a8f21000600d40d581af00e201cc1e583af03520c9419582270372362c5108a2b13f2147c05283cf072a1b4468c842308a60fb450e4f219cca3c566df849b1e420f3c1cf8f151e5210e421086e719da3cae761833a8be717cc3734f299e420e7c19f4f27842a070a78acf151e1200d473e8a1c9e433c5401a81af03520294784cf0913cd3c560d781ab1b613c2601b89ee9b9f114c1498dce9d4b06bc0d480a49cfb06bc0d483e9014936fe6df81af035628942588a03007236c44f34e65944200fc4f74d0584e634126dfc1a903560c9401a8dbf144a38c606d8f089b7f28840208a0299d716dc2ce400393ce00ec51040018002000c2908cea9b4304a43248da09b3b0c1418f45fb8bf609aa4ecc1af035a0794008803313b134f604089e290f30aec718487589ea0bdc17d85508ed3088c0e8422d8956108a114c229064608b2366c2b3039d1afe12884030ad5187e1588481025636740604599856a09540ee820e843f12ac210421d891a12141a9421b8442087419641cb8436087c19640639b7e018c0ef861f1cca072a2a9c36506a513c617d85988133012c1f483a880c702646df806303c608d450c83ed07ce0f843c98d5906a508d62d58354839736fc0f0861f036e3c8427881ce8133072c30f80991b7e07fc366855303c1072e30f8dbf01321da435f81cb046a39f20e5c61f1b7e02640ff8769036e34f40e5822b018a3b6c01546bf8c3e36fc36680988217104c207833a80c736fc08581dd00c5154e30f81b7021607340e7821d09e30acc69e410b9b7e187c0db81fb03fa34f204cc1b7151636fc3b48c7f0c3e286411d8dfb03be394c0f281fd190a0d6443a871d0a0e159404c8c870a46158c1e78d7f0aa60cb204ccdbf0ed20e640d88873036e31fc30f8dbf0ed208ec7298c8506b206c400084f10a4e322c6408099079e35fc35f86cf02163c041ce800d1806129c7524099836e149c6408c8b18fe187c6df87690476394c642835903be07941cc8879015a0074308860d0d9e042c35d80ab01320d22085c001036e13c4024804318062b4c25683b1073502663b481b718fe06c404c800d02162f0c0cc84531d4b036c6414879873208ec05380a900920a740cc48758c3e06dc63f8dbf0ed208ec7298c8506b2077c0f28399000213c43698f15009601240218c8118062b4c43a8c8707620e6c2568c8a90eb06c429188738b5213ea40ec52707d60ea23b4cdbf0c3e28643b4878383fe3a7c73e81e10f06073a3b4c61f0ed206dc5898c7f1b7e28645458ea5039a07440fd8201190a0d6440e88731902149c1e1878f1af921ce13681b709e20f4c35e8d7f075e1aec03c833f0c62059c21c80ef16d520760db8b131aa6034c20a8411081621d443c8873103a0f4c2998c811cf2321a752c1b70c3e087c10d8ea51a793c96306801c9e47114c20f4ea58c3e36fc0fe8ea5039d1da630f8dbf0ed2073c7908ea51bf606dc69e4ea59b7e38c615981e08ed306dc63f8b1315a6187c6df8a191d4a3c8c3b48357151602bc00084f103ca07ec0fe8201003a321430886150c1a1b3c38e86bb0a0e35fc3a58565079e32042938e310ac53c8e6fd80cc9d4b07fc74f8e7d1bf6073c7528e5c90eb105420588749e27079400e4f1183c21e0e1598e5c8ed336fc30f81b70ed22a2c0ff802e8ed336fc30f81b7001e02bc3c18359190a08047888ef30ed13a967528edb856e0782752c02b1b6a3a92718c1dd00c60cb23b9c40b01a9072e0e582b31db51da605787690f06005c3b94dbf836e06d463448a589262206247833c905720bc27647939b82386a3c7c33f067612346df47778baa162a353c4a71c61025e25384208127074415d81cc80c7024c1e783230c3e06dc0da8c690d9a2a2c4408b13114a321c04b821305fe087c56980cd015e1e4c35381e10f0600040f2820100c6358c297878e8d4f06dc30f81b518d21b34545835706a231fc1ac8c8504023c8204bc1b70c3e06d463486cd1516024c1e7882b190a1a9c0db861f036a31a43668881162622946438f1305f20bec4158c8501260f3c1918a19012e3c840f28777015a01c403c804719020f4c63f882186a23c6c1aa4777836e2a2c00e86150e3a141c2b288210792034c3bb85310f25025e0db8c8716262a2c56980cd015e025c3bb87830a62358c3c74f1383a2187a452c8a5012606dc4408b130a46187c0da8c69044220ac36683cf0a9a15442b28f1318fe0f4c1e08c809e2706dc0da8c69190a2a2c1a881e106ae0794283871d0796185456980af003922060db81b5073231a2417c4870fbf121419e46cd83fe3c821ccc23b03c5025e41787df00ae1e4a049c1b7036a31a40f081b70c3e0e64440809315a6087c04b4093836e187c0da8c6903fe2a2c0f2822f04762c4c0578092812f0e640db861f03a20be404b8b6a873306dc0da8c690c3e080464281ff151628641ab835918fe0d441a9833b067a101470c4097836e187c0da8c6903fe2a2c0f2800109e2078c117823b1626024c05680af15a601e403883af000e011c64083990d9a183c310801f012e06047894f21839a))) (q (q (ReplayFast.packedGroup 6 0x265c34542ed8afe06bc470816d1376092c17689cf0bd204f40d6890d02be13a4194819f0b8627346ae850b134227141568997063d0c5e2bf81af11c205b44dd824b05da273c02b81ad121a13a419481ab138e01e418b897b0b86357428589d913410c5e0d788e107fa05b44dd8057049615fc19483250b06270414581bd1a9505b62bf81af11c213a4194832502da3afc0c3824d04a226844e78d5d12f6160c6c089c0830f05b475f81af11c206a44c380b905da273c2a389c707fa016418b8607017e02040418186862f06bc47080b902da3afc17689cf0a8e271c02c81ad121a0ca4192865d1b322704145822313cd0bb62f4813d035e23840d6890d0352261c0af80b90a5213a4194819f030a25ec2e189cd09fa361c3988de703830a942d3894082db04f40d788e1035a243405c85450a92273c4e38059099a05b432e81750382037c4e041c186520c94142416d835e23842018251017214a40b5c72b0ad104f60af81a9130e04f40d788e1035a243405c831706320ba40b682e502d60bb44dd89c113a615144e7853f002207044d0857f1a8114fe0d788e1080606b448680b90a5213a40618d9f0c5a11ec240872f139625ec2b684fd1e9907064dd80b90a7e27040d788e1035a24344338869143200444d085fd039219dc0e084fb0b262832697c251080634ba7b5c1ab035e231c4a7815f0172092c12889350a8a258a390c4030e42361a7b4c1a902be02e44cc8f6502823d9e3f589d09ecb266405c81ab1ec71f3c4e849998172057c0d481ab028a051c3e289d092c706a40d58963027e26624e8c5231b5525ee0af897b13a13afe0af81a903563afa4e1cd130c6217ba4bdc1a903563d8a4a0c15f035206ac4e1897b02822502755c7030b1538a602383aa8d531aa43b04e218afa119421b4dbf87d636fa51cc1af035200240524a0384a215a2391c25108061c8a4fec4811c5127ee2928047078a0eaa4e4c5b70a25000600085f682bf06a40d5815f140502e60d481ab02be02e45014477835606a40d688e708ee120449085a5124d176e327862f0bb526fe0d4834d07ce25fc27f8a3892cf0c340c6c559137d061e4e4855b137d0616128848105620bb40c2818d0316061c18f862d0c9a259a0c2c2ed099e100c128848105621adc2728189030a18bc6d681690c5527360d489870616169c4e149978c9a18b423f86f892c306a418185a712f9253639586be817302e451846f9802610042edc12d02d2030a2ebc00f06fd127e1bc81af035a00b2165c6ad0d420a5205cc1a9035606b416585a70b4a045c05c849f11fe175c09f8961128603ec4fc45d7835206b408b897d132e03e44fc449f835206b408b83250bce06bc0cf81ab09d60cac4c388e113a6253c48689cd138617a426782ed01f611dc26c82a5061627ec2ea89fd0b6e15dc4e7825108061ada05cc3250bce06a40cf81ad093e12ac25283150bb225542f480b9028223bc755898508ee115e37d86f508ad02e62f481a9035a045c0d7819f0356245c45f8941129a03d4152830b08ee115c4fd86f90de6176c32786ad0d6602e40954315835206ac2eb42cb864a179c0d481ab05960c542ebc147028a171c4944315835e06ac4cd83150bae23bc0a088bf08060fe44a889498aae25222ebc5d909020ac419285e712aa17a4252849f035e067c0d584eb06563adc30484fd0e8e15dc2d885d70d6e24e40a088bf04a2254249cc1af035223341288988862b0c942f389550bb224e418a499b835206ac4c5814112a525560d481ab12a924e60d781ab11de050418688bf1276100c2ac895091df06bc0d488cd08060fe44c48557130517660d481ab035a23bc0a088fc862b0c4c1888315094a127c0d4819f035613ac19584811d6e182427e87470e5e15dc2d885d50ad226240a0895085970c942f381af0352067c275832b035a17642bb89650596261c47089d3121a27444e785e905da0ac42408251080624e4317864f1bce06240c289679b5a05a409442cb835e06a40cf82cb059a23fc09f899b133a234c710899892cb06bc0cf81ab035a253c4b38965118e23e44b182cb059a38862f482b1090209442018de712731d2439885b10baa15a22ecc3250bce06a40d584fd1c420b3c16582cd0bb224e47b1c965027e266a49cc8ff035e067c0d585eb056212042d9873d0e8a1d24350872b1bce3d8c75b8f65027e136c26c8187118e25744b08295048a15842d589389ecb06bc0d488d30d7e09144cc855912f13d8e0d781a91ec604fc46986bf07f226642ab89949ec706bc0d588c70d7e0fe44b18a2b8aae25722ecc3250bce06a40d58f6112ce17645154f61827e133c4ce48ff835206ac0d688ff027e23e275bc5eb0562120475b85b29c4306bc0d4819f035606b44c388e113a6253c48689d10bd2133c15884810b661d143a3872b0d7e273c2ab89c909b60fe4304498d81ea0a94710819292ab25544c64f5f9e8a1b146bf4f5d8bf210827adc65102953d6615e8f57892204e27aac10f03313d4e23984d709c93d4601880d29e9f01bc0bf4f4d857e165c2e14f4b84ba03527a4c03d0009112622484ec9e8f0f041d54f45836a00127a1c29d07313d061a9840706a914b60d98d7504f613cc296858a9e7f0bdc1404f3d85fe094c1124d47845a12ac6a34f3b875610141d64f0784461da41e5854f1e0e) (ReplayFast.packedGroup 6 0x6ac48b81af119a0ac424084e909d626fc501872f0e62265c2ed85d712fd01e60d484df0a5213f403c856d0ade262203cc1a9094a06ac48b84c30a520c9439387570dfe17944aa40658066057c05c852909d20ca40d781a9035a01940a08145119a23f44c580790166350c2e18d5d12fe13f44c489391b0e1cbc0e08996816701940af8033028a050405c81a91ecd01e6019815f00ca05040d4814512d63da40af803300ca05140d681a9028223f40d788cd002209344c587eb017214a427483290356170c03c80b30186015c02c8971130215040b640b3835206bc466832909d2170c03c84fd035a23f4008824d0c5218b4364872f0ada2624285818512fd01e620184011312142c4bf40658066057c05c852909d20ca40d781ab01663d942e1807900ca176445f81270312100c20089510a1625120c4c1af035622fc4958011049a08640604127835e06ac45f892b0022093415681a9122e0ca427485c309fa14a40cf8325030606242b789510bda361c697872f0e621934342812703f206f413c828b127d0b362358352843306bc0d588bf12560044126832909d2170c27e86290c5a1b24397856d12a2142c4a2818588fe0d82032c32909d200cc7b285c309fa057c05c81a90356051c0c2891100ca15bc4924065835206b40d5815f0066051c47381af1176004412682ad0f8e052405c85291432067c2f684031b0e1cbc398862d0d0a030c0fc8d2519f618dc30d84770c9a0ab4304812d097e12f468981bf00c901e60af803301660ca42748f650b8613f405c852900f2350c16681af0356176445f895104322512166c32909d200cc7b285c309fa057c05c8529035e06a40d581ad028e22ec4738925123208662018d8708fe004c3944185806606a40d584d10b4a2482059c1a90356266c0a3892680f300cc2748329035601e44a98f651ab901e6019815f09d20ca40d481ab028e249c4cc8d5c8067057c05c84e9065206bc0d580330fba253c4638079049a09444968963016625ec4e88d5c816702e4019807902be06ac4a781af118e09444b180b3049a24b4122893d063606a449181ad11f212040c2812b01e603d43558942830b00cc03c8f6b1d7e06ac0d788c7049624d405c815f129e09444b1854712b6132c1fe8319063a06a44918529033e191c32487570df6177426d818512b9062e0c1818b1b2e04aa059c1ab035e231c126892d048a24f41258935035a23e4194832b001e004c05a80b312ae143c108820f044608ec4f1418789020ac4358407980f206ac01987dd017204f619280bb93a2179203cc1ab035200cc49181af118e061c4ae80790102158449e4079806606ac75f80bb098e257c0d4815f099625d426e894f05c617a403c8923060e06b447c81af118e067c09e4187835600cc75f80bb098e257c0d4815f099625d426e894f05c617a403c8923060e06b447c81af118e067c041813d931a250c2d3897b0562180430380c100260cd44ab40bb835600cc4a78ebf05c617a403c81a912460c1c0d688f9035e231c0cf813d030a257404184db131a27f405d41858356057c01987dd0aae15744b2816d8b4613ea09ec1ab0066253c17185e90352248c18381ad11f202e4294819f0bba1d846f382a5056202ee176894280f306ac019894f035e231c0af840307f228ac4b1403382be02e42948a19035e06a401988ff027e234c3f9816d030a04f418882cd060a25844bd848100f23afc7b086ff0eb61d743b086490c0e061c09685db025605a41fc85f50175061e0af8033027e06a40d788d311fe05b40c2813d062202e429482cd00f23d8475f86ff0ebe265c4c7875d0e560c144bc830312fa003c008896d0b3213f42878d8712c501e60af803311fe04fc0b68185027a25844bd8481035206ac1828979060625f40d788d305c202e4294819f00f2258c201818712e215244c98059099a0864397862d0dbe182405f83b707aa15844ca4219835e06a4469818d8806280a0c3c40300ae085c34586870c5a1c9c061856d001e004427e859912d901e60d481af11a606ac2a18545132601e402c89e6830b06bc0d4815f006604fc46980b9035617b42f48963133a150c2a2899300f201644ea416d835e06a40af8033027e234c122825112f215644b1413d8352057c019813f11fe04f415282b105da25f209ec03305c2067c30086af0e5604f40b6815f006604fc0d481af11a602e4294856912c6155c2ac8623132905b60cf803305c21abc09e86010e56181c0d781a902be04fc46980b90a5206ac05f805700b225c44ba85471406258a09ec1af0352057c019813f11a60b8405c852903560ff4201897512c6151c4b880571df500ce05c853f035a2434019897b0bd606bc47081a9130e057c0cf8325027a273c0c28218827b06a44c38967006625ec2f5831702da04f40d788e1017214a40cf81ab031a379c0c387611376015c4f580790a863afc26785de831b06bc4708245031900ce18b816d027a06bc47081ad121a02e429484e90652067c4e6859313ae170c27e8d2f139e357428589a1006600444f04593817214fe43389d0862f06b448682a505622504176c5a712f505b6192857f02da08662f289d282db0bb44bd85811396160c4e081ad121a0ac418b81af11c205b44dd8057049615fc09e815f017214a41948325051606f419a8219138a)) (q (ReplayFast.packedGroup 6 0x25165a980d7168524c622989311219250e08d80ec9283077c0f182b5042124fe62581f1185d24f60f68e9c92771b0c49cc4391d860ce249ac29d03c124c66908422923f09ec21e891e925b09dc076492b8d3e1d52494c3770671249e0fa86ff88fe1bfa492cdeb1d39248e08e827b087a07d448fc0ed0e2a3a7237cc453065e1be248ec3af1c6524662458132922f031476981c1838200ba47fc8ff005514e67588538922b114c1a545f388a617cc79145f98bf23c8a486c453069123fe0988135092a00ba47ec17b00e123e60208b0291df12dc1d648e1857e170a45fc38b162d19ce17c82f7117e0c8c17c82f701a601c229dc1c70a761c1c33948d39bba35fa466cd6b00ed231e3628348917f01dc208807090d30efc27647f39dfe01d23e3c36d00591e3e79d84ec8ebf0adc09a475d80e60bf403a475b84ae034a394c72915ea09cc5934757838a1d3675986748e9719e434f87208e5309d413d8aee8e4f09d439047238cee1a74390c1c503ca39ac672470d88b60d4a37fc67703891be637586ef0e651bae02080048dbf0f9c1aa46cd893638a235cc3e710420ea2358c04707ba0efc1d446af8c1a1aec1a446ab86960f3c70b83ac8d1b342c34a8d088d171b541cd468784ea3b12326c275038918ae315858a8c8f0ff438c438b8a422c821c4c38907163d72315c70d0ce918a631485210a3a2cba314cb310a3e2cd2311c4a70a421b422efc5af0b59176e22985d9859e12ac68b45d7896e00ca2c9c2cf095634522a4cb210a3a2c721a7c48b069d15161f38f208a8300fc3a5453f834a27f2285c1b71d6913be199874c830f06940c344df836e1baa26ec03f1bed133e0d28eb689970fd47a944c7836e3d22252c3631e31128e3c783a888ff06cc2fe44778bd618aa0c2c4050309057e128815e87fb0cbc7a243d5856a1b321dcc1b91e650ede01b84ee80cb1204032420d8a4a3d1a105c20d064e082a18ec3751e510c6606c8ce8862f011c79643158a463b92189c2b71df10c460208f00861f0bf47a742ed891e3d32175c04b1cf90a2e2498d4284f30b14774424b882e3bc210cc2c51dd907e6006802d01ae070616081348317102c06841898ade14520c2c407067505ae193829e82bf100c05f8daf140504f621e86d0824f0a740f140bb88fa13fc2d940b984a608f2059c2470ad501e612a81dd0479019615885b2806706a40d580b90a52057c0198079028a051c059806509ba137c269891d017624a417185dd0eba1cac0d581af035222ec2ab8a03124902ee0d481ab02be00cc03c8147028a02e43e2813c816706a40d58145028e1f1419280bb062901960d481ab02be01940198079028a06b40a388e7090206bc45d85eb017214a40cf8127061e0c1448a816b016624a42ee875f0c12100c2ac8924816702e403285eb02be00cc03c8145028e06a40d681ab11ce1204093830f02d606243468313035e22ec294819f01661c04395818b123607040c289708383016c10b418b816614a40d481ab031505ae0d481ab0f8a0c9426084bf097a24a448d891f0a7a37442f24127835206ac0af8065006601e40a281ad028e239c24081af117617ac05c8529024e1cc40b5897105be092c0c484e3098212fc494891b0317150c2b4892483131d8429481a9033e06ac27285dd016624a20b5c1ab035e06a445d819f02d613941fe84031236151c492416b835206ac0c4412780ca057c0198079028a06a40d681ab028e239c15881af117617ac05c819f02d625c40938189898212fc49485491235049e0af81ab035200cc03c8147033e01942f58145035e22ec0d688e7056205ac4b88481017214a40938929030b1514391892482d70b7c1258de6824f01940af803300f205140d481ad0356051c47382b1090206bc45d85eb017214a40cf82e30bba379c3af825104961824492897107fa151c48d40b3835606bc0d488bb07fa100c48d8543124901e6019815f016605040d480b91ece01e2059c1ab01723d8c03cc1ab0066057c03c81410bb202cc25f84bd1296062405c815f006602cc03c8141035612fc4a384bd129606bc45f812712a2100c12880650bb20ac42408529030a060c095816b0c9506260d58189128d06160d781ab117e100c12880c10c5a1cbc6c384ff030906260d781ab117e004c0c2c335128902ce0d781ab0066057c03c8141117e049c4a884d500ca176424085eb016602e2093c1af035600cc0af8079028222fc26a80650bb20ac424085eb017214a40cf8185024e24ac0c487010c121b743af81c11262092c0c589470a860bac35b830d0ab224ea0e0c185035614a419483250a8a255435c8d81127d062e0d781ab117e016c1dc41898066057c03c8141035606bc0c488be824f02e40af8033028206140d781ab117e135403285d9056212042f5819f024e06261fc8948830b06ac26084bf12aa150c4a34127802209340c584e50c5e030203cc1a9035e233403c8939048a15644bb4079806606a40d58917098606bc466806502be176415884810bd602e4294819f00f2049c27e856f0e422622093c1a90356245c0d788cd09d2067c27580b31312155c477855913061acc27289770dc218bc32785db010a0f6c37c800f06820dfc4bf40b38a52067c39140798352057c01985d900ca02e429484df0946134c2688983130a01e42ab89890352) (ReplayFast.packedGroup 6 0x386c0dd833d08723bfc13c8c7106d606e46168c7518d209d4508800b06a621246358f1918de114c5dc8f11051a339434a8d0b0e0616242d7851903ca25ac5b14f19863a13b213cc1bb04f20d44635836b18d206e46168c7504ea284477f8e1b0a7321044228343109109e60dd81b9185a31d46348275067a10e413c8d0b0e0616241438b631082141474e427983760cf429c84fd06d631a40dc8c2d18ea09d450884f900161a5477f884916c637f41468f11177203e42d682790f453c4608a849109d93bfe0dc82868a7306ec1b58a110f250dae77f81bb06d631c429c8f0f878e0cea29cc1bb001213dc29c8c6d1c460eec1d44539837631cc0d883310a3e1c6438986790e0e06ec63981b9185a1d0c19d83c915a208a429c8f01842a207a77fc1bb18d206e46168c7504ea002427b8407081a10541d48c6d06623bfc639851f0cde084c10a807515a13bfe27b840d08263bee2a7854b05fe17926a0c37106750dae1b8874303763bec2df8d4118d60dac1a8840508123bfa6a0c1bb18ea3bec2df8c69037230b413a85751dfe103420884050a2e35044208845068616944244d4183ca0cbc0dd81b9185a31d463482750362002427b8d4105060be417d80710a9a2b446398215038a1f243bc8d0b00a217ba77fc1bb18d206e46168c7504ea13dc421888305060bdc17d854f1046221c2988c729df715d477cc3710a253b661e1833a95e33b6455d4abd95e200dc55e4ef7806e2b2a778c04d17d50e9e20383a68e5b00fc3964eed865e17f2375c3310dd53ba61978f5e940706ec6d549eb940627aa3b1cf31067d06d60da87629dcb06ec6c748f9807e23e2059c3f701651ac629386b08a5b1cdc296434f892a0d3a762c037163d1d5e76287569db300dc5764ec584e62db2761c03d16353afe02386b884cf074413381cc9d7306e46d54eb784b60bfc1154eb5807a2c3a0dbc3cf074905460db81509d6718fc373842295eb06dc57a492b84d224ac2e74eb18376366a675c57919d523362b7851289bf001c46643918236045a1c6c453071a0e441c98f0a871b06dc679838d09bd392e7258c368d4b1a941684be79842035c5f34e93852638d2741c1a31d052d4e136826516a53a0e0d280e89cfb301406b8bc49cd712142d64e53839e07440fe81ca9ca306840d280fc9c971e0c5464e338bd2173270bc357121938562938daa9c1315e42db859a965f34043a88269165e173a6fbc51d1925379e167814e9b6b0e645764d9f895232826cccc970a4232326cbc03b158d23364fd83c5044623343b44d9384be034a6c6cd1f083d361e25486ef0daa394475c4d818a422f426bac56f0a2d099e13681e504cd35ae2908b789abb00c4016825f041135166a2814e9a9700dc55f4d439796035c6054d2f823a0402690cf0f083d345e4c38ce498c731642908c629a2332642908ca89a1b377c65945fb836e17ea67cc2cf1965315e1608d388baf06dc62b42d7864a0b5c2eb4cf184ee164a674c1e512d5332614e80dc8e9b1d344b54c578e961c620a8c4ab059e00f40c181511a490e9e20684b7074d312e5dc80d717f927fe2ae83548f0727fc3c14c2f807e2c3a611cbeb01ae2eba5d9c5790b6e167a5c9c3571e39043608681e096b7394c10081cf1e2207323bbc2770eed2d4e76c81d8968721e472e467d836e19f45a14b45807e2c6211ac3ed046a0e625a1c2930a16395c0ec495f836a257a35cc5270d712cd628f8ca0965f174c5974b31859e310a597c26d0b412c0613b8c568e9311ac6f146a38d461d2257ac2931c112bbe17782848bf70a4c2fd435f8b6636341af4a2b84ee142a4f5c9eb1845286608e80ec941b01046404a03808232721f1c3e309d927f60fa867712d507e60fc802e93d7010460649e38d0207624f0c51f16dd254e6f183ed04760e646f489e112a63bda4f0cde307da08ec1cc8de91dee009c1a841518ca6054204cc2eb013120860038de304760e641f68f5501550fa61678c96813302641f4882093b30d6408e81f1003d275e21e842093ab01041e9894f1e691cb61e98cf90e590e3e229838e922b245406d80d9173d24565f980d717650e3e19784f30d861bb448a8423071e17fa4e9cb3b01b22dc24e7cbc701ae301a4a5c94b167527365e780d9194d1b6e36486da93972d4406d8b92938f068c0d280e6938b036c5ad49c3994a036c6064143828609a2354c6a905a126664cc8b4a93830cbc678890c937f09cc5b749bb842a2f324cec3cf1c9525264a481ed0cf6342c4b5499b81b62ff24ccc0db16e1265e01b8b00932b2dac13d8c888a73085429c499384f633220d9c039036609ec4e1498f97b2035c60c498d9786035c601498b842a35d22fcc1b7065e17e24c4c90d1a423c8a4c3c6310d2926160158db50061260e13b8d128ec33434134464f8c9e1d824c0c43d1e451cc610a8e148d0b09d439141f799c207dc342873092ff09d41398b7692fb31cc10a8ad092f71a1c688894892f3188404849778d3a09a24bac1eb12e33a0c4b5496d8d02076a4b5c2730389259e13989658526258e0f58e8303892586159828092bf00f42ff495d98221474606495b8a3a364a4abc5af0a1125561978e9285d30ba40b9494983da25224a9c25f12812546062802a929f0cbc7a4494b81ae2d2a4a4c29303b1251e5a280d716a91aae36286ef0d55)))) (q (q (ReplayFast.packedGroup 6 0x13ac6a481af03563cc46ab83cd09f607340e88007035206b479982d5006627fc142811305d90a161948325084a169414242ed86520a7c21985ad05da144419d48d9835e06ac46c805d118527fe74f8f2d08ca27fa796c4eb04020f342748e7e9a9335240038f469a933cb40dc8f330afa35240064f4f8afa3cca7a6c04902b93d2607b8cf29a930c941958e8f0456352478c4f479e6238c47994f399afe3cd600286c49d1f148c7474f33864a0b5425980329c6306a40d583251c613cb60d781ab064a0cac1128f2d00e60114798c4b91e313cb6192832b044e0f2c11248e78bfa19da031c06311cd3b7e0318ede913f018c44f41b180c606c2323c0630c8d188e031862293ab018c4ea438f80c60e3a67bc06319ed25560318954929f018c4a749c180c62702776c0631dd91bae03186ea8df3018c37c413d80c604f21c4c063071117fe03185fe89bb018c26e46d180c61b4267ec06319f913be03184ee8bef018c2fb45f180c617c22f7c0630bdd33ee0318cfa9a4b018c692471980c61c62687c0631a1d1c3e031870e8e27018c38944f380c613ca388c0630e21001603180048beb018c2fa4cf380c633ca68ec0631a39281e0fa81f1140d36160318d849e5327bc03189e71b0a277a78cc033064a0b522fec0630bf93bfe0d781a90476028a000c0630a420002759c2c11b6539ce248813291c322944704e698c62286230cc6190691394624784329c6b122c24884329b4f07242d04d49808a011c25c4d29822a0662142cda705090f6e1a183da9a2f011c00649e383760a7a3d4c7a900190d1e3f5800c829712a40a5419f882e0d1a02fc05f0872067c19e833f06ee3722473cedf13c5017e02f89f7051a0a7450b8a0f11ce27ca68ac25b1ce5239e4738a091d0618cc31c8ce70d3a38d2473c2731a2e3a0a034cf5b0dd1017e02f8a23051a27cc728863d0c8218c43608e8308720cf41ab8369121a286a02fc28d142e34a468a805f13ee27cc1398a091b22073c50781e51ca2190433f81d880bf34546948a1700c6068c0d380d913e609cc50481b9001a074401a821300d2363c02689e5143e017c1988e6880d3345450b89f304e6282406c81b9001a34a413b8a2d03a2073c0d281a3034e06846a480691176008c473406985fa01a40be4d4981b2043c13c4d15851a345450b4d29942e0a341368d1593e606940d18d1701cd33c617c817e97ef073c5044bf18c623a0a509c30d0321227e19985fc910f10f4678488386e2145a437c1eb1a5207123a9cf3908411d3e3a78bfb17e6129c5f8474f9a9212b42558c588da70e7c25c46a19d66040a34ccbf70baa2fe22e6c3cf1ced172e0cc80a28a630c8c0bd436b82fe058a1a3c26301a10b862bd843484b3096419642978ade3bea13cc57b088e10ca0f9c4850f1d06c61ac834682cf06c413c84470a620dac27381851c4e11b40798439037631a43a78167093631bc68a8b6308421bbc34f8ce5060606e461686e50c6203bc17080ed054a342c5078a13052e1a8435681f318e20dc419d840f139107ce0f981c48a631d3c0dd8c69036209e42238c6f16c6059c24d843908421bbc34f8ce5051a1b9431880ed02360dac27c800b1e8204546358bb908a616b442485b705d90dae0d882790376284422442ef88160d420d8c33d037606c45088dc9067d0b1e44383b90a62220a0d8c27909f206e40d8859b0b3e0bec14082b30b5a121c19e41b18b7209e20b3c1bb16c606ec63b81bb037230b4634827306d610e40d886371a0203bc0b38268836306ec00484f705de0eac6368521066206c4687416782ce0b1a1b5c33f05df0dac0dd84f900163bfc21b8c6f075e284400484f705de1e3c6368c770b96129c290875311321b4c1ca83cf06aa31ac1a18dc910ed172e25385210b950bbe77f84f904f216e42d681bb18d20bbc146874f19ca31dc2e682c70d32372a3a7c1bb18d206e478c8c2c8d330dac0dd84f900163bfc21b8c6f066606c400484f70d3a1a643a7886f0b96148463683ad07d60f145878edf15a121be0dd84f900163bfc21b8c6f0012129c1068c6c8b9b3bfc27c82790b7216b4146836b037631a4004826b0d321d3c63b85cd0a421474636820d18e50bbe1b581bb113e0bbc437489f86d6227c0dd84f900163bfc21b8c6f04f2284400484f7037231dc16384a712c231b42dc878e86d73bfc13c81bb142213e40dc85d31e520dac44c8c77058e25842dc84ed081a10147a0887711160d0c63549618b3a16b417c89609e5306ec27c800b1dfe10dc63782791422002427b8f2910ca219c20e8c77094e218c6368f3b08913ca62e981bb05df0bbc63b4d0582ba0bcc16a42ef837613e413c8a1109ee0b5417782f10b4216742478d0518e6153420784ec9a0b06ec63484f900163bfc21b8c6f066606e461681b10a3a34145b142c7837631a40058009058e0b3c0b18bfc9dff06ec63481b9185a3bfc78cc27316c53bfe0dd8c691dfe3c64637844d0016002419e8b630872107c37286ef0c621a7c077826902ce0b1c0b1858917f93c6613c84f90016111c21a4eff8376284478d436b83763ca213cc1bb14223bfc13c836b1e313ca62e38c769e333c6c19f4eff837631a40dc8c2d18ea09d427c800b06d610cc637828716c610f44234589859e31da1b5c279091a0dac0dd8a1109d909e60dd836b1422) (q (ReplayFast.packedGroup 6 0x3e440547db904a0d0c41347d78fae216407a87ee8faf03dc07c87e88fa71f4c3ed83430fad1f6607180df0fb10aae2c282ab0b61264e27c800b132527a6143853893cf21641a1885493bf095411e49bd9c4608424c9c48d090e10ca4c8c3e1042125ce1e5833e92d30cc42ff4959837606e40078013002221043fe8511041522a607280e30f2d225645488950b0a2142499c00b0012219c0a083469243203c40884ff1005244612d8d5a921f0bd416a4907989a319413b8b5c92072fe413b8b48920311a40cc43b98a5208541d883b891f7038c09648f791ee09cc4c948f796fe09d45cd48eb970209d45ce48e9847a20ea472c4f9037616845b448e39b3e32a246fcc07094e302246cc05700b2208a46bc00f0255234622482868fc31f8429a87d4919f087473748cb855e14042d948c9848e3672462c251018122f60ca81129173076c6958102916b1a5c3738dfe8f8b0d9c3e28e1e91630c040bd48af915e29dc53f8277149d22be4578a9d04f62952457c27504e6296a434c4051a8120ae19d840506491f3625c84368f8f15ec223873a8f8b0cec1e483248f27129c67e478f9bbe2cd4686476390ae0032177c36d05de1f1a39dc49f0865000e0018b4284b3000c12c41f3800607ca35cc0030f1d151e0018e188a8b000c78844ed8006394a275c00316b50f8e00183e289d3000c43444b580063afa252c0030d71112600184488397000c0e5421b8006086a251c0031e35127e001876288db000c415439d80061e4a196c00309490cae00184a28653000c72e43258006386a175c0031b910b5e0018dc085a7000c6b3428580063562108c00309d906be001832c835b0f0419f41ab809636fa0d4c06d1e9502a60e6833b0a8e145a051c4a90bed00ce08982b70271000e01981ab035e084405180a905d6000c19780050daa0ebc78c849b120e2882054c0331ec6289417589f908a6000c4728f18814702a44f789e7073a02a40198e9f09d206bc0d481ab064a0cac142804d1ec63c64236849b01460b5c1158e77079e06b416989911242016446841ad86760d5c0d781ad06520b4c24f88b885a70b4c4fc449f835606b447b8059121d0ca6197800313f203dc79a42d78146000c4fc88cb093e020c7a48328850b27e40d784eb1a920fbc46582d701060a1407a849f096a16ac46b44b5893e232c4fc828501ea06bc25a85ab11bd12d60d781ab00ba16ac45e449f93f2232c14280f7035e06ac462439d86820bae051849b1e310a160d781ad116a22c446740a99e320a1424d81af03520bac1e780a9045e279c6a481af035a232c47589f901460cbc00185fd0d0200cc0248eff01ea076c50842eb9a9206bc0d689e711960bac4754329916a016c7b442eb814627e40018f4885af06ac47188d900b60164499428593f200cc0248f190936028c75283cf13ea0a14169c45314490a160518cf3000706ac01a81af00063d7c03840039e1206a401a81af014a0fac01981af0356355c00142119b62355a051c2d3143a113405182eb006601341aa8e1f035a06bc39d832906560b5c142821085af15840ef40a380660bac0268d49089a387c0248045035a06bc39d832903560cac11e820f039a028c1ce8033009a352402289f9035e06a40d580f71192244416b896885d70bac7a3439d91d222bc480890311f6015c69e42eb889a1b7a16bc05713cd0b4e50e82d3035606bc6d882eb1e12236c4ac803285a70b4c50e8a211cca0cc400286d51e6628c4290839d079e3c82169cf331c6200ca051ca0713bd00ce74f8329035e06ac4de829f1e6236c416b857d12e6149c27d87c5006615144f440338656028c11e803281470fac51c40339d3e0c941698033096a0cbc00286c506520a7c3e280090a4e06ac0d78db1035213ac19580a313ce27fc2b18e77075215dc1d7849f126e27c479447c593f206a40d581ad0f9a1e5c07a87c493e306bc4f880570eea1dfc0ea877a93ff0d041e78d611e5526f60dd82d70afa13ec2938f3092e706e427d8527050925667b18a2492370474692863701cd241e1cd8521146123ce28e84f291d722d446780591163017445848cf835e06ac0d688b511d6016c45548cb919e232a45ac1ab035a23cc0d781ad120e015c45a48cf835e06a40d589591236015c4674959835e06a40d5805d00b622ea489c4a713fd2076025881c919706bc0d481ab12e6244c02c88ca91c706bc0d588e3137a015c4ac4f69835606b44758059120d24e649c84209ec7036c7b14f678cf21c627b2c0610c3633ea7b1c1a903563d8a4fac0db096227d27b1c4b1009a05727b0c3570679355e6a48d5693f33a7c4fc4f5f9b62352239ac03b0a3e1cd27a6c0390bf935ee30685ee942b07ac6bd81d8941707ac0e24a05889a236a4fac1a903563d324f4ca0513ea05a44f44a079416281c50a4a0b83d607c450548e58936236e1998f5e918b231446d805d11c925b62fe896c9ebf3d3c2114f5d829e194467d4e31809238c2703c5fd1c0d3d6e19783d31e6b3cd41a2474d84e61d3274fce9f01b206a40d68f5b1e3210940894f5b9dfa3a7a463c32f118d3d561e0833a9ea707ac37f4f2d9e5a342274fc2d701ae3a7a7a7c0050ddd3cb62fe869c9d3f0b5c0d481ab064a3ccc16a804d02b5231e00288c693ff001434542ed8aaa144a142cf4703720c947a78e8f0bce) (ReplayFast.packedGroup 6 0xbec01289a9023e26d44db84ff060e05d4180892f05ea269c16d831f1362122c48289091732019439f8b7d1a660b3c0b8431f85fe0bec4d489b709fe0c0449781a3102e0b6c26b89ad0aba15844d182471ae621cc4d2430785fe0bec01289a9023e26d41ff8547091e12444d889b7120a13fc76684cf048e135c4d185611359063e2bf85e082eb0bfc17d8025023e205c0ba8e990b4623320bac9c90bc1047e17f82fb004a205c2aa811f02ea061e6d585e082eb150c19b411f85fe0bec01289a90aae26b41fa8555023e26dc23e812d060224bc0d188170a8e08444d88491120a135c37d84fb0dea16a442489a4823f0bfc17d8817023d05b62de8210825b0bec17f88170bda17ac4da89b7023f08442de83230aee148c0b640b5801e004c09c8904804b084417d82ff004a2354180892f05ea269c16d832308de124c2438495023e26dc4d889050562035403d80b51b2a04b402c864b1356181c41389b50a860dd42bb40d5816e05c432d864902521314079819d12dd02de09d8400816b0bec17f8495120a124c4db82b10bd6121c4d88301125e047c23781a305ea269c19082db064601ec06a8059016a02dc4d5817502e236ec09d813f136625bc0cc80f308ee135c36989ac82eb196c32f8d330c920c7c35a84c5060a135c4b789a3014226b206ac495120a00444cf800f092626dc15884871362047c23781750cae196c32e868f0c92181c0948dad01f226d44d2850f0b32083c4d181d3060a0914119402586020bfc17d892f03460bd44d382db06460094482821108de124c243811f136e26c42f582b1030e003c06a80d3009e05d432d865f0cc21924262896f013602744d189ad060a232426b831f136a139412183f3133e26ac28785431cb5061e15885eb1b52365409d813f009e10044b780d50136066401389a301e6267c1828243030d00961908495004a04e208fc48d092a2422058c2ff05ea0bec4d38307060224bc09f84e7016213344d582eb0822103c20289a911aa26d44d684ff010606444a6866881630fc417f82f505f6269c180892f027e17ac0d183210ba6182c05886630d6611f423a8481135226c4482840d1b66132c4d540b187e2269c183813f0bd6068c0c880b11a661ad423e8475135226c416b8415135a020c46a40b1934e0c1c09f8191031e0fc430584390bd6206416d817302e200dc15785fd120a1cdc29f8481023e2314058874711aa105c20a89b5135213fc2c585b48c17269c09f85eb03460b6c4d784790d6a1394699860b02e20abc48444cb81e60bfc17a82fb134e0c1c0c786651a66182c33184e707e20c0449781a305b613340b9805911aa105c20a840b136a26a44d685ed09961acc4d8847d136e1654234844a880304fc0cd896e855f269c183813f06420b6c191818f032203cc03d8135026208646d984e708de12544db89b1135203ec4d2840111aa008c068899f009e0abc28281730cb6353c2d944018bd601ec4d38307027e068416d80810802268c35a8d3302e602c435b82af00f2267a484c909120a03844d7490981ca037c48442ab88f20aaa22bc41d09a2115a162c2c5092e34e247dc107033106a620881a887b7135c1ed48c5834a12043044849868603e422c482788062312412cc371926085456a47ff855223ea2e8c1df039e000c0e645c19cee08341698f548657110c10842c3880e0dfa15fc52707860caa15cc039132d09362e88d0e802f005c16182b9058a09343d385bb104e0afa2ddc4930597101c10842bf857e0ae4126883d058a16ec0dc82c30ffd093600b82cb0b760b0c15f82c5114a08441f8840b080e1024530851705ca20943be884d049a140c420424d849a06ec5448a7703aa20ca172c2e513fe1daa00bc0170b8208422dfcce30ac5005e16582bf058a21242df87a312b2005c3be8415108121264248a51058a0afc1618a6114aa212442082b9107a0fc4165877d148a0934671807b018218b43978ce10ab22132424c2c5057e0b0c5308a550f460ae441e83f10596002c20a84130efa21341268a4514ee13f42d28115109203e45084a458efa21140dd80091066029c0ea8085148929de671807b1d8d29860158415006116fe53b85bf082a0b1415c82c30596298400581bb001206e4190893f04ca0b543c080110f5129de16282b905860b2c53081bb03720c8453c893f04ca29da53cc5750a2d29de53b801705aa217253bc00b00120b543d44a618f4e209c00884150efd297e27b85750ac51ffe01888ae8597170416182c50ffe0b2c0188a5b882a0842165c2cb057e0b0c3fe8a558b7620960dc88ae8fff0b0c16582bf0ffa16ec0dc82c5005622ba3f1c7750056201c3cf87ff0016002408887e3014a03d40418a4285970b0c162879f034a0afc3fe82b90ffe0a841908a3914aa10542098775101e09442f685a5104a0b54400826506060b741654a558f3e200c009877514a3104419d4a39914a0842518c40b080e28963ba8a218026200a50ec805101e1dd400484f700ea1fe42a7805b0a6628fa508c1bb0372299c52f81ed14c1281e0fa8bbc927f24fc0f581f518f527fe00a87aa93f307b453c4859837221624fac1ed14a1216642c8a7693e30b3c54c49ef900e200c1a1880a85cb004400b878482df0b940b7485983762a140f68a9a90ab06e453a48278ffe005c42a48258ffe))) (q (q (ReplayFast.packedGroup 6 0x22aa295cdd3133a375a272c4ab095a3262271c4e707dd094e01f8eec844b094c1138e790449138601b80af12f217c2268c433099f3d0410e8210899b1254265c491067913262028210894329b46028359181511e62478e6a88ef12a4210804106663d3a239c35110560d4a22acce508821a5c21c860f17260cf2220cce5130e286221fc3cb0e811006191823c87f710f421086e50dda342c29643db83a2073413681e51432384c78e43618afa10cc22e8210869b00f40c184531a8d0c9e1dd832a85e705940ae82f302fd0c7e04f875a863739e41e28f55030a0cfc189c48d04210c1e29084ad0bed0bfe1b2821085870d644698df0855f1704152c3c110390a0e00b829b0b59091608d801a831f21d40e841879d02007a0bac521196905ce1918327050505c6232846917b904b606480a482530ccc01c8d24823f098415a81ae81ab0fd41ed40c3890e0d3416140b784ee09a44c380e6816b152c79e854e8167010401c8ad681632d3c5d18bef1836304c4a48c0080cb1afc6d78826804b0bfc17d8301064224bc0d1802507e2139c03289af0992035405888d5082e105420589b5135226b42f680b3121204d409c80c3001e008c380899f0d96140c1b040b385fe0bec01280b111aa01944d78417136a17b416d82f5134e0c0449780d509920fc40d180b309ca1bec33086f102e236ec21f813b1366106c25b40b385fe0bec01280b111aa102c4d684151352105c4da8301125e01944d784c907e2068c17a89a705b6135c26d89b112de16942d589b7134a0a9c27f8303017634c439f82471a66268c0b8809b016d02c6032802505f60bfc180892f05ea269c19082db016602c427080b5135210342038413135626b44da80591b6e135c128865d1362181c2d28dad0b5626dc03d89a5054e02dc1818716816b0b6c190830105f60bfc17a89a7004a019405980b1125e03544d784c907e2047c05b81710cb619746a786f10dba04a44da812d135a101405a89ab00b20fec21f83b50a56128401f8cfc825b0bec17f84d709b626c44b785a51e2e26dc4d282a7017504a616d830105fe0bec4978065135e132417a80250166269c08f80b702e2197436e865b0de2035420789ab00b20fec2208529031d047e16d832106020bec17f82f5134e009403280b3016213841f8892f034601ec05a89ad09ae134c4d889b30b4a16ac4db89a5054e0c0c08f89b5081e15644d5881d1346016425c824502761c5a08fc25109fe34c205ac405081226ac4da80591d9e36da058c92f01aa26bc26484e7016204e448280b50bda276c4da8013082626a205ac4e707e2068c38d84e500b219844d58171081a02dc4d4807b016a39d2058c92f135e13241f881a3001e047c4da85ed0e0213943038661104e02c40b840b3925e02cc4da811f8826103c19c40b392120c842738139001e04d416d89a701aa26bc26483f1034617b405980591356103420289a9135a030c35987010cc61b2c157896f021226c41a1835a8187135c26d89b1021225ba059c2510bda26bc26483f1034602cc06184e50c4e34cc0b9813b027e051405b896f1366042408289b11ad2135c1ef89ac81ab26bc23c8471136e16944d8406585fe0bec0128065021626d205ec413067502ce330862f02e602f4058c07b016d019601284e707e20c0417f82fb125e068c19085ed00ca26cc26180b10822103420288d5135226b426980b3136211cc1a186fb0d9202d41ad40b385fe0bec03289b3004a02c420289ad09a610344d4841111aa0c0449784c30bda0fc40d185a5136e11f427f86090e5e1afa058c2ff05ea0bec4d38301125e01944d98145098600941f882db135602c426884d309aa26c44d6896f0816101c46a89a900b209440b98ed10cba01ec3038dc70186004c48240b185fe0bec4d582f5134e0c0449780651366051426185ed004a0fc40d182db01aa26dc058896f0166235402c811f02e635544d840b385f60bfc17a89a7060224bc01283f109ce17b403289b3028a130c0d18817082a102c4d489ad08fa13fc1c186090d661cbc37e80b3095e268c20d855f1ba2112a08fc5ed034601640b98ed11a6601ec35a8dc70902241206ac02509ce0c842ca8d410b85019617f82fb00ca26dc01283f101aa1044206840511aa26a44d6825108fa13fc08f85e10a520ef42b684b30e4a106c21286f313620d0c26b8454823f047c22384b2823f0bfc17d80d5102e0e846e840d585fe0bec0328817060224bc4d584cd01aa164408f84251c2a12ca08fc2ff05f626dc2f6802509ce0fc440b82f5134e0b6c4d885ad1b5615742af89ad1346135c1828247016214fc4b783131209035617f856501aa1782032c565004a0bec17f88170b2a178403280d58a46153a032c3bd0a7a12cc21484fa804b0bfc17d8301125e009426689ab099226bc40b8211091a123c24889a9136e241403289b50a8615540c3406585620bfc17d8301125e13244d784e3102e13fc05d8ecd0e8a091c39589a30ace157c2948dd10bc1009610882ff05f605d401289a9023e26d4180892f05ea269c19082db064611bc18380650912125c4d889051212168c2d385b9134a178407c82a51d1e04a406a864b07321cac1048ce1133d019617f82fb08de00944d4811f136a0ffc0968301125e068c4db84ff00ca18243a3872f0ad60c6c2d9406585fe) (ReplayFast.packedGroup 6 0x289c3a08379075e01b44f2898b00c228a401d8f55143d017e0f2805f03da0784507406993ba0cbc0108a23034a068c0d38069087227cc07486330c6e18e43078d2500360d5c03689e5006e00e401d89ed1402287c25881aa80db0cbc7738ed91452287c28f84f280d30084511806913ee0364517806f13ca346c19e833f143e0d5c1d785210d7a01b44f6406f8042288c03489f701b202442268a2f04f228b450b8431065e06940d3806f06ae006c30786150c1a17c447986bb006a00ec5148d7f0b9a287a037c021144606940d18337075e27cc03780b7143e0b3c2588a0081233d840d281a70aa901be0d181a700763d92036ccf509f21cea034c32f034a068419e835700d2279468d833f143e0ebc1e58a290a3e01b430c80fe80db0084511844d0afa10cc21780db0936280437580410d1501a60108a23034a069c0d0801b0c26183c32085f101fe00e401d844d1402287c06d84b1086100860d2806913ee00840d08095143603fc32086c1121a0d5c31f86e71c223c8a034c021012a286c50b8069037228244f981a5034609cc2b380e7087218cc6f9833c80d3025450d802100de035c70589f3140201a450f83c313ca00e4036406f801a00d44f9806d812a286c0108333118e34941ab86370251019e29087928043025450d845313ee008449a81e513e6019c2cc8a0880cf008404a8a1b08a627dc49a89f303ca0a740d281a709d607fc51389dd142e0d6400c814b0c22184c13682770ca218dc0e88a2d02523a0c2bc8e710872053419f81a9116500864f981a5141e00844ee8067141207ac0d380190c2618dc2ca89c68043019c5048021012a286c22989f7089a0ccc0d281a300be27cc2ca80e70c6e18e43188d250d3a1b9401a8a1704d20cf421c84210936052450080d71bae045400689ed025e13dc01f86b9143d019e0108a0f012a286c22989f7089a06940d181a7067a0cec21c806f13e602441878067039e01b41a188c1004623c2036c05f061e06940d181a7034201b445588bb11860414202854480db017c18781a50346008c0368411022e23d404e8dc480cf084c1d781a50346069c13681c901d600bc31a806d0c36019c4f24091889a017c04a8a1b08a627dc4f98439037206940d181cd03a2079413680eb0c6618c42a986210dca0d0c0488a01043e28ba048c1a70342035c6eb800d13da00d4048406f80420cf419d83af012a286c507845313ee11340d281a713ba0c7c03781cd03a209b47ac8117083a0be44f98cf102f6052c76c83c900d60d0c6eb83ef116d10760d281a3034e22ac478841104be0d0c069809d11e901be4ee833d0676025450d845313ee113419981a50346069c0d4806f115623041ac8343144e230c4348491042101be10983af0e1201bc6eb89e51b0a27b218fc1b9012a286c22989f70666068c0d3828d0536285c1338213039627946c2806713da186c6c58cfb00722802010ca0f06ae0084146805f063e2772010c0951436283c22989f7066600841bc8a270b2207940f6841d141218dc31c81b9039e1a741368d25006a003450b80d704d228041678a2e8b230d5c4f980951436114c4fb85991412154c0d281a3034e271c074826d0872073c0e8833f1ce2009c18788aa8aa706e404a8a1b066618cc31b8ced19ce35fc2a989e50b2234922ccc1a5034616540e2871501cd16561398a168b2300d401c800d01ae28022a9c0951436075c11783cf19fe27b41e98a1f057f011c15f441d93e6289c0d281a303ca07b450481cf04da039a010c9dd06ae283c0d281a7063e0084308801a863f069c50a8a09083a079418f441d834a069c2c881d8804319441ab8a0f004227740f281eb14120c7e0e7826d13e6052e0d281a7138e006c3078632804327741ab809514360ccc0d281a70042183c30686bb1afe0f3c18f8a090296287c20e80350be1052e04a8a1b08a627dc22681a303420f4c4f68dd7140201040a5441d8ce20ccc73b8a291e4e27946be851b0e210c7e04a8a1b06ae06944ee81a70042183435d8d7f079e025450d8453037218543078333029a13d451788f314523c1c4f285f1006a00e401d800d1cee273a0a6c44d012a286c22989f7142e184c31b81a5034606842d689f31de603a44e38115083a099406b814d1401043677985ac812b06940d0810d13ee154c1b4836513ba165430886131a6a190407f80fd089a0a3404a8a0f0526285a050c9570b5902560d281a703420d540f081e3079e08bc18f809513da028462b88ac8aa70cf408689f71c9e10e40d281a11b1a03fa296c82b06a104360868369059904a67088e82821b285c4f981a50346069c4ee810d0c2618dc4e38e8304da09cc21c8a09039e0cf419f81d11ce20c3c296410d8aa627cc0d281a70b2a00640f28129021a18dc50789c703d609b45fb41298aa6035c50081e5021a283c0f88129144e1f144f2410d821a0d4a2cac1a5034e0d5c1b38021144e07940f881f50b32283a2a9c55308d6387c08a8a27051a017c4ee835306ae165414e8a0e8b3317445044595834a069c0f88e3d0b23349c0104069808201a22a9c2ff0212154a17fc3531e820bfa034c1a3034212a403487328aa711ac08c805f056e154c09c456d867a15ae1b182108acf06940d18d2101d1157629083d30f250c7e205831e8aab1abc00d453f8be218fc07f452d8352)) (q (ReplayFast.packedGroup 6 0x377470647f386621fca456c44d014122ae01f83d30e2d22a62908ad6914f239c712433987920ce2451c10903311a36245821083bb0ad40ee428986ee0cf2081c5230511022e1e2881c81131a343f54087865e021c45c81030c8a19040458d24810f0cbc04386c506960234044896c810f180c1fe808703b521f668d83131db121ee45a81008e1b0d94386453f830600f408e853e90eb0ccc7a789d68bc7147c16785d5095a24aa012c0250bc521ce1e1881c90d335ec00f485f8c722862424ce9d1bd638b241cc2c11db5201e01c8806906b0ccc647481f83da207a3b0c2730ec225aa40fc81f12d520c61e787c0905b3d9c4b54827924a275a411c43d09dd207e23f8676903301044b448138952275a3a9c75301dd201e10a8cf68fff1bac6c347f3807e17f23f5c2750fb11f9600381148fc7101478683248d532b1c56982cf15c117762e386a90bb9077612a81dd040d14b679b83690a591f660fa81c488af11c422b4717865e3ce21dcc40707710fee19983fa860f010418342978a460a5a0a8c33302a11a9e29086a68df70cbc68745878872161a1fcc7170df50c7e1fc831e8fab035c45e47cb891a0baa010c0211445017e02f8a1a87130cc41c44647865e191a3e2c5b70af2166c17d8bb28b1b035c089454b89f616342a54027882a009c6c9418786b207c40c38e0c8f83001c11d80aa87630ccc28e83b10076244a3dec39f0966036c36947b38ab6144a3d7c4f70ac6105c37a4709842a2c722c3c587112a160442745878b0e225236ec02f0dba032438443b98816101420483b88f5706e458447a7890e296a3d1c7e910ae023441a4789837606e41058911002e144a281c5031241118623082108deb1bd43f68789010220e23cdc7eb0f02020441b42578376095a3b7c41506750ee601681bb0372144c20c820b0ede140c1dc477f89f206e42cd828681c31dfc07087ca8cc3198465e8b7b18891e2e0dc82870f6e1ef43d187ab0f821ebc2c183430cc232f23c3c1bb0372356c10582610a251dae24b85a71a5112f60d381a50ed5115e25e84568c4f1ff476b862681c31dfc07087a28f0b0b943ba8a210f3d0b9e3cf87fd10120b9c40945338a6620123bfc8a90fb21eca3bdc1bb037222bc08e830e8ee313dc2b1468b856a1a2a02ec4490b3d016e02d805d10450ee6203802d09ee153c0048075037606e4105876f05ca1dc453e8a3d07722aba3b7c407081600bc3b7879e8a071dec451850310f91dee280850510f51dc60dd81b9155227e4543476f880a28c450e475b8a023b3229ac7db103d14ce40785330ff1017602d805d0f91016e02d80570a69016e3b7805b0fa914d602e87868a5f14d4297405d91b201743bc4023837606e412f8023040d0a0e27c828282bf013c0af474580b614cc0af473f900e0354401452f905a14bc4184715882e1c52399c1b90f161de43c4878506862092395c85f081a217238dc00b022a1e2c3bf87750ed603e435e47178aea14542898255080e297a38ac4f708161c2404d856283ef09440ea82a303ed1c260dd84f70816095c2b141f7802a07da05fc6070dc61cac05f83d907620632380c00f00c90f961f2800909ee029c20b856281970f9400482390196029a37dc575037606e428a851306f6081a096c1bb001206e412a8207025a08f237ac6f50fca02143b846f5811a020c3bd46f3882a2942286c017037606e428646f1882e005c0dd81b90dba36f420e450d8a1a107236ec417082600ba365c4f7080a10242a5425784ae08f2364c1bb0372357235ec1bb14221b2435e45458a8a1f5c3cd46c983d6281a35ec1bb037228445d681f117691aee26682108d6707fc53a81f118791abe28c84130a291a960dd81b90d4a07c40fa8b068d4b06ec0dc8b0d03d62c42345c0170ceb13e42d6447b976211ec59e46658d4a1ab2330c66104e609d45c5466196022d6232fc3731e1d197624a833c8cb700fc64046578666227c746464f84e62dc231ac4391c9118be2dd833c8a6b14cc29a88a68c4f06e447b8906828b0f94108413f9266051409f87f08c4317b42f588a28a8b060422687d701f61e9a187c30f0a8a2d5a30dc039157d186613a82150c233534684460b9c5e04a22e6c377067a124401645b5878235947aa45b38afa10da2d1c4ab1a8a087a051c0410145137e02381b909be00320fbc50303ed16661ac8e97025104c6160813083630cbc0d8406986ce01a22cac32f0bfd16460cc80a48acf15f474c4555800e1f1a2a9c215076237e22a2c1eb03ea2d9a1e6c3a50752013425b42e7879a193c173453d83e229d223dc27304f62f62070c0df01c2211a216c11b144a1f8a20ec26104110f3623d87fe863f090c0088e66861f29644fa8a4e83ff07ac0f68a92835314f42f341a385ae0cea0a6c03b12d1052e1dd82108293111c1704129865e13ca082c04b08920f7c73b40f180723d72075c42d09f502de3f98072812b0cfc048c33d081a0f32037c407082a0292036c3df075101a61a9835110d20c9202fc05f00d20cf4030c37306ee084202fc05f141206e44f98439065e3a0c037863900d20084511803500c200344f280db00da280419a803d1bc227b2037cbf10bdd01860108a23006a00e400680db1401017e0108a23088e28b44f9843900d206940d181a704f603c431a86370c72186c33a8e9d00be) (ReplayFast.packedGroup 6 0x219a31ec4a7095a30522f1c45f0972320425f8c8b0a42178c6018a0d190628140dd8c691e6e191c0b845ff991606e414389951096178e25384ad181112fe64584f9001606e439d814916d60a1c25189951096171c42885e10cbe0caa251cc8b05b2219c41f84ad04f63062230c4611901120e0dc828705b205c4330883e88c3322c29081bb180631a4506864688bf06e461a443189f2002c71a845f0336044a20bc57d082710d40f985b287e706ec48943df990e33e460643d7807e3d6a1e3c0150bfd0e8e1d78439073634dc04b435b84ea178a05bc047016d0ce606d8f2f1d590cd6293822707490cce075828588263d520d1c2cf04d103ae2928efa81d30f7c108406d86760cfc3c184eb091a0dfa013c417014d005600a802701d6068c19f80e90a4e0054142806d08860a5c77d85711cfd0cbe02385c0850b0ccc197828481d30ccc19780e9050b111c64740e98a4e0054199832f066a335c66d8cbd1d5a110c60f828517160b3c0238ae902f203a219ac527002a0cbc0368ead08860a142f0804702f205c416c88710fa20e8c23085d5183a05a457341a3804e0054036833107ae068a198c44312510a1629383a9044f0f7410840eb878e009e01381a306c6005407582108347005419d40eb88860d9419b40338066046202cc2270eba08a2013c32d0345005601380eb078e119400a80eb06aa0a141a94015802a1014236802701d60cac24180590866357c27c8d77004d01663de8015802a009e07581a2802b009c00a8354804f0cc407583f2802b0cd422f8211066a119c19c802700b203ac198832f081a10440178aa1002a05242aa8de509710cd60758331065e0cd41ad8bdc866b0cd41adce2708d90cd619a84310946103471f835a8947128c192435b80b203ac198832f19a2335466985d50bc21d9c6bb4335804e01640758335088e0d6c72a832488630ce407584b90afa10d219cc42705ff128c19e4015865e0cc466a802719a2334c2f085d50f2a21fc00a881481d70ce417f835501d510be77a88850bcd0e8e5c48b8d0baa2e2a075c33905fe01b40758327085d05c60b88c7e81d701b41d083a3001603aa17bce6305ed0e8e1d183c3078212fa17bc2f7045510be218842f000e13d41d64581888e15ec21744bf865e00340dc882504521d9217fc2ff06660cbc19c839f0296323c22184838afa10ba230caeb02d23082220c29308810bfe19c82fe87c707440498aee86730eec19c43b58786013406d82f286730c94243814a82e30fa46024027804e0e740c28027905e009c0a5802702e2149c1d28425093d05c6013832d00d9048612d8d3e812b0b5c76c402788c211740138095067e03fe1e48210812b0254013c0ff0242009c2308059088e05c4145c21107c6389a0b8c331065e0d6c5ee40ff88c20cc419780fe824320bc013812104220dcc064802c824311842348eb28187085413d853a804f118402c8331065e1194234845d02e233546688b2b004e111c1ad8cd3042217842ea837306761f8c208888f0f2a020c0ce87f6804f009c04ac0590129009e230805906620cbc232846908ba05c466a8cd1165616bc66985d502420d6c10885e1112e0ce41b880c3004e0a2c447819d09050d6e19783311542334466a8cd30baa39cc2f0858117050486198832f00b211842328cd119aa11742d78cd30baa05c4234804f001e18cc21282110bc22e0c75983f107920dcc45087c3111221fc09084bf06b61b6c1da463387ae0cf22d7c4471c760bac19e459187920cea2c2c1b90376082a2c0c11d0f85134e3218d2e88c30cc41978333199e391423044af9c8a0842241c48301061e442c0879489071fd42c087f687e70cbc64643d786e608421e3c32f066232321d9c5911cda397a0dbc49b036d0166417892100b220bc2b5833a83470cc41998c9880b30164036c32f1069012e025806c80b301641e0833f084a242416b8f5480b3016423683c70cbe0cfc19783311ce603fe079817080b30cbc1988b8306620cbc02c882f0422197c550811d02e103a616c81690fa101661978331170620bc490833f0f5a01642d78331065e28d451b81a307e614a41988333065e113421c84250f7612fc26983b30dae1b6437086fd0d6a0f5c257807b027603fc07487990c6605e4241814186ae3b9a07fc13b0282066c3ce405986620cbc29487bf124a334c2c28439084a1eec3da87ad125601643d880ff0c7a18c44968cb680b30cbc198882f05ae3b9c1088ae5081601643b6492b8f5a10943dd84390a5203a4319863f01fe068e0d187b081ff12fc1988333065e113426983f307661b5c37086fd07ae12bc0b8818301fd1ed63df89250b0a1e961e3833506491616198832f19a61ed42c085850f863c0c3d24925888e0cfc4178921878e0842489c57b1d31242629283c10749241e1b9833a920b147c4b448f5859e2de2478c0371475108e2118d1f1a5d239e10a8ad891b332a42ea8ca691a73294466c51d195123267648dc311890f9e1de8210865b0f9c1968350918b07c42834709956a1c2458448c385d60d42339c007035e19cc27648c183f607f40d748bd83f607f4276827f035d22ee4a983671d51040678e811d06ae393c0804105878216d419f81050895124624881149173095466f48b7921a384c79148b583560fac6e984b69167148438c47d98fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cec21a8197027e0234042812d09e235b415e8f3f0d961f3c3e487e107bd04b641f87e7028e212a046c09905b206e45988c43187212b4433408581320b641398b79059e219c2568b6e810709cc5a54057802a015c041808d023602640dc8085025a2cc4167816719422c8447c83d307d20d441a783570422390c1b681ff10d227c2096c08500ae12e404684f9001604b471a81970422015c041808d1606301c1e9817106a235e41b687af19c604da096c08500ae020c60483611606301c47c83d302e228141aa408580ae12e4445836100ae12e4042888b0106026427c800b086a10dc608800b0012171c44685ab09e21d8c1328844810b222c02b8083011a051c1b081970fd9015e27b8009075a02341c184f700120eb41d48083011a06ec0dc84e7077e103c20883bd081a12dc11486a906a205c43b8840119c6066c0be812d0dba34e423487330fa6015c29a4083811a0b6400484f70372218414a83a9075a020c41b822507060efc1de808508250e0e27c800b096e38d4108408584260d5400484f7075206e41df8411077a10340428732844b06e4346848b07ce0efc20882290f02206c042c0850e11020e27b8009052a0eb41d482d910c202340dd81b90802089440d800b00120b640cd834709f206e425b82571c6a1e0427483e701061c2214ac4b905b20a54046838309160844218848b042213dc08585628863002c004834710c2338c2ac886b0b4a095c096886d0d5e1e0440080830d4a1404032438385b2002c27c843706e10a5616c84b910ce02341b0819789f2002c0cb8109086d0236046817b8016066c08980e58b560442046c0e505b2002c004829507061ea404680f58972219a046c00b00120b640cb834710c203d441b808d16422c0c2568b1681eb126c005800905b2065c1a381bb08020e7c42980f502f6002c5d28af707a638845d1417b827e05ec3e74383852a065c072809900160e0c24d83e108c20e7c0b3829310ae1fa40a38c0708622c0a1cfc1bb073d11861f0800b09f2126c21b81970132059c1498461059e2c0c2d587a288c3126c0cb800b19422c8460881470fda10c671083d302e10f8604c8ba1059e2f421c1c19701ca0e0c57d84b911161fc4041878d04ae023441d438381ca12e41c1439f82d608f21c1c295032e13e400584370f721fc407a85ab10b50a56072819b09760b6414a837190ce0d861b088df18210d8627288e2852b12ec04c8295059e32846548bd1164212a40c187f0852b059c25d8099037630246088ba1180e2c0c253829311161fc442d808d02d623a2072c0e5001213dc47741238fae0a4c2a2890a81cb13dc00483a9029613dc00483a909f2002c0dc80e5088a10cc244859f0b360bec2f382810a8616fa072c99306a210c4072817109ce02640dd81b9050e048c29c8265037e05ac14f82b500623d443c288ae837f279c42b412393261f7a072c99306a20b6442e886101ca120c1a1845d10c90396273800b088a0d8204cc2d909f2002c00484f701ca048c14a822f070602641cf83a90ac6103c0cd8211096e06fc71a84310866111423d409981ca0fac1c1800b09f2048c14a822f096e10cc07284f701320b6400483a9014e06fc3e5841110ba2184432821106861114241429582460dc409180e509f2002c1f0829507ba12dc22fce5104210a5616c829501ca002427b83a903720f0c1e08229103630d4643821515a5104e114881a87c30b6414a8865106e048c07284f90016002427b886d0ac2156425b83a906aa218443584330f962174289834309fe32ea1cfc38302461b4c00584f9096e10cc17e833a8707048c1b8c4f900160dbc25b4295824613e400584b7052a0dbe212873a852b048c25b80e509f2002c00484f7086606fc1d4829505fb101c1894295867606fe09184b7001613e421984cf02e2117c07281b9073e1f2c14a83e709d206fc1ef86a9045208543ed4295801613e421984cf02e206e422282870bc614e20dfc1b907ce13a41ef86a904523c02091c29501ca0bf436f81bf113204946418453178613dc00483ad00161ae41b781130aae125c09784951516144c091429581ca049414a436f87d6066a14acc8b052a300a17ec0e500120bf425281be85fb13dc00480e5075a113409283cf1916300c14a8d2319050a562558c82837f03940928c8b05b2304c0b88cb90956219a092c4f90016002427b841281cb13e400580e508c212e409287cd18fe13e40058435090a2642092c0e5097232042308c8b05b218f4433817107c2322c640863d01ca0e7423082d90972219c0b8816708be06ec0dc8f411c3e0d4c1088c8506de07b4105880c81cb320425f8a8b19160b641c184bb0c7a117c433888b01ca22641aa8171068621dc091837106ea0842091c1bb0372082c49f880c81cb322c31e85ff16d6048c42580e5024a1f740bd832306420bf46ad8829037e2032092c2d90376037c3dc891902123d5c09f82c117fe07ac40640e5909613e4448859f0b42038c0728ef311621e5a091c2d910ce127c2bf8f590b2e1ee444e811d024a048c2d5885b060616c435182948707322c27c800b03721cec22382870972117c21b8b6b132a128c42588450b8e0e0c42888430f4a17822f1c99508bd11ee0dc82870016002441f834710ca1ea407b847a897f322c16c845f0972320425f863d0bc6) (q (ReplayFast.packedGroup 6 0x121c0ee85ac80df009c0378017010101be01380130472008c00484f7037206bc06a809b014e08442ba8a79081a1d7405a822907be01bc29940d58026002405280d5014e084206ac41514f1029e2de80a6817f048c1f040a7804e02062ac851480df059c0118099011a07b40f580570a2a145c249821106f601ba02bc0230132302c1678cae804f13dc013856300ae020400983eb096e04fa02bc023010204dc1e78057002601ec182824707da0fac0b884b7011a08c41b086930d1e3c2c691862d0cd61c9422881930fe202743c684030d7e06340608dad042a0b0a046c023013206e407a4081802613e400580a7011a004a02bc0130102015c05f808d81d204944c9808c817f020402b801309f2002c053c4b90f9a10d4242814480af009c02b8081804e1dc202bc01307d612dc1b0889a804f008c00984f90012009c02b821101020f842ab80ab017e16b447d80a7093203dc45a80d481ef008c1aa8171037211141438539004602640dc897f01eb2cc45f540d5814e008c2ab80bf06aa05c400584b90b660d8443b88990686222a053c0130012155c0538027042212341ba837704c6358c4b9824a817f004c011808107c2009c231821081770bec3bf40818026008c05d83cf01020fb40b840bb81e6004c0048e5e810303cc009802309f2002c0048081089a114c09b84370972397c1f580128103059c04c82930c8a060400980090aae02aa013c0090812009a02bc01300120f9402b80ab0b762204108405780260f9402b821080df27c453640578912002c3b5402380260b6427c800b0012008c02b83e5042201bc435855701560664231876b0b5901be16c84f90046004c02b83e5042211e4431846f10a620dc184807b0132002c00484f70aca091c2b183eb0972219c0b3829303aa20040378781013a097c1a384d50326020433380170576353c43682ab107d01be16c802310a60264009805709ee15942b183eb09f20f9410884790972059c14988670bda218c00480ad034e100c2e5845708c6219202bc09905b2008c4298013047213e402b85ad002e06bc16d80bb0ab221ac2f6806f01ee026c3c081a700f602fc40082a30c020a440b340bf837606e41048d5b09fa1c0205dc2d9002601bc04d878109f2008c02b85ad00161dac10880f70ac2218443284d70ab221ac1fb807b0dc602fc06a872a80df0b642b0886100ae219426b84f9004616b4429801300f6002c0048347061603ec0c986690dc6035442e849300de084202bc2d90ac221842ac886b07ee17b40118853002601ec00580090b4a21b41538057068e02940d084db06161e9c42e80bb08fa1cf43a386e10cc618241ec81910702127407a405785b2008c42985a510da0a9c2b088610ab221ac1fb822f002601ec04c800b001213dc0dc8199120203dc04d88a301e612dc4778781097a1ea430f886702ce12043a7829100ae21ba011c2d90b4e21b42d5802305b2044c2b08557106e091c43541138046004c16c81bb0012044c0cc829f01560ad42ac8801049e21aa089c2d910c2219423a8023002601ec005800901e60a6c0a3885d02f603dc089806f092a08420bdc23f037613dc0dc88370ac6090c400850f041103de00982d90ab2026c43582510f01008e16c800b001206e42d585a710ca21b401188fb03321ea414d80f70ac21564430886b07ee3b3427e85011172200207bc19901e611d4009807b05b20f9410880f710c2051c42e8993096e22d41b8414789ae0d0c06a86f708b103de0d2819901e617ac00982d907d6155c04e84b910d61e044338403030a115c42e848d10c5008e16c85a710da16ac43284750026002c07b89e30226008c1f286ba8047004c16c80090ac2156443080a510d6008c1fb88011196140476540f78016002416c83470b4e21b42f585ab10ca004c03d809905420adc15982b50f5203dc41f8801028e0c3441b85610ab2218443583f70eb5051e26c81a10326199c33186490d5a09c4262408185b2214c41b830d002601ec04c800b001206e40c986670cd219243488233051e07544008023126e235c3d440578bd609d413786048027020402b801307ba0e72040c01300ae002c27c808108660bf4092808d8da60cea040c01502f602040cd8057079e0b6425b808d01ee05c409b845311321fbc0a3834b182233b42e48710826f026460482cf195103de005800901ee1ea2046c1bb026e015c0cd8013011a08440be816b073e13dc00484b707560b641f083c303161e6c57d418587fe13fc766417d89f211e431785ac82f71b7c0094137810205ea07bc86501ee0d1a009c0570026084446784e28027015c04080990816101c0cd817b026e169c00985a50246059a009c02d05b2002c00483e114c61ea442e80130f0104de04080570816101c01684090772144c3c4812d8f0a02162818a928103066c02b808107ba1aea040c2d900ae020409b808516061e6c205812c8103005409b8057097202141e7809909f2002c0dc8167025a102c04087cd089a301c5f58c110106148447c8af507c20c640b88e390251020625c8b0306c21fc441d80810f1904fe1b0883a826f158402b408580ae02140c2812d84220fbc245849506a5021604286bb011b002427b84b71e75021602b84f9001638d4108808507ba12e2042c05709f2002c71a8211080a0b6400484f70372) (ReplayFast.packedGroup 6 0x12640358357013a00ac5bb80e102aa0eb40b38b77004e033c068827312ea21145268aa507a62aaa068c1b91881033e65e8cbf11562c9a015c09b00ba02fc14d806b013a004c02b8211021e126427c859b032a009c0dd84f70372003c1be8cad019e158c20e802b033e098c0d7857702ee14a407088e505ce07b45af40cf84ae01e4015409b842206e424688d1017e0a6c0098057042211bc013810f06aa065402e84f9037606e42ce878b0136100412b825900f200b43c28503115e032204dc027017e015c087835500ba13e42ce878b00260844237819501e613dc0dc8563013600c406a8d53055a0b9409588af0c962114419877d0c0e0c7a04dc027017e015c087835500ba13e42ce878b0536004c108846f032a03cc09d81bb0372026c08f8261083a003c01684fd01a2013c0bb80c90cc20aa43e9812b01be19640b740c9804e14e4422884f10820ac41fa835e817f084427c80ce80af004c005800901d211b4009858d00ae19d4009800b0376002405f405780ba0324009858d004e0d5427c800b037600240dc867500ae05ac0ad896102ee0c4c143878b035e0ad428c803101aa1af4187877b023a059c42a85391546252442c40d583720a1c01383550ffa27bc33040c9819213e400584331a3612ca064c0130b1a002c0dd80090cea02fe02b815b02fe0c8414f406f9bee325a035c1b900dd01764878a390026002c00481b900d6058c180805d09e20a0427c82b3093e16b202ec00b121e004c004806b02c60c042f28a3909f20172035c0bf00d612ca05fca39042213e4005899308ba38d4221849880d728e4108806b002613e40dd80bf064203240ca829f019f20bc2d640c9817e0bec1918009004e13dc1d48a3909f206ec11e85630a8601742f040bf842216d42f3406b921e004c005800900d6056c18085e5019202fc25940c989f2002c4c9845d1c6a111424c40bf8602372c0138e7902fd01ae009800b001205740b2830105a9009e064882b00d6032405f80270016169c08a40c98b7601aa05fc06b092e26f202dc05b01322b7204ec587017e211a04dc2b50f0d01ae2ab80c90136132c035809b01a901ae064802708c6026c1a980e30192139c01380130016002404e84e3099600c47a8858d019e0c8c12e82d501ea3584035816281eb004c00484f70756055403b409d804e004c27c800b001202743ea83eb1c6a12cc074cd0502c9038e04d85130192009c00581bb0372082c09786c9056a118c08a40d58a2600b42c2812c819326f404dc4070422026c1bb83750b09026e013800b1dde12340dc809b056601ba04dc2d7004e004c24a858d0ac2123427c81bb09ee06e42cf809b02a60b5407082f105ea155c28a854d0c4e0ddc187409b8aae026a05fc587112a160c449409b891a1254013846f01e6188428a80bf10022024407879f0ff61ff412381a505520c1416e80e31b41009e01384070136015c2dd8211092a12342b0855713c6188415082b50566032440088111012203c3cf87fb0ffa091c0d2830505ba35c415540c98136009c2dd89e3080e08442ab82b50a2a02fe1bb80bb83721acc0b3409b804e0b5c27c85bb0b59023600a8d2c804f009c04682c1026a132c013408d804e132c0998027099600bc205821081030adc4f14027905606ec0dc80810136009c205825f041213e40dd829f02da16b2013c09b011a0204009800b001200b42c280271ab61e1c19182d502da0f941ee819d0966059204dc08110561a2a046c09b09f220ac040808d013602043c386c90aae144a04dc09b010220ac00484f7002e143405f8405081600b46ad89110646153c03a80a78bce026454a409b90560204007809b002e143405f8d5b12221014205832309ee153c2f3800900ea02640bf805b15b9026e040800f105613e43c3808d856a16b2040c82b09f2002c046843301021e14205832a8103029c0dd8031053e005c28c8080811b029c02b81bb013600c44158353079e02ec14f80170a32023410885570932140c21c8aa314ce17cc55640bb8026002c0048785013a05941f584b2814f20ac05d840b014d02fe27c800b08bd02ee05d85570a2d02ee3c2809b006220ac27c81b90e3615842d6855707ca08442dc8287115e20f43fe8841106607dc426409b8aae388c01880bb013620ac10885a702f902ee41581bb0816034c0b580a782fa084204dc78500621464042409989ee153c29782c6811b14640188409081604b2040c557010901be05d828080af008c4f14027837606e42c282550f66005c103402386420b52009c0270ac20234037805702ce07b404c8027045e3a8433d8d0b12d6008c47a801500de015c046816703da009c1178d2d010230440b3806f00ae02340f680130046002427b85c90a42203460384b70752264c175408182ce01bc02b808d03da004c0118351100605c425089ef0dba0c92009c06f004e004c11c81670046026400581bb0372082415a82c1010234a408a80be810311b40dd8027002608e403781b904120b0415a858503ca08bc0b380230016002417780c902e2029401681d71a520d5c73d868080df009c1178167004602640dc806f03ca02041088e4302e2075c34086c30136169c28885b70b4a06fc13289e8813715d427c83f90a260ad41ab8e410b5902060378027010215642de8512810313e40dc849306fa))) (q (q (ReplayFast.packedGroup 6 0x48c0358d0b0526038a016c02f010a111c77e80b10afa019428d8e3f06ae00b4068c4b90b0100be0428c07005e02ec6128c1501a2309c4bd8275174e11ac79b8a71006600fc3a48b0481771194386835305960d52017cbf317da15f405d802f173e2fe403282930a3605dc5a441a98cbe0cac39d40cf9c920e8c3a0408597d606a46038085017e300c60782750246033c6858a0a810b090c0af8085020d02f60608976810b2d2c05e81251a023014042828d0466300a067cc11019e29b20d4c1a91811090e1b3807883532fac0d48c070afa0384121824788d203643e641a98afa019422387c51c1206a419f4243824a2e846808c0f0d0e300a11fc03f0ab908f668c8e2b165d08e668c812c846709cc672422581821a0210ec21502d9005600a88b2843300544534209802a21a2004c0091b05081e00a853e83f3005440f41f7802a1bfa0eec0151059070600a8806837f005449341bb8012152a0dcc0090acd03c600a80f08367005448d41a7802a13820d2c015049906860048e14833f0054703419b802a23ca0ccc0151e59065e00a8f4c80c700540314193802a3b7a0c8c0091b11063600a838c8317005457a4187802a3a1a0c2c0091b3505fe00a85fa82fb005433e417b802a257a0bbc015145505be00a895a82db005467b416b802a06ca0b3c015098d059600481f882bf00244e8415d802a33ba0adc0151d1105560048d8e82a700246bb4147802a11fa0a2c0151e8904fe0048da2826f00246c54135802a17c2099c0150bdd04be00a8cfa825b0054692412b802a1c62092c0151a1d048e00a870e823f00543894119802a13ca089c0150e21001600a8004821f00546c2410d802a17d2085c0150cdd04260048dd0820f00246d541018012369207dc0150e1503de0048cf4801b002400640f5802a340a074c26d19d5033e0678e4881cb305c60c893d1699038e5d48bab127a2cda070c0d50179037e0f8806a81ab002474c40d1805e3022019c0151ea500be0178032819f10e431140cb889a3a2a064c03b1dd9030600a85fc817f148460840bd8a3e303205dc46701b2134205cc1ed00d5029e0f5806a814b066c088409d84363c140e8409b8a463c1a04cce690dc9021600a84f30d8616dc2bc85ad089a13bc1a4843906ae38243e281a9066d020622982931b99015e229805680f300242db82ed1b5501ae00a8dd480cb002427d405d802a175a02dc01503d620b202cc0150a15015e08e8186806738ec38684c906a900be22d84470ad900b6226860a8057002468b4027879e2322011c0150a3e343a00bc45d0c65004e0f8844d08d211945cf8bef05260d6434140119bda236a005c1d90d0218543218100801300240158011081a1044016800b09ce0702008c0110056002400b80270025005e05e802a80270dcc20c40118ede00aa004c02b0216009c27b85630012161412a8d5b002e3be4015400980561bcc015800b09ce04cc01384f70ac6002c01581bb001206741cf80b9002600443cf842d081a2872009c00b005606743c2840d006500460dd802709ee158c00480b9080200ac0098011081a35bc2a780a68013002401588830175004628b80ba801300ac065807b004e13dc2b183f1101e1dd4128801100ca0304312862d0dc21cbc2b4852900121034281873f0b4a202a004c009143900463ba880f005613dc0dc8785081a20143a28011001214a40af80b4801300240dc8058801700ac08580230056009c009800b0376002427b8563045e3bac0178057032a1c541d48401047a02e420c82d504aa35bc2a7835714c2179c04c805b022a11a4259836a80231e843bc80110ff1016e01581b9051a169c357805b148e1c2435287f880b706ec0dc805b19b2315463e88251d35016e0b3869b07a6327202bc027005613dc2b180230026002c0dd840d08223b0401689df0a2e1e1402b81150b4e021202bc02b0822008c206802700263b0427b8563037600b44ef87850a2e1694042402f8046004c00580e50b19008e015805b081a008c208802f004e002402b80a50026002c0dc833d0cbe0eec1e4822905e612cc2128e3f02320a1c03c86f50f561c24394881680b7008c483802a8067009c009800b0376002427b856308020b5405c815b1ade05fa011c0570056004c005800900460eec1e4803305e5008e02b802b09ce009c009800b001213dc1d4803302ca008c09c4033806613e4005836f096500ce02b802b09ce002c019405780ae042408384f90219015e0848013020e0654013802b002613e40dd84f70b5a1bc438a8563080208f405c82550dba10346b7854f02fe179c02d402b80560174035808100ae00ac27c82190b59020601582b700ba06ec14f806b825e084202ec057005613e402e82c5010216b202ec05700560a0c09c805d0cba00aa02ec05705063d5c01540578d1a00ae51c805d004e13e40dd81b900ae02fc146802b053e0c8415a82b30b3a0674108846f00d60274242848d043a146401880d50f160c3c35e811d0ef6213c4208505019101ae27c859d004e2ddc0358485091a087428c803101aa1e2c35e811d0ef614e4552406b802613e400580e102aa05fc21a8951105e01ac013835517b232f46618a9d08a604743db406b81a2059c4ba8a96805702fc146805700ba009c00984f9001213dc0ca810f04220d5414d809b0b36) (ReplayFast.packedGroup 6 0xec56942c5887a2dba072c0e519060394162846d1a220f82162cc3b01cb22ec23283991bd20a340f280e50eae31fa072c46508da0b140728399058a04ec66440e59bd207941cc828d002603941f78c8a81cb0e641468de903ca118c29084a708c2114c22d8e8b03021b9c37487c119da1b3c1e780e50689118606b8de903ca0e64146846085cb129c172446f8872385c19e4465986e0b142368c4308ca0e64146801301ae30e45d784a708b606044188f0a88db0b140acc23b073206ac1f58eaf02b23a42234c31319010b7616e8c9a88cf047476a812c858b22ec1628c8f058a325c7588c8d094e2db461b8c7f057a004c0b8836d0d3a19540a780f715a90b1675882bd0026119c61d8c9916e232a46418041058a0db2233c2bd1d62004c23283991bd23d0c14681e508c2114c23384ab0bb2283446d44678df23282232cc43186a0e647a1828d0bb62eba231cb6f0e9a3202230cbc30e9a2cea211c4530845069616781a488bf2dd410a8aba88bb09fc2d0445b88a61a82209c0d90825116605d8c3688af03c456544459c121f142f34437867a39bc2b54235846a2c221f3c3e71ba50916167819712ed04461228110886b03640c244338afa036c39d8443042210c61e48d40882f036c2588416885b00dc32b42b9878e095612a82b91589109e7518dd6884b317c6338735159d107620e81188003129c0008e1d0da1102e01b840a883b00dc7764419884e16b20f9c1f3086d104620884c91d81104e23485b2881f114c411440b815e3aec09a4409829a2b2a202cd1b0872087a078c2cf01e1100e149890d08a60bb2200c0db096205221ffc43d0eed0fe600381050b810fde1e08e3a87eb147461f402786b2009a078c4ab01e1009e0138d7e87cf39b476043a987ce0ea21f8c8cf095d0fbe3a68b78856f025c2538439056d0ed601d8aba8577148454c4235894e0042105c03b147503a605d8c3b017603a41058c6f017614b454881eb046a2d145b882730e9a259414682bb179108d632780328417074c1c0823481d302ec61d838100260ed405d852d00820e046378a91049e07ac65384bb19520b646888005025a12b416787551a02173c4d081a30ba603a410543b5876a0e0400980bb00822dc41f4c273027908d605d8c6f07d208d458c43e9807e02ec1f2cd11078d0f860708b7087b300fc01d8ab6877f1d2c39c406380c6395c0cf4223800e031411187691ada01c21dec0bb16e10ee605d8ca8876b02ec61d41b3818219dc6f8416982d206ca1d6c11f0ca2053a1d1c8a915c10c7e18f8c8086330c6464d4347868e30e21cfc175193d0e760a2812a873700e41e343978a3a05f21cac037158d0e3601b8ad087132dbc13b8c9e870700dc1e3437d93c22e3a1bdc32d18710dce1968ca086e3030433b869d137e1c821b7c03d059e05fa1b6c27303450dae680812486cf09cc01e82cf01790d8e3428c9e86c300f458b410d9bde04321afc3630b210d560358e5700b105760ae81e5039e09b40c54353839e34540e843518f1e0f1a1a7c51f0a42319a1a5c57d00c90d1e2908c428673147c2908cca864700ec01f8ab4860f0ebc183431f86260f1a18cc521195d0c4e2908c8a8617148463b430989821772075c3c101d50c1625883b4860301046cb42fd89620ce217acb2f02590bce0708aec85e309cc47542ef8a3e0b92176c6c119da190443d411588d23bf408a82eb8872250a173c11d00310b963688e1d0bed0b7601d8ada8147028c70e847685b7031447f42d780d22e1216ac0410b290b4e1bc891685a301044c642c792fe0162162ceed0d390b0e0c6838e858300ec55f42bd8092003215dc46b1bad0ade726839a856b09d430842b3807e3262158c03715ad0ab622984dc842f0b7c10b868905a10aae640803f120a321a154c70302450a9e45584a9054e0e5c1c4843912390a9e25489d48543146c032429b84e61d4a14ac3751db10a0e7928132810f114c149808685030b4c76c427183d63a12131c04d04c3035c006425f865a301212cc3591189095e1968c3684ab00e401e8ab284a7079433b896b16e1034e771853101a508361e0820d1cee126c1e78938822f060408b41b7836e1082128c039007a2ad2025c3c3009621f2127c27500650936439824b878635f471482d3067508e611c8420848f05ec58a4225844a0762072c3570e860e5205fc0d901ed004e0098c0717d602fc07241a983ea0772008c03f002233f20a3c275027b051c39140cb80ce04641e786ed01960d52072cc0301c22d2a071c12b0cf20494680872681c309cc02e40b1807e0f1a050c7f30e4502161298128805b09cc0b6401397fa004c0428c07005a2fac05f80a103da048c6858c0303ba19345aa40a1985230ac29084a7027a2d42017c035078d00b60428c0b17d615e4032851b03da300c0ee8b4a802f1c140894013981200bc0428c070afa00b40708013002e302c0508c070afa038412540a18afa091a00bcbed17f22fec091870301c62fe42be81a90d32005c21c89030b15005e00b84328027301c2be80e100260284072824d01b202c2126cc070afa038405884690f9903960918d0b01c9090e12187ea814329cc60b805b16a1004e2be8bf517da2fbc53581f100260d64089806b0e0a0a34050424b980602c60f680b0848719e409540e3922a2d2414981768163)) (q (ReplayFast.packedGroup 6 0xf2c14b4025804a2c4c03f815f0022030c03f8025008e033406d82790292113424d83390e59033600880c3004a011c5458c8306720f4c01f80cd0f26332a066c2ad07a606cc5e180d7027e2b4a061c07f004a068464040b599161474643407f80fe00940088313010901fe023807f004a030c05a80cd063d030e012804700fe322c6448c81190e175402684b1012a149c28e83ab16d62b4c1d780c2819b00dc640809515a501fe008802500fe0334662852101090336008807f07a600940238a8b055a2f0c06b8127027e08bc1c08469007e322c56984a7015e3af203fc025008e01fc64080b5809a0a5203fc025190e051c0128c81004a004403f8c89190a058405a80af042a08a4101828716d6033413d88d480ff322c28e807f078d058664280b515a5051e5458025828e00940b0857b05420bca0b0c011008e051c0b0838b078e2c6419182c30161058601281470af20a9c58b4147804a051c02380db0f8d051e0128147007e04f20a3c011004a011c0a38c99151e05841e3803700fe2b5c64d857901aa11140b6810116de10e43728bc704e639a20b6c57901aa111408084391e462f1a0b0c0890049051e0d0802480ff0464361861500fd04f61e380898a36041a03fc1f506b2013e00e807f1afd0096027802500a72c7c58b838b01c5013e008804f008e014c13a803f02760d0404287f302da07dc0cf85210d3a017c12482a31a120b7c181817280a7004402780250fe60e7c094404f809e00940088053011200dc56b8155008d014e0128c9e809f013c58c8047009e009458f8b1700a6051c01d8ab50163040457d4053809e004401282c3162d013e09e804f00a609d4023813b02c200fc3f9816d03ee067c058869d0492148428f8d090606085a0b0c047027a04040298275004a004464c8bc708a6116c1a28c9d194205845b7413d80a60044012804704ea04ec1a0813d007e1fcc0b681f7033e1a7412482a31a120c0c16f805f016214840b9ca330cc904f656b803701133bb434240538022009464f803f07a6329c65a839f0f250096023804d00a6025414a8287045202243948709004a26e458f8b1d0baa2c82044c04700a6013414a8089012a04f456e8037028d04f613a809500ea2b8428e80e2811302544bf8adf00ea32c2029c089008e013414a8b1d0022011c0df804d052a022458f82750a922c8412185d5163602d41148ab50e1205b4012853b1372014c0b980cd11b90226023804d052a02246528011008e06fc02682950112329c13a88cd11b2090c65180b504522b6447380af004a23744dc8173019902260088047009a06fc14a81a904ea0874659813d15ba02d46558b7503ea022412185c9104d04f601b813c843b06a40088047037e087405a83c3056a1474121816116e50ad65bc85270d9a0fea10ec27500ea2b840b08aba83530044023804d052a32c40df821d15be02d465a8cad16ee14740d4421d806e08544bf816c837f291c548804d037e0cbc5298a97152a058454c41bf837e23c41e341bf953214740df8005006e0a5451f41bf8d8a1bbc1068a9480eb00dc10e404780ea011c60141ad806e2b22023c075162601d40238011033332044a786d5037e322a023c0470a4e280a023c075191200444aa82b5008e2b4c5b5819902d6321c21c81ac856b322c14a819b190d0a5673b80eb0ae615bc2ad8940833319dc4c58b810a3a04a203ac29516060a5403a8b1711f204b46808aed06da2c82069c12b0d3e0db4576407583420a5458f8b21059e066415a803504a2084c1e180751db21054069429580220a5400981670daa00f417081bf07d22de2170cca106ce2dba165c57b054f149c03242958022068414a8c0f0a4e051c1258394852b06844aa869d0cee25fc3904235807a2e445ca81f387a6253c36a82a6837f0f4c18840e9895a053a016c5a903c500460168c37005a02ec0748c49189e0cb462384a70a42004458540e9805a06fc07481f30a4208d20f9c02d188506fe016837a80bb12c402e402d87e200b463f41bb8a4e092a016c3f1005a2c52052c29d014906ce39a861d0aa500b61f8802d1b3202c4646416184e60efc1ff405d8af607cc170402d805a0fc45b6831b192e09cc6fb805c812b0f0c25882fd012a0c5a05ac2951d4e058468d402d87e22b541f881b3006e051c64a8527005a0f042b780b50376144c18a8375059500b601b802c83670fc41c18c8f03662a341f88ad5037e01342aa8171192a186464984638cbe112e2da8210837f2b5401b85c1005b20940168b6c83672b5401b8c91036606fc649827507ee32521c1c3f1192e112c1c18ad48897147456a8c930b820f04026833f180a05c421c85a316d90a0e01b8282836700dc10a81b2868b3b9c1e5837508960cfa141c0af05050a060038d7d07860a041d540f5806e2b6200ac0e5002a02ec63f8463070203941a280db0026005402080f4868b005407280bb068a31fa232c5a901a90d1600a846301ee0d1407ac38108d2165200acde903ca0e64146801508c60e040728465002603d41f9874d1ad60b1a07ac78f0e9a23d407a401588c60e041cc828d08ca004c598826b0d3e0054621446582a60392231c159073237a414681e508c630e218ec31d042105660ac8eb088c304dc5e1445b99361f6454743ef876a2dba1f0c453023213bc361846e868b) (ReplayFast.packedGroup 6 0x4dc5e3829308a6134c0ea42e3826e2d2a170c51b06950b7e1968b6c85ab2de42908b6e848b2b646548c83048a3022155c3df181a2b742d18cb2831700ec064818b055605fa161c0e1078d0aee05d81b917c50ae61d88c06856b32ac28e8cae837f06fc63f42b1865a2f12156ca990a3a2a5212dccb50a3a32c200cc3cf003108ae0be8abe841f096c1158eb7064233ac10742ab8d022d4a151cc8102fa2f1a150c32d00a50a5e6a58afa8397072c0e6429582fa0a22145cc930a3e3232144cc8f191a028c602813717890a1e1148c828503079414142498492326213ac0411871095e01c8646802f005c2834255919e0a2a0b0c1611625094e10f8ca084a308fc58d424b81463042124cad7085a2c5a121cc931966329464e823f163908d60598301180d08b619182b1162d08a65e183e118fd08760e88121839e0d4c0908162842f0a34101c1f106b2383401382030a1106de294851d016a06dc64b421582261c146738ced1936323454781f101be0d6470680270a120a34101c44d09ea177a0f9c8a50b850756340869d1d2506fe1968c80837705f45e441b78f1e234c54c82bf15c200dc1db806319da04b40ae8d190052006c701411785c60c22070c11701c106b669d837c8353139c208404b80960a020cec04d082d045e01e8394822b01041b040e581aa30ca00ac015002103560728010819f036408a406780ce2c22047c4a7019d019e0338347022e0f1a033c25701aa30ec0478066822f00fc61c408f811e149c1e1832f1afa38a40b983cf0936046449d86d0811f30d477b814902e6195a00dc44d051a04cc306812f1a6a02bc00c8343003a006c0ea811b022e023a00cc28d006e04cc30680af0816069c0ea8181072200620ccc6ed116d019e61c83d3007e019c6214189831216ec6ba40d588b203540c8c527069504a61e0829681ab15f406a8190814b036c39d402d9b022f1a015cb750a3a2de2014cbd10a3a2f32012c2bb151d00460088025186900460128b09004a00a41a38199002100a60128029005606ec231814702e60ae2014c011004a00b40ce8f5500fe0fe40948935005202920cec011004a06ec0b9841d159504a66218c3b17d62ebc167834c805700441a0802d005604a41e58ee707e6148c19f8443052e3bec2b8837e825304a40128011032306440ccc085187100ae01681b9025200440128c39007e30fc09786cf00562b2a0c8c34f18be147462d41298a4e092c293802d025203640c8804d09623ab479d83271e2a08420c8c02d004a09540cc8173078d04a60168199032204a20ccc3c101aa16d419f8429066906462938ead033a0c12094c011004a0954776812902e70fd4621402d805a05cc0dd8011004a3164631808482e700b40088025037605cc0808c39002623e40f94173987200fc1e98067176e00fc22983d71c2617e2016c02502e6064453d8acd00220f4c01f8025025e102c367822f0056318401680d4832300441e9803f004a06440338acf1502102c06a822f0059064609786cf070210941a7879282e7009461c80251dee009461d80111dda1cdc012852716ae2b2c62180f11de2280c14a8c4107fe30fa0b6c4530459038e56e851d15c100ae1e98734804b00940158b12804b00ac01280e300fe11a432d83c682c3021464040e380560aac01580b5037603361e3803715a500960158011004a0664009405386723202012c02508c600ac02980108187001438b86ef036d014e05a81bb00a502864828cc080a704641e38955035900ae050802b0022030c1c080531dca0c8c45f859480a7030c1c080a100560044009805307e618a416a40538142030c1c080528187009401580a101860b2c58b40c38186197c22580528187152407140a18056004406180a107e600fc77686770d3a1c9c0ba80848143028413980cc8187004401580250186197c1f9844b02c23b941588eed06c50586009895506c5030e0158011018605cc0098ee505620d42061c1bb0186051e06d819081870b2c0618eed000a19dc34e87210e4e04ac47b851d196900ae015814705e500ae01581470715038e0718b1e828f00ac0088147070234440424147807e0fa41e9806716f1033601f8d3b078d00ae01580cd162e0094131807f03761c240b681e5038619e42a4812a805703340a38b1700560a0428d82f2828f033458b8b0304a2004477681a10cee1a743938b1e81c3094458140cd802203340a381bf027e04ec0dd80e11dce0f2c1ab833f087226244e740e196de1e3c0704147819a00440d4832f028e0f940a381330c6200143778eed0d3a19dc1e5833f08720cbc009829b0e4e05820d4c1a9019906fe0dd8c98835306ec0098173807a0d42066c011019a05cc03f82b11dda19dc34e872707d206a20d9c15f193d06a60af8b9082e70334008802502e6326407a826302da3bb4129417382e60ac41b84173809a098c293816d03ca05cc01b8abb157e09cc229874b0d5505ce1f48eed08be3a520b6c1e103be08dc4c288390ebe39641444149800a1bbc3628148819b004406681471dda1a7433b8727000a1c841398b7102c31bbc36281490026057c11a41498a463d541e08357067e10e4210849b1dba0e920a3c035007a170400940cd8022030c77686770d3a0fa422f81c303ca07841468b4b11ea09aa061c251072901fe02685c0808f)))) (q (q (q (ReplayFast.packedGroup 6 0x2e82011c17901361e3c6448c8718fe322c011812b1a32185c15c8c83017e2f0c0d48a8b13b21bac6428433180506a60a98c03060e37820c2c22301ed05fe0f883fd026a0894362871f19ce085a0bcc06319022b4c01d8019062614b43238c7e8273133409c41718956301a0b1c7050405057604280a307c2056e15b8aec813310f404c8980829b327c6508c9d025b175428e8eab0245048642f8736819f05e46ed4063803214b403140cd81460ada031c0cf0a360d2c03180cd019e00640a6851b0242257446980e300720ff409680890dde18dc12d814b0872087c4c18b7882970cfc19e83770295048615783c11eaa00d419f8357024210e40618c08829b033c00c80cd08c601ba067c0cd00c6033c0a6864701c210d4115803902fa2e820a6c0cd019e018c56a8c0502e200e40bf8bc5086a091a067c0cd00c6033c01a80e1055e003406e80f3029904f6255823c819f018c32380ce824304b432983fd0dde0f047aa833f06ae10e477483cf074a126c2108b7115b2379c65440cf96da2b546028c8f02e2325c25583ac819b018c0668d99019e03a60dc878e819f1e3c11a83fd0e721bbc294812d0c6e030434e8d1101120b541d1839f04ee10f44eb858b1bfa02f46898291022d033603182350c8e2b546468c0516da05c464b815b0ca203a2031c0cf00c6014406640f181ea2c62066c04d055e01bc06681d50d861bb445b88d280c7033c3c780cf037204ec6cc80f11b3208b41fe87390dde048464c8b6f045a030434e85290a36041c03181b307120bb413441219b3208b41fe87390dde14a42908063845a146c0838d11117e0e7c5bc83a300c609dc4eb843d0b160a4408b80bc81e3054c09b80f102ba00b2067c12104c604f4067864702fa0a5a067cad5162a2f1401b80ce827b0484131813d02fa2f14323814d8342061209ec121026301341574121825604841168004824305f40958153051204dc1fe80f18582075436186ed116e2b6401d8c98819f0a4c0314051809a0142066c263009a0abc01440b3846a054c116405d809a017200cc01901662a2a065ca6514de04dc52440b3803228ec05980cb006a082c01c8a8f14da0146157840101b60142065ca5302ba04cc0608a630c621a7406c87c7152e09dc6fe828d019d02ce00c8a3b0166032c105832d151d032e00c8a3b01662a445298a9902ba298c0788a6d04c600940658a8e81672a445298a99151a03c453680b3006e291c09b819914c502ce5488a8d153205745318137148e08fc5478149152a06dc32b401b81a20dfa00cc01b065a006400d8c8115a600ec143401980320cb400d4019803604f4059822d02ba08b4060869d078e0e8c16a802d073e22fc775846b003237f2059c069016608d41f7813705820a4c00581f105b902ce0ae83c70e9200b2028c04d0962087417b8cf107c6058a00dc13d0036322c5b58ad300a2083c05a8c8703360f1c06686150c72065c01a8b13180604dc5e1822907b6320c17b84b101b60482028c4690299006e09e801b006a02cc1578051030a0a5c09881d903522bc20eccae1006e2c820d4c0e1006a0abc0d4803715ba062c0c880f483532c740c58b190962104a098cec515bd014609e81d301e60a4c13382f7039e0d4c0f281311cc2076419086810cfe0a7c30a8d0100a237f45bc839716e901465bb8adf023a0b9c02888ec830b06140d48abb00720ada0d4c2770352186c5d0802917a22f3409185d503161c0c5e4858b0962036c2be8e46835309dc21a8137048a10f4155818b15c200e4608418b8a3a0aa41ff4185996a2ddc0c28ade81fb0fac40e81a907cd02ce00d813d045a02cc11a807b026e062c16083ef052637f408e86970c7e339c69780fd03b6076426c830d03de376450942c185822f1a0c5cbcf192a2b7c0c58c9e830b2f3c0c28137139a03c4607401b800a1bbc09e82f30a4e083c00d8cb516f232cc1a58ca9078e275c0db849b03562c8200dc0c102ba1a7400286ef05ea066c56e8b7519262f346fe8277069602f465283df1c5a04dc00d8b1c85eb2f3c5bb8adf04b60d2c65380f1085a303c09b8b1e85e704f41a880c102ba1a7400286ef05e632d464b8bd116f22b8465081b91bfa32a44098e2d1822006c09b8b2085e7001437783c705aa14840d98277037202f468882ed8b92275a171c137180e033c60482b9894e275a15bc2e31675083e1e085b502523d54199837e827b04f410742878176320c00286ef0daa0cb412acc8b08d20adc640413d865a04f412a822c841f083c0af80b515a60bb415c803700722c4c6018401026e0a1a176cad3016a05360a68c80857302d41e3420f8342083a125c42f0cd9092600286ef059e087c255843905e9083e0af820f0af6111c3e38e3b01b6036421782350b420574060826d17a22e8434e81a2841f083c116823505e604dc1da803b15c22b5456c8abf094e0a4c211420f82be1e3c0ae800501821b1437786d50d3a090c1078ae115b20adc56b420f8f1e074c1768301041e04dc124854116320ec4590420f8f1e083c650824b1951083e15c81a304da074410781ce85730ae4604430197a22f1c1d88bc885db325c64783b11919090e3c78243194a32745e68137014630320ccc29308a60bb40cc81d481a3121c06842fd806a00ec1578c8080bb149402e42f3993208b411a8c8d16de) (ReplayFast.packedGroup 6 0x32a45b883c700b60db44b5803500762d145488c0903ca07b456c89511c1e0984651849505a5000605b838100020f1c1c78035046a09841604001816e028c05b8001182201141c7826117a1000605b81251a3208fc745845302b602dc0928d01017e08cc14883c703ba079c0f481ed0c4610ec68c8e8b08a2114c2388439011a047c383834100be0e04000833f07a20e1c1e586b71a62090c2f48536817f02dc00c8c43024a346405f8c3b094e3a2c2298647034a00d4611800c817f006462180b7024a3404033838116ae02fc62082770346054c00940bf822633b409280190702111c2bd8df509362cbc167801301b604fc20440b7816e00ec1c0878f0a42146c1c08019068e0224570834b008e008465740b7816e04cc68585210a360e0400c8107068e1e3c0ba81f912d6093c65781e515320de46ba40b78a36148428f801916c2041c1a582f1173a00845cb8033016e2e6431a8a5c807f0dcc1c0803f00320d1a01fc51b0772041c01f836900d202fc5cc8cdd1562331c0f5824f0726209a05fc0bb03da00846668b81153e09ec4138393006500fe1dc851b020e0b3429680bb017e01a4754803f018a0bc40108965156103166668b81153e248c663403f968e2bfc5f4803f14d102fe00c8ea900cd00fe0f5827b007e07da010c0bd1ad602f40108b78811b0b241378268804307b404681250ea204ac33c80b9051e0a4408c87f3038a070c1378265048238cc11880211a0d02f60fc81ed12d619dc3f986ed1a1625241c08019008225c4009828d0702048c29083931952360421388be816700645ab40b1977e10f459c40ab806e0522050c019186d02562e2858a81231c7c283407981660f1a031c6c30dda0832030c4a702e1015e04a80d901b6001c0d583eb103a10ac1dd80bc804709ec096401b859e04f200cc0190342008a00cc019013605e200cc01916de00645ba806102f2015c00c83bd0a3e2de40be80a305ca0adc00d406182f2015c030801916da00645b8851f0032028c0be82b703a90186048817880af00645b5405187da02aa00dc03f016223e200cc01b0032008c1af8449086d006600c801b80a2026c0118051017e008c028857900361e3c6408ca1054608540808063180e326403081150491014e13f81d08037006c03c8d9902321fcc58a401b80a2031c03c80570046014400d8d990529006e029801a80f301e402b80510122026c3c781d480f3014403080a080a7031402180530af6054c03c81851c76111c217845d1b4e23f2050c0510142031e01180bf813610c422484448143028402880bf019a026c3c780c7195e094465140cd9532291c11f8a90817f015c05080bf00ae014404d878f019a03cc07b86470256044c1aa80410c0633b4382828d0406350a066c057019a328c0cc8bca819b014404d878f018f037c146812b0226180c6768162817f0094548819914c604dc0d440a180a20284028802300371f1c71d844701b60f2400d833c80af015c63f4079817e0b6a02bc05700a2028403c8c8b162608fc64140798142008c0638a0d1806322c6418137094e2f0c498835700f1031e05080050dde1b5412a8c82814310c418e405780a211a4048809b00ae02845068c031906040411440a1800a1b1436a854100c22c8c1728b2880af0284506803f190a2a2c6018b131906015c23040a1800a1b543778255014102460118063888e055419e80d10b5d018606285cd00c603142e6804300c20592031c0ff1bc10146028815f004501460318051190d014e102827c80a3018c63f80910a52014c0288c80812314a40118e3b088e0242027c3590d86185402740bd82960eca05bc477033e001405e823905221ce408b858a80a30f1c020803b07b22b245718137071e2b02011c051004612d402880198a5a0062028c02300a20afc031405180460afc028802315a6320c63f80b705fa052205bcc8b190e02d40cd8229032e098c601405180460afc05b802315a601442318c03016a0e6a05bc023057e006204acd1b012a0f0c19580c7016d02965068c02804705e404d802319020e245b780a51932327c21e814c814b05e4052809b0f1d02960bc802319020e2404d82a31dfa10e40a6402382f2026c3c78023014a05e40be812b019a1d6447c8144819b008c57d803f0289008e05281790046026c05d815d035a2dc40be80cc82bb05e404d878f02f2008c04d80bb024a346431b812b014a05f40ae8137028a0d544f58041051a06dc607415d83762f445e7818b179902960bc8023013602ec5b58c890542320c4118119089a1fcc6f18b12804705e4011809b02ba02943c78161191e2c54095803f036907560be808516322bec0518101160505860bc802301360574052878f024a021468c8b2116320ae458f415d835a2db40428aec814b008c0bc809b014a0a2c58a803f07390296011815d02f2026c3c78125010a02946808b21163e040413b81a3160505760bc809b18fe014c0b0402382f2026c0118d3b16d62db40be815d167602fc5b841a99522028c5364023804605e404d878f035205f41448355051a049468c86370c8e090c02081b7181e04dc5e741b782f2026c3c781b71046062c2268c111bae2f420dbc27702f2026c3c78ca905c606ea0d4c179017e02960bc809b0f1e04940be8d01179e2f445e68277025a068c2be8439014a)) (q (ReplayFast.packedGroup 6 0xce6368027804e0b54019802700520a945764033804e007459d8033004a009c0148b79006e106c5b5836f12ca2d2c4bf899900b900de013832d16da2dc40438b6a806702cc013c019004e0132016c3eb1ced009e170801d0066009c01281eb17922f4401681a1179d00ce0198025023a0b840f5851b1906247c0838c888067259c012402d887a030a013c2e11a2200940f5801d0a3600b408e891f020e0e7a00ec04905aa009401b80190052009c1e58049003a08d41a3803304e611a201bc03f002a0fc401480270796012400e851b09d600dc2e8805f0642079404e8565046a366403c8318804f0cfc013804900c6009c0248029008a031201fc0490189009e28d80650afa0064024801d002610e4014851b009e3bec02880190092007401280290a360d1c688839f03d615bc44f8239026a07dc18c86810e3a0184676827b004e00fc5c640518092010468882d5073e32844438468809f146c0148019009200740098439004a04242a88213009a086471280410cee1bb41298d10809b0d1c024c029004a003c1e085b506760cb4024837f025200a41e0833f06761124024c0290782146c142840701d60fdc1e64045806e3a3c110818e806f37ec0d782991182078200ec049003a01340128045002a00dc0f281f503d631c4014851b0ade35d428a818909260ea201bc0370426012400e8051008a0054014807d009e2c3a03ec037042601240e18677003a01440228015005201f4197838d018101f601b821300920074014804f809e0a3402680d71cee0f041ee82271dde0cdc2a3849080a3023400e404f84e20092024c01d008a0234033401d808a035c00e82bd00cd007603f802503d600dc1098e250ce2339c0eb822f0c1e19dc014800f018200d4024804f003a22fa027c07f004a07ac01b82131c4a19c467381d7045e33b4742828d032a14ac0288d98803b01f40a0801c809308b4024804f04ba381203fc04500c700540624037808a00dc09b8066806f00a401b8091008a009400a80c5016e07ac16a8ca104e61d84019807f0366172445f81b9104e0aca01bc091008a023400a806701260094196804d0052146c1e0832f1d5a040c2a78565006e2c6458a8b1b00c61c7412c4037812a0b7c56a8c91006e07e204ac0291cee0f3c012809501ea00dc0318adb13fa2aea04ac029004a05240d88ca281270cb40268029004a31ac5878e7707820cbc1e78103071a06c46384091808a11a40468067002a31a401281eb00522c4c048832f15a5024601b8381037e00a428d83c10a9e040c2b28079190902360148025001e022c07e407f8092065401281eb12c621bc0e2828d045e19c40288ced0a563662022c26100320134062829d008901e60128359000a0242022c5d1008a00a406b851b00f21f9410d88c103a20bec2a6857104223bbc3ef4079808a00940078138808b01140fe8e36808b098406b804507aa024c1098049009a00d400c8b0f18da2b4401280af026a043c30783af070a069c19d818106ae0442037c2af0051013e6e987731c0900ae1ac8280805300a43c7802500f2006415f817301c607ac0158549006e02d2015c78f03221e3c0d5849b005201e4012801902e607ac01588d3104e022412d4029809e15fc014878f02b2004410082bf039a0bdc0e7404f8f1e0564008851b1d72096a01ec4eb01a900a6014878f065a01ba014c2b50f1e00a403c802b00fe00f44ae8025003205cc0f8851b033a041c469825b104e3a7424d86770356013c2a4407f804a00a40bf8078805300a446981910f1d00a601283590f1e056415f80e30a9200dc4e080290506079449a40759c0222f40e54025811a006403a807f004a1e3c1a38d1105aa14b46cc8095087e0f2c18c833f011207b421c839f018611a40008ca0812b03343c78521012a00d411a8261178e32046e781b2812b148400c83470f1e0ff43778739036610f413d809513ad01fe03a808d00fe2a64548832d0a3a2a3454a83c10636207451d80ab148d030e13d88271d3a1714315407f8032146c196807f02e6234c061802b01be098c01480e90a3a37dc2298849020e32c2074c32d0a36325c2298849020e32d206fc07f12ba037c01ec03d0072152443980e281bf01fc061851b01be152405a824d01c5037e25b81aa8187006403f817303ca07b415a82a71c920de428c848f0b1e3a9a05ac1930cee00640b98f2703ee2dd413980b480ff0cb41e0810506363d543a0807f01c20d5c00c8067067e10e400286ef0186325c647821f04bd030e19f84390a36030c5b88ca303f2320a03ac07501d1033665080b708d101d605d808d00ea14740668a9507ee083a066c51d0032146c2318009019a2dd461f8cb115ba09ec0a3895d007205ac0fb843903da39246554075811a006428d8c431532118c0048b7904b609ec06680e31966070403a8c1102a61522066c6b107860cc4108408d811a03340ac80110f06037c15640f782b2004206fc0cd011a056415383c1067e16d403f8335085212da066c08d004a031e3c18014811b2a0c04680c5861631b2046c46300f331cc28e8c7680bf380410d81cd03a209fc46040539c0208dc10d8053035d016e06a8c2c800302dc1c0800100f2000405b8085017e0e0400c83c70082004c06d815302021f1c57d8293058d000605f80b7024a048c6808d0b0002) (ReplayFast.packedGroup 6 0x6c011802b004200045b780a719410006000801a8057006461c80bf1869008e00c802100462d5c61a8067188621cc22b40238036008401a806300462b4c68c84051915008e01a805100c61a7c68c802306da01fc590887315c1008e5bc84051575008600880d701b2008400c8b4b1846004c1fc8c11181a008c0d08c0e8043003c625401b9cfa003c00d8c3718fe325c255802116da0b3c139836d0b261a7421c86551a36053c56a4021805602446288cb7170609cc0108cd48057003c00dc01918d5003e00880d901ae006c604800f0022035c00d80d9190601440b388211631003e00d800f00220364647401b801e006c0158159007e31fc04c8b14807f006c0078e7c8057006c0078e7d0036003c0488c8c8037004406c80d50a5a17440fe81fb007e19cc008802b003500fe00880d71042004406b803e8057036406a84ed000e11cc2e8800306ca230417c807700e2027c461401b824e0042007c01101b20d04007801b01ae056401f400f8056003c0128ca0801f004406c8047193200ac02384ab00f20b140318c81193e15e40074047804a00ae00880d7180e004406b80d91822302411f8f43160500465e18011008e036c00480bb083600ac5dc8bc7139a2cec5e28ba100fa02141468399005900460088bcd008e00ac06d801900262f0c004841b178e27345d7835b17a1011e015804700322f0c5e38baf167600045e280bd00d22f2a023cbb907e201340088bc5179a03545e4808b1a3200ac04889050582252c5e882b900ea2f3a010c05d03450046023801100ce00542948bc300d62ee415d804d004201ac0348bc480d700ac5e3802b0022011c00a815f03722f0c0558bc115f230bc5dd83d301621a9a008c0470056005c036801107e22f1409a812f19da1b3c0358bc6808f011c03684650731011e5d78bc30a52011c00a8bb9057601ec015808f00d22f1c010c0211795023e06e813b00562f745ef8b3f17ce02f42538be1011e032c0f5882702be2f92047c43f011e00ec5614047802a2ee45d78047003902ae0008bc6808f00ac055804705a22f4a055c02b1682010415b40478056011c5e3404d80562f1a023c04d0a4600ac020801301b602f40328d430af2011a026cabf002a2ee4015804d00762f1a054c4a710e9006e00d80d480db00645dc406184e60162025c58900c100ae0158bc301b60b2c20d8bd1179e274c5d082cf00c1006e00383c31db201b400d83a7080e055c18b402b815602a40578bb90a4e012c27581590f0617445e582b1157e2bec0158a62815f03545d640ab80322ebc054c5270342064402580dd07f204ec0548bd5167a263c5ed802317ad02a6028867901ba04ec0548945128e1cc455c40a984e6071c4dd8abe814f01741b640a38c1e00da04ec09118d902660b38050812b006461a406f88a601ba021c2351a02054c2758009008613b413688e110f233947708095051a006c2d687a70649025602185cb065201c2004ce3b0012111c17f4009888e160419f80090b0209e406d84b880130e840044073807205a200dc3c90ede01ca007c00f0035023e007808e810b003c0424093801e02e2048c00f0145023600780a68117003c37d4089801e061a043c00f0ffd01fe007817a80fb003c0bb4059801e016203cc00f0da101be00784ee80d7003c2a04063801e0492030c00f01f5017e00783e080bb003c1b54051801e04aa027c0390039013600786468093003c3054045801e01aa00bc09b045900461f88b15001e013458f80490022011410081e50f06148c0dc8127002e2904525840f1485005e093801715e62ccc57e809904ee2c9200bc00f06b2005a026c05f0021005e2cc83cf1b72005a024c011008a07f410d81d1002201140fe821b0a46230417d85590a9901162e88010807f003c1614017801e005a01bc00f0225008e21e8022805f003c0174033801e0462016c033163e2c4c007813b005a019c0698b20806b003c12b40339642003c58982cf01f62bb2016c019161e15ec05d87c7000e13ac01684471c760cf4206837f114a0344157824a805b00643c18b0e8053003c0854027801e1652012c00f103100761e3800f803a003c1c083f11b31007600e800f070200a40dc8d10803b003c00e8d81001e0634189800f87e200a4016800f1b3200dc01981b91a2224c40308ca0803f0b3c650400f804e00b400e8159001e2f1463f8c05192e2c540a882e1191d003e013802d02b200a407b84df004a003c00f8ac7160602bc1db860f09d617442508f12803f009c0168159005203dc747802909be00d401285d103ca00fc00f8ad305062c4a00fc01d003e2b843548abf156a0d342be8ad8803f00740128eed026a1a7430788c70506007c5908afb059e03e4135403f80520d5c7aa403582b20382016c02d007e00d4037403f9b3200dc01f80338066009c014802506ae0d6418c8201015100fe01481b91a22114c48686c11a3202241cf8e2d05a900de00e8bc680670054013402d85c200b400e8d991a2204d40028ced0dde22dc5e340278066009c016c1310051009e0168033065a009c6358bfd000a1bbc013801d177200a463b816d037231ba016c02718da009c1968035003a00a45dc8c6b006e2ff401f838d005a2c3a01fc0270052146c73c83c513f60f3c756849b1e1631ba01bc027005200e475a808b15a1))) (q (q (ReplayFast.packedGroup 5 0x17440f284eb000203cc00381e30b960a3405682e70c26183c68081351bfa00e4656807515b5009e00a85d103ca000408e84eb16363b0c103818304120d0c08684668013009c0188357002a13ac3c185d103fa00cc2be80090afe07cc20c833c80670054146807d006500c600a857d0ba2079401880338f0600cc54b819700ea28ea018c07d006e0a346768705115a0d22004c009152d009e00a803104da009a018c001039e079401840278002047401380510c761a7c0a180e68063028c78f402d800a00840018025002a15f400e800101b603cc15381b9180e270c482808b008623e2014c00501b62d2c00e80050042000c0128b7903222dbc25681b916ea05bc68e828d1b6900965b1801d000a266c004804b18e9007600280db0afa0a9c00e4003817631fc05d8b6d017631ac61b8783001202ec64a8277004a2a3401481e500060732014c0bb0012325413b800108aa0a342be81e30abe0192012c0bb01b630140008d91151a01cc2768ad4804300840de8014804300a45b1400f859e0222002c025000a003c63c80191891003e0028031004a003c6374005804a00b464180010526024c0108061000a0b5a010c00101e6037409d8021139500c600080f301ba00945b28019138900166418b71000200c41498061000a30ea018c00501ca0094016c02116c90016012801916ca001463c402587e2323c06a81d3190600145b84013800209dc22a40038392000c0ef4005800a31bc0d08c990066032403a8ad8800b004c1468c6f1bf61e0c1cc81e103fa19cc02880f10009004e03e8ca6801f00640148c3b001e09dc00c80db00ce015c0098009004a3172014c021004600440dc80db037a00545fe8009037a005463a8c73032231b41ad8c76804700840de801518d2008c01480db003b029400e402980ae01fc0164023837a036c0c880128043320c00881bd01aa31ba00fc29300c1006e1bc8e4905d600c2008c273001f000414980588003000400880d701b23024000801101b22dc4000801101b2320c00780190002004406c8c3b00c63404000801101b20db4654400f80220364000800f18dd000600d800f1896003c000801b0139000619680008037000419680190002004406b801b010e004a00dcc81000201a4296801d0032004406b8013008209d45b7801f03fe1d82000c0230002008400d800f002203646348b63012231b41fc82730052022c4be86371a02346468d84390535008e00880d90002016c0078b63004200d463684a90082008c06b82ef18e6026c56882d9097616240674035801e000401082bf009e2b42011c001001e31a2000c021004600040488c808003) (ReplayFast.packedGroup 4 0x6400d801516b1006e001800108a6012200ac015087239240008069000a0a4c0468a56802b01a400a8b6c801f00040348005052600641ab833d067610e400a800f0776006c67284490cc1006e0018357067a10e400a8069001e3b6434e86ed0182108424d801b03562af200dc01906ae003c0018005067a10e434e86ed0842126c00e8001083e113c20d80f301ba0054060863902760a4c27e8273088203bc1ae84c30d8e34cc00d8d50803b06ac033401b80aa0ba2007c001067a10e400a8069000a0a4c00c800f1706314411982730d3a1a5422086391a162a84674801a801f0cf421c801500d2003c5b64015800201bc001400f867a10e403480010006003c037833d087201a400c8c37000a00041498003046609cc34e819f0dda00ec04b8aea801f10e400c800f186e00140008293000608cc139869d0fe6110431c86ed01da025c08d8aa71da62cb2007c43900060014000808104e600aa004c003083600f2003c00100be000a002c003000a0fc463f400580be0002001c003000a02540118b6a800b000c00c8005000e019c02b80070006006400280bb186e02fc61c400780060004149806100060004003800f16f1001e00180010526001406d808300b1000e0028021000600740128029005a002400a84eb01b6031c54980270476)) (q (ReplayFast.packedGroup 3 0x2a464a40118012001c635400f8012001c001841b01aa30c2005c009000e001461b8c9318d6148c2e88e4b03ca3ae464a801316d900260078001000a00244a4800700160282004c005001e001c004800b00320044629400b801e006c00a800b0a5a0024549401b801600640048c3c801714b40078005000200644a4853d0002001400c800f129214b4149800b14e9003e007800500020a4c022400f8032074c0038009061e003c0f6852d170d003e00c80070a5a2d62004c0030002017c034800f001231aa00ac00504e62594000400f801e0014000801f0029003e03480050006003c00080150806028200ac00f00d2) (ReplayFast.packedGroup 2 0x17800d07e2002c0038009001e00447258c97000232540018007034232341d8807515a900060038c9716da0014001800104ee10f409083fe8017002c004c0070006106c0de80d5001231aa005c013051a002a009c00f0022000c20d80070732078c64983f900a6005c6468c9716da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26617 : (runProg 6 (evenMask 217) (s26617,get4 s26617 0) p26617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h110 h114 h115 h119 h123 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u123 (R u119 Z3248 119) 123) 127)
  have u111 := (R u127 (R u123 (R u119 Z3254 119) 123) 127)
  have u95 := (R u127 (R u123 (R u119 Z3255 119) 123) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26617 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1019,(R (R Z6301 u21 21) u85 85),Z1019,Z1019⟩,⟨(R u48 Z2048 48),Z7414,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3327⟩,⟨⟨Z308,Z4605,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6805 u125 125),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4937,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z7068,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2646,Z3758⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨Z1871,(R (R (R Z7247 u74 74) u89 89) u125 125),Z1871,Z1871⟩,Z2958,Z4006⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4333,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1139,(R (R Z6462 u21 21) u85 85),Z1139,Z1139⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7460 u125 125),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3384⟩,⟨⟨Z346,Z4703,Z346,Z346⟩,⟨Z1413,Z6848,Z1413,Z1413⟩,⟨Z2306,(R (R (R Z7666 u21 21) u85 85) u125 125),Z2306,Z2306⟩,Z3572⟩,⟨⟨Z569,Z5067,Z569,Z569⟩,⟨(R u96 Z1648 96),(R (R (R Z7117 u21 21) u85 85) u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2698 49),Z3813⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5368,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1905,(R (R Z7295 u21 21) u85 85),Z1905,Z1905⟩,(R Z2997 u114 114),Z4062⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4430,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1203 32),(R Z6731 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2162 u34 34),(R (R Z7509 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3427⟩,⟨⟨Z378,Z4758,Z378,Z378⟩,⟨(R u96 Z1456 96),(R Z6921 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),(R Z7713 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3647⟩,⟨⟨Z622,Z5127,Z622,Z622⟩,⟨Z1765,(R Z7180 u74 74),Z1765,Z1765⟩,Z2770,Z3860⟩,⟨⟨(R Z905 u50 50),Z5603,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1956 98),(R Z7331 u125 125),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u123 Z3088 123),Z4114⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4522,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1245 96),Z6766,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u123 Z2223 123),Z7547,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3458⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨(R u32 Z1522 32),(R (R (R Z6981 u21 21) u85 85) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2459 48),Z3680⟩,⟨⟨Z668,Z5178,Z668,Z668⟩,⟨(R Z1844 u34 34),(R (R Z7214 u74 74) u125 125),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u127 (R u119 Z2833 119) 127),Z3879⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6018,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u119 Z2009 119),Z7364,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R (R Z3205 u110 110) u125 125) u128 128),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4286,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R (R Z6353 u21 21) u85 85),Z1037,Z1037⟩,⟨(R u112 Z2064 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3337⟩,⟨⟨Z315,Z4615,Z315,Z315⟩,⟨(R (R Z1358 u74 74) u89 89),Z6812,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3531⟩,⟨⟨Z545,Z4959,Z545,Z545⟩,⟨(R u32 Z1577 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2652 u50 50) u51 51),Z3762⟩,⟨⟨Z738,Z5264,Z738,Z738⟩,⟨Z1879,(R Z7260 u74 74),Z1879,Z1879⟩,(R (R Z2970 u50 50) u57 57),Z4018⟩⟩,⟨⟨⟨Z187,Z4350,Z187,Z187⟩,⟨(R Z1144 u85 85),(R (R Z6473 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2115,Z7476,Z2115,Z2115⟩,Z3394⟩,⟨⟨(R Z351 u67 67),Z4722,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),Z6857,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R (R (R Z7672 u21 21) u85 85) u125 125),Z2313,Z2313⟩,Z3596⟩,⟨⟨Z588,Z5071,Z588,Z588⟩,⟨(R u96 Z1653 96),(R (R Z7127 u89 89) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,Z3828⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5433,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1920 u97 97),Z7301,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 (R u123 Z3038 123) 127),Z4078⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4446,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1212 32),Z6739,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2176 98),(R Z7515 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3434⟩,⟨⟨Z386,Z4768,Z386,Z386⟩,⟨Z1473,(R Z6935 u89 89),Z1473,Z1473⟩,⟨(R u48 Z2361 48),(R Z7724 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3654⟩,⟨⟨Z638,Z5140,Z638,Z638⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7188 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2780,Z3864⟩,⟨⟨Z920,Z5727,Z920,Z920⟩,⟨(R u98 Z1963 98),(R (R Z7336 u21 21) u85 85),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3125,Z4130⟩⟩,⟨⟨⟨Z281,Z4535,Z281,Z281⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z6778 u125 125),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u123 Z2231 123),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3464⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4905,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z7006,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2483 112),Z3701⟩,⟨⟨Z676,Z5193,Z676,Z676⟩,⟨(R u98 Z1848 98),(R Z7224 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2864 u55 55),Z3973⟩,⟨⟨Z991,Z6066,Z991,Z991⟩,⟨Z2016,(R Z7396 u125 125),Z2016,Z2016⟩,(R u48 (R u32 Z3280 32) 48),Z4206⟩⟩⟩,⟨⟨⟨⟨Z158,Z4302,Z158,Z158⟩,⟨Z1041,(R (R Z6402 u21 21) u85 85),Z1041,Z1041⟩,⟨(R u112 Z2071 112),(R (R (R Z7433 u21 21) u85 85) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3353⟩,⟨⟨(R Z322 u3 3),Z4654,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1371,(R (R Z6822 u21 21) u85 85),Z1371,Z1371⟩,⟨(R u112 Z2281 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3540⟩,⟨⟨(R Z559 u67 67),Z5057,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1628 32),Z7101,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2674,Z3767⟩,⟨⟨Z748,Z5279,Z748,Z748⟩,⟨Z1887,(R Z7269 u74 74),Z1887,Z1887⟩,Z2978,Z4039⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4362,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1172 u21 21) u55 55),(R (R (R Z6490 u21 21) u85 85) u125 125),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2131 u97 97),Z7492,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3412⟩,⟨⟨Z356,Z4736,Z356,Z356⟩,⟨(R u32 Z1432 32),(R Z6873 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,(R (R Z7679 u21 21) u85 85),Z2339,Z2339⟩,Z3616⟩,⟨⟨(R Z612 u74 74),Z5091,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7151 u125 125),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2749,Z3832⟩,⟨⟨Z830,Z5437,Z830,Z830⟩,⟨Z1934,(R Z7309 u89 89),Z1934,Z1934⟩,(R Z3075 u59 59),Z4091⟩⟩,⟨⟨⟨Z249,Z4462,Z249,Z249⟩,⟨(R u32 Z1221 32),(R Z6751 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2200,Z7531,Z2200,Z2200⟩,Z3445⟩,⟨⟨Z403,Z4778,Z403,Z403⟩,⟨(R Z1490 u21 21),(R (R Z6959 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2402 48),Z7771,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3666⟩,⟨⟨(R Z644 u9 9),Z5144,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7196 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2785 u114 114),Z3870⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5744,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1978,(R (R (R Z7342 u21 21) u85 85) u125 125),Z1978,Z1978⟩,(R (R Z3131 u57 57) u63 63),Z4147⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4547,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1313,Z6786,Z1313,Z1313⟩,⟨(R u48 Z2243 48),(R (R Z7572 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3489⟩,⟨⟨(R Z485 u2 2),Z4911,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u96 Z1547 96),(R Z7044 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2501 49),Z3710⟩,⟨⟨Z694,Z5211,Z694,Z694⟩,⟨(R u98 Z1856 98),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u119 Z2869 119),Z3982⟩,⟨⟨Z999,(R Z6182 u74 74),Z999,Z999⟩,⟨Z2030,Z7403,Z2030,Z2030⟩,Z3319,Z4234⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4319,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1121,Z1121⟩,⟨Z2079,(R Z7441 u89 89),Z2079,Z2079⟩,Z3373⟩,⟨⟨Z328,Z4674,Z328,Z328⟩,⟨Z1394,(R (R (R Z6828 u21 21) u85 85) u125 125),Z1394,Z1394⟩,⟨Z2292,(R (R Z7660 u21 21) u85 85),Z2292,Z2292⟩,Z3557⟩,⟨⟨(R Z564 u67 67),Z5063,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1633 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2678 u114 114) u115 115),Z3774⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z5303,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1894,(R (R Z7282 u74 74) u125 125),Z1894,Z1894⟩,Z2991,Z4051⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4390,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 Z1184 119),Z6606,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2136,(R (R Z7504 u21 21) u85 85),Z2136,Z2136⟩,Z3418⟩,⟨⟨Z372,Z4745,Z372,Z372⟩,⟨(R u96 Z1446 96),(R Z6901 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7698 u89 89),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3620⟩,⟨⟨(R Z617 u74 74),Z5103,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z7175 u74 74),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R Z2757 u50 50),Z3849⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5441,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1950 u34 34),(R (R Z7320 u21 21) u85 85),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u123 Z3081 123),Z4102⟩⟩,⟨⟨⟨Z262,Z4490,Z262,Z262⟩,⟨(R u96 Z1236 96),(R Z6758 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2214 u59 59),Z7539,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3452⟩,⟨⟨(R u65 Z447 65),Z4805,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125),(R (R Z6975 u21 21) u85 85),(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u48 Z2408 48),Z7782,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3672⟩,⟨⟨Z657,Z5157,Z657,Z657⟩,⟨Z1828,(R Z7206 u74 74),Z1828,Z1828⟩,(R u127 (R u119 Z2822 119) 127),Z3875⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5954,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z2001 u55 55),(R Z7350 u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3166,Z4162⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4573,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1324,Z6798,Z1324,Z1324⟩,⟨(R u48 Z2254 48),(R Z7581 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3496⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨(R u96 Z1557 96),Z7055,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2519 113),Z3724⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5230,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u98 Z1860 98),(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u123 (R u113 Z2921 113) 123),Z3990⟩,⟨⟨Z1015,(R (R Z6246 u21 21) u85 85),Z1015,Z1015⟩,⟨(R u48 Z2039 48),Z7408,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3323,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1022,(R (R Z6302 u21 21) u85 85),Z1022,Z1022⟩,⟨(R u48 Z2050 48),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3328⟩,⟨⟨Z309,Z4606,Z309,Z309⟩,⟨(R Z1355 u89 89),(R (R Z6806 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2266,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2266,Z2266⟩,Z3506⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4938,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2647,Z3759⟩,⟨⟨Z735,Z5260,Z735,Z735⟩,⟨Z1873,(R Z7257 u74 74),Z1873,Z1873⟩,Z2959,Z4009⟩⟩,⟨⟨⟨Z184,Z4334,Z184,Z184⟩,⟨Z1140,(R (R Z6465 u21 21) u85 85),Z1140,Z1140⟩,⟨(R (R Z2109 u9 9) u57 57),Z7463,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3385⟩,⟨⟨(R Z347 u67 67),Z4710,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z6850,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2310,(R (R Z7667 u21 21) u85 85),Z2310,Z2310⟩,Z3579⟩,⟨⟨Z579,Z5068,Z579,Z579⟩,⟨(R u96 Z1649 96),(R Z7121 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3823⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5418,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,Z7298,Z1906,Z1906⟩,(R u127 (R u123 Z3026 123) 127),Z4070⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4434,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z6732,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 Z2164 98),(R (R (R Z7511 u21 21) u85 85) u125 125),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3428⟩,⟨⟨Z379,Z4760,Z379,Z379⟩,⟨(R u96 Z1457 96),Z6923,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z7715 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3649⟩,⟨⟨Z626,Z5133,Z626,Z626⟩,⟨Z1770,(R Z7183 u74 74),Z1770,Z1770⟩,Z2774,Z3861⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5658,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u98 Z1957 98),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3104 u128 128),Z4115⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4526,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u123 Z2225 123),(R Z7551 u125 125),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3460⟩,⟨⟨Z475,Z4868,Z475,Z475⟩,⟨(R u32 Z1523 32),(R Z6985 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2462 48),Z3684⟩,⟨⟨Z669,Z5183,Z669,Z669⟩,⟨(R u98 Z1845 98),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u119 (R Z2836 u115 115) 119),Z3881⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6030,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z2010,Z7365,Z2010,Z2010⟩,(R (R Z3206 u125 125) u128 128),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z6378,Z1038,Z1038⟩,⟨(R u112 Z2065 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3339⟩,⟨⟨Z316,Z4630,Z316,Z316⟩,⟨(R Z1359 u74 74),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2275 112),(R (R (R (R Z7642 u21 21) u85 85) u89 89) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3533⟩,⟨⟨Z550,Z4996,Z550,Z550⟩,⟨(R u32 Z1578 32),(R Z7084 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2671,Z3763⟩,⟨⟨Z739,Z5265,Z739,Z739⟩,⟨Z1881,(R Z7262 u74 74),Z1881,Z1881⟩,(R (R Z2971 u50 50) u57 57),Z4026⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4353,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1145 u85 85),(R (R Z6474 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2116,(R Z7478 u125 125),Z2116,Z2116⟩,Z3395⟩,⟨⟨(R Z352 u67 67),Z4733,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z6860,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,(R (R Z7673 u21 21) u85 85),Z2314,Z2314⟩,Z3613⟩,⟨⟨Z590,Z5077,Z590,Z590⟩,⟨(R u96 Z1655 96),Z7137,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2737,Z3829⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5434,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1922 u97 97),Z7304,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 (R u123 Z3044 123) 127),Z4082⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4450,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z6741,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7516 u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3436⟩,⟨⟨Z389,Z4769,Z389,Z389⟩,⟨Z1476,(R (R Z6947 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u48 Z2362 48),(R (R Z7726 u89 89) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3656⟩,⟨⟨(R Z640 u9 9),Z5141,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R Z2781 u114 114),Z3866⟩,⟨⟨(R Z931 u114 114),Z5733,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u98 Z1969 98),(R (R Z7337 u21 21) u85 85),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R (R Z3126 u57 57) u63 63),Z4138⟩⟩,⟨⟨⟨Z288,Z4538,Z288,Z288⟩,⟨(R (R Z1280 u9 9) u57 57),Z6779,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u123 Z2235 123),(R (R Z7569 u21 21) u85 85),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3465⟩,⟨⟨(R Z482 u9 9),Z4906,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1534 32),(R Z7008 u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2485 112),Z3703⟩,⟨⟨Z677,Z5197,Z677,Z677⟩,⟨Z1850,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1850,Z1850⟩,(R Z2865 u55 55),Z3974⟩,⟨⟨Z992,Z6090,Z992,Z992⟩,⟨(R u119 Z2019 119),(R (R Z7399 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u48 (R u32 Z3283 32) 48),Z4210⟩⟩⟩,⟨⟨⟨⟨Z159,Z4306,Z159,Z159⟩,⟨Z1095,(R (R Z6403 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u112 Z2073 112),(R Z7435 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3355⟩,⟨⟨(R Z323 u3 3),Z4662,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1374,(R (R Z6823 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u112 Z2285 112),(R (R Z7655 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3542⟩,⟨⟨(R Z560 u67 67),Z5058,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1629 32),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2675 u114 114) u115 115),Z3769⟩,⟨⟨Z749,Z5280,Z749,Z749⟩,⟨Z1891,(R Z7272 u74 74),Z1891,Z1891⟩,Z2979,Z4041⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4370,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1173 u55 55),(R (R (R Z6491 u21 21) u85 85) u125 125),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2133 u97 97),Z7494,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3413⟩,⟨⟨Z359,Z4739,Z359,Z359⟩,⟨(R u96 Z1440 96),Z6887,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z7681 u21 21) u85 85) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3617⟩,⟨⟨(R Z613 u74 74),Z5094,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2750,Z3842⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5438,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1945 u34 34),Z7313,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R Z3077 u59 59),Z4094⟩⟩,⟨⟨⟨Z251,Z4470,Z251,Z251⟩,⟨(R u96 Z1229 96),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,Z7533,Z2204,Z2204⟩,Z3446⟩,⟨⟨Z404,Z4779,Z404,Z404⟩,⟨(R (R (R Z1513 u85 85) u89 89) u95 95),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R (R Z1513 u85 85) u89 89) u95 95),(R (R (R Z1513 u85 85) u89 89) u95 95)⟩,⟨(R u48 Z2403 48),Z7773,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3668⟩,⟨⟨Z647,Z5145,Z647,Z647⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7197 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2786 u114 114),Z3871⟩,⟨⟨Z936,Z5745,Z936,Z936⟩,⟨Z1990,(R Z7345 u89 89),Z1990,Z1990⟩,Z3158,Z4150⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4553,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1315,Z6787,Z1315,Z1315⟩,⟨(R u48 Z2247 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3491⟩,⟨⟨Z512,Z4912,Z512,Z512⟩,⟨(R u96 Z1548 96),(R Z7047 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3716⟩,⟨⟨Z695,Z5213,Z695,Z695⟩,⟨(R u98 Z1857 98),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u119 Z2870 119),Z3985⟩,⟨⟨Z1002,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1002,Z1002⟩,⟨(R u48 Z2032 48),Z7404,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3320,Z4235⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4326,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1133,(R (R Z6457 u21 21) u85 85),Z1133,Z1133⟩,⟨Z2083,Z7455,Z2083,Z2083⟩,Z3375⟩,⟨⟨Z334,Z4694,Z334,Z334⟩,⟨(R u123 Z1396 123),(R Z6833 u89 89),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2295,(R (R Z7661 u21 21) u85 85),Z2295,Z2295⟩,Z3559⟩,⟨⟨Z565,Z5064,Z565,Z565⟩,⟨(R u32 Z1636 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2681,Z3794⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z5304,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1896,(R Z7284 u74 74),Z1896,Z1896⟩,(R Z2993 u114 114),Z4054⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4402,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u119 Z1193 119),(R (R Z6719 u21 21) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2143,(R (R Z7505 u21 21) u85 85),Z2143,Z2143⟩,Z3420⟩,⟨⟨Z374,Z4751,Z374,Z374⟩,⟨(R u96 Z1450 96),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7699 u89 89),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3642⟩,⟨⟨Z618,Z5104,Z618,Z618⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R Z2759 u50 50),Z3854⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1951 98),Z7325,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u123 Z3082 123),Z4103⟩⟩,⟨⟨⟨Z263,Z4494,Z263,Z263⟩,⟨(R u96 Z1238 96),(R Z6761 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,Z7541,Z2217,Z2217⟩,Z3454⟩,⟨⟨(R u65 Z450 65),Z4807,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1519,(R (R Z6976 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u48 Z2410 48),(R Z7795 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3674⟩,⟨⟨Z665,Z5160,Z665,Z665⟩,⟨(R Z1840 u34 34),(R Z7208 u74 74),(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u119 Z2823 119),Z3876⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z5963 u74 74),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z2002 u55 55),(R (R Z7352 u89 89) u125 125),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3167,Z4166⟩⟩,⟨⟨⟨Z300,Z4574,Z300,Z300⟩,⟨Z1327,Z6799,Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R Z7582 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3498⟩,⟨⟨Z531,Z4921,Z531,Z531⟩,⟨(R u96 Z1558 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z3726⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5247,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1863,(R (R Z7239 u74 74) u89 89),Z1863,Z1863⟩,(R u113 Z2927 113),Z3994⟩,⟨⟨Z1016,Z6274,Z1016,Z1016⟩,⟨(R u48 Z2041 48),(R Z7410 u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3324,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4278,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1029,Z6314,Z1029,Z1029⟩,⟨(R u112 Z2058 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3333⟩,⟨⟨Z310,Z4613,Z310,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6807 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3515⟩,⟨⟨Z539,Z4953,Z539,Z539⟩,⟨(R u32 Z1574 32),Z7075,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2648,Z3760⟩,⟨⟨Z736,Z5262,Z736,Z736⟩,⟨Z1874,(R Z7258 u74 74),Z1874,Z1874⟩,Z2962,Z4010⟩⟩,⟨⟨⟨Z185,Z4338,Z185,Z185⟩,⟨(R Z1142 u85 85),(R (R Z6466 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2110,Z7468,Z2110,Z2110⟩,Z3392⟩,⟨⟨(R Z348 u67 67),Z4713,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z6853,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2311,(R (R Z7668 u21 21) u85 85),Z2311,Z2311⟩,Z3589⟩,⟨⟨Z580,Z5069,Z580,Z580⟩,⟨(R u96 Z1650 96),(R Z7122 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2713 113),Z3826⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5431,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1918 u97 97),Z7299,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 (R u123 Z3031 123) 127),Z4071⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4438,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z6735,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2165,(R Z7513 u89 89),Z2165,Z2165⟩,Z3430⟩,⟨⟨Z380,Z4762,Z380,Z380⟩,⟨(R u96 Z1458 96),Z6932,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R (R Z7717 u89 89) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3651⟩,⟨⟨Z628,Z5138,Z628,Z628⟩,⟨(R Z1787 u3 3),(R Z7185 u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2775,Z3862⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5712,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1960,(R (R Z7334 u21 21) u85 85),Z1960,Z1960⟩,Z3113,Z4122⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4530,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1255,Z6770,Z1255,Z1255⟩,⟨(R u123 Z2229 123),Z7558,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3462⟩,⟨⟨Z478,Z4870,Z478,Z478⟩,⟨(R u32 Z1531 32),Z7001,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2471 48),Z3697⟩,⟨⟨Z670,Z5184,Z670,Z670⟩,⟨(R u98 Z1846 98),(R Z7220 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2840,Z3915⟩,⟨⟨Z989,(R (R Z6053 u21 21) u85 85),Z989,Z989⟩,⟨(R u119 Z2013 119),Z7367,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R (R (R Z3207 u110 110) u125 125) u128 128),Z4198⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4294,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1039,Z6390,Z1039,Z1039⟩,⟨(R u112 Z2067 112),(R (R Z7429 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3351⟩,⟨⟨Z320,Z4642,Z320,Z320⟩,⟨Z1360,(R (R Z6820 u21 21) u85 85),Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3534⟩,⟨⟨Z554,Z5007,Z554,Z554⟩,⟨(R u32 Z1580 32),Z7089,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2672,Z3764⟩,⟨⟨Z740,Z5266,Z740,Z740⟩,⟨Z1885,(R (R Z7264 u74 74) u125 125),Z1885,Z1885⟩,Z2973,Z4030⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4354,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1146 u85 85),(R (R Z6481 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2128,(R (R Z7489 u21 21) u85 85),Z2128,Z2128⟩,Z3397⟩,⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R u32 Z1430 32),Z6863,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,(R (R Z7675 u21 21) u85 85),Z2315,Z2315⟩,Z3614⟩,⟨⟨Z591,Z5083,Z591,Z591⟩,⟨(R (R u96 (R Z1658 u95 95) 96) u128 128),(R Z7144 u125 125),(R (R u96 (R Z1658 u95 95) 96) u128 128),(R (R u96 (R Z1658 u95 95) 96) u128 128)⟩,Z2743,Z3830⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5435,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1923 u97 97),Z7307,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u123 (R Z3049 u115 115) 123),Z4087⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4454,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z6745,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z7517 u89 89),Z2189,Z2189⟩,Z3437⟩,⟨⟨Z400,Z4773,Z400,Z400⟩,⟨Z1482,Z6952,Z1482,Z1482⟩,⟨(R u48 Z2363 48),(R (R Z7731 u89 89) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3663⟩,⟨⟨(R Z641 u9 9),Z5142,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1796,(R (R Z7191 u74 74) u89 89),Z1796,Z1796⟩,(R Z2782 u114 114),Z3868⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5738,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1974 u110 110),(R (R Z7338 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3127 u57 57) u63 63),Z4142⟩⟩,⟨⟨⟨Z289,Z4542,Z289,Z289⟩,⟨Z1307,(R (R Z6781 u21 21) u85 85),Z1307,Z1307⟩,⟨(R Z2237 u111 111),(R (R Z7570 u21 21) u85 85),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3467⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4909,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),Z3704⟩,⟨⟨Z679,Z5203,Z679,Z679⟩,⟨Z1851,(R (R (R Z7229 u21 21) u74 74) u85 85),Z1851,Z1851⟩,Z2866,Z3975⟩,⟨⟨Z993,(R (R Z6121 u21 21) u85 85),Z993,Z993⟩,⟨(R u119 Z2022 119),(R Z7400 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u48 (R u32 Z3284 32) 48),Z4222⟩⟩⟩,⟨⟨⟨⟨Z160,Z4307,Z160,Z160⟩,⟨Z1114,Z6426,Z1114,Z1114⟩,⟨(R u112 Z2074 112),(R Z7437 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3357⟩,⟨⟨(R Z325 u3 3),Z4666,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R Z1383 u59 59),(R (R Z6824 u21 21) u85 85),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2286 112),(R (R Z7657 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3553⟩,⟨⟨(R Z562 u67 67),Z5059,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1631 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R Z2676 u114 114) u115 115),Z3771⟩,⟨⟨Z761,Z5287,Z761,Z761⟩,⟨Z1892,(R Z7275 u74 74),Z1892,Z1892⟩,Z2984,Z4043⟩⟩,⟨⟨⟨Z194,Z4374,Z194,Z194⟩,⟨Z1180,Z6569,Z1180,Z1180⟩,⟨(R Z2134 u97 97),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3415⟩,⟨⟨Z365,Z4742,Z365,Z365⟩,⟨(R u96 Z1444 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R (R Z7686 u21 21) u85 85) u125 125),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3618⟩,⟨⟨(R Z614 u74 74),Z5097,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u98 Z1749 98),(R Z7166 u125 125),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2754,Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5439,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1946 u34 34),Z7314,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3078,Z4095⟩⟩,⟨⟨⟨Z255,Z4474,Z255,Z255⟩,⟨(R u96 Z1232 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2210 u59 59),Z7534,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3447⟩,⟨⟨Z405,Z4800,Z405,Z405⟩,⟨(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125),(R (R Z6973 u21 21) u85 85),(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u48 Z2405 48),(R Z7775 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3670⟩,⟨⟨Z648,Z5146,Z648,Z648⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7199 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u127 (R u119 Z2815 119) 127),Z3872⟩,⟨⟨Z941,Z5879,Z941,Z941⟩,⟨Z1992,(R Z7346 u89 89),Z1992,Z1992⟩,Z3163,Z4154⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4557,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,(R (R Z6794 u21 21) u85 85),Z1316,Z1316⟩,⟨(R u48 Z2248 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3493⟩,⟨⟨Z518,Z4913,Z518,Z518⟩,⟨(R u96 Z1549 96),(R Z7050 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2515 113),Z3719⟩,⟨⟨Z697,Z5217,Z697,Z697⟩,⟨(R u98 Z1858 98),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u119 Z2872 119),Z3986⟩,⟨⟨Z1005,(R Z6198 u74 74),Z1005,Z1005⟩,⟨(R u48 Z2035 48),Z7405,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3321,Z4243⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4329,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1134,(R (R Z6458 u21 21) u85 85),Z1134,Z1134⟩,⟨Z2084,Z7456,Z2084,Z2084⟩,Z3380⟩,⟨⟨Z335,Z4698,Z335,Z335⟩,⟨(R u123 Z1406 123),(R Z6836 u89 89),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2304,(R (R Z7662 u21 21) u85 85),Z2304,Z2304⟩,Z3560⟩,⟨⟨Z567,Z5065,Z567,Z567⟩,⟨(R u32 Z1640 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u49 Z2686 49),Z3799⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z5305,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1897,(R (R Z7291 u74 74) u125 125),Z1897,Z1897⟩,(R Z2994 u114 114),Z4055⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4422,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1195 u85 85) u95 95),Z6725,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2146,(R (R Z7506 u21 21) u85 85),Z2146,Z2146⟩,Z3422⟩,⟨⟨Z375,Z4756,Z375,Z375⟩,⟨(R u96 Z1451 96),(R Z6908 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),(R Z7702 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3644⟩,⟨⟨Z620,Z5110,Z620,Z620⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7177 u74 74) u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z2768,Z3858⟩,⟨⟨Z883,Z5473,Z883,Z883⟩,⟨Z1953,Z7326,Z1953,Z1953⟩,(R u123 Z3086 123),Z4110⟩⟩,⟨⟨⟨Z267,Z4514,Z267,Z267⟩,⟨(R u96 Z1241 96),(R (R Z6763 u74 74) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u123 Z2218 123),Z7543,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3455⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4811,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1520 32),(R (R Z6977 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2456 48),(R Z7841 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3675⟩,⟨⟨Z666,Z5167,Z666,Z666⟩,⟨(R Z1842 u34 34),(R Z7210 u74 74),(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R u127 (R u119 Z2827 119) 127),Z3877⟩,⟨⟨Z967,(R (R Z5981 u21 21) u85 85),Z967,Z967⟩,⟨(R u119 Z2006 119),Z7362,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3182,Z4170⟩⟩,⟨⟨⟨Z303,Z4578,Z303,Z303⟩,⟨Z1348,Z6800,Z1348,Z1348⟩,⟨(R u48 Z2259 48),Z7600,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3500⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4926,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z7062,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2628,Z3733⟩,⟨⟨(R Z721 u110 110),Z5253,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1864,(R (R Z7242 u74 74) u89 89),Z1864,Z1864⟩,(R u123 (R u113 Z2933 113) 123),Z3998⟩,⟨⟨Z1017,Z6282,Z1017,Z1017⟩,⟨(R u48 Z2045 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3325,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4282,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,Z6350,Z1036,Z1036⟩,⟨(R u112 Z2061 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3335⟩,⟨⟨Z314,Z4614,Z314,Z314⟩,⟨(R (R Z1357 u74 74) u89 89),Z6810,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3528⟩,⟨⟨Z544,Z4957,Z544,Z544⟩,⟨(R u32 Z1575 32),Z7082,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2651 u50 50) u51 51),Z3761⟩,⟨⟨Z737,Z5263,Z737,Z737⟩,⟨Z1875,(R Z7259 u74 74),Z1875,Z1875⟩,Z2965,Z4014⟩⟩,⟨⟨⟨Z186,Z4346,Z186,Z186⟩,⟨(R Z1143 u85 85),(R (R Z6469 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2113,Z7471,Z2113,Z2113⟩,Z3393⟩,⟨⟨(R Z349 u67 67),Z4714,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),(R Z6855 u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,(R (R Z7670 u21 21) u85 85),Z2312,Z2312⟩,Z3594⟩,⟨⟨Z586,Z5070,Z586,Z586⟩,⟨(R u96 Z1652 96),(R Z7125 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3827⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5432,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1919 u97 97),Z7300,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 (R u123 Z3032 123) 127),Z4074⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2170 98),(R Z7514 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3433⟩,⟨⟨Z383,Z4763,Z383,Z383⟩,⟨Z1466,(R (R Z6934 u21 21) u85 85),Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R Z7722 u89 89) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3653⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7187 u74 74) u125 125),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2776,Z3863⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5720,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1962 98),(R (R Z7335 u21 21) u85 85),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3115,Z4123⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4534,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R (R Z1278 u9 9) u57 57),Z6773,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2230,(R Z7560 u125 125),Z2230,Z2230⟩,Z3463⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4904,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z7004,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2481 112),Z3699⟩,⟨⟨Z671,Z5185,Z671,Z671⟩,⟨(R u98 Z1847 98),(R Z7221 u74 74),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2861 u55 55),Z3967⟩,⟨⟨Z990,(R (R Z6054 u21 21) u85 85),Z990,Z990⟩,⟨(R u119 Z2015 119),(R Z7369 u125 125),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R (R (R Z3208 u110 110) u125 125) u128 128),Z4202⟩⟩⟩,⟨⟨⟨⟨Z141,Z4298,Z141,Z141⟩,⟨Z1040,(R (R Z6401 u21 21) u85 85),Z1040,Z1040⟩,⟨(R u112 Z2070 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3352⟩,⟨⟨(R Z321 u3 3),Z4643,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1362,(R (R Z6821 u21 21) u85 85),Z1362,Z1362⟩,⟨(R u112 Z2280 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3536⟩,⟨⟨Z557,Z5023,Z557,Z557⟩,⟨(R u32 Z1627 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2673,Z3765⟩,⟨⟨Z747,Z5272,Z747,Z747⟩,⟨Z1886,(R Z7267 u74 74),Z1886,Z1886⟩,Z2975,Z4033⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4361,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1148,(R (R (R Z6489 u21 21) u85 85) u125 125),Z1148,Z1148⟩,⟨(R Z2130 u97 97),(R Z7490 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3399⟩,⟨⟨Z354,Z4735,Z354,Z354⟩,⟨(R u32 Z1431 32),Z6869,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2317,(R (R (R Z7677 u21 21) u85 85) u125 125),Z2317,Z2317⟩,Z3615⟩,⟨⟨Z600,Z5089,Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2748,Z3831⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5436,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R (R Z7308 u21 21) u85 85),Z1924,Z1924⟩,Z3052,Z4090⟩⟩,⟨⟨⟨Z247,Z4458,Z247,Z247⟩,⟨(R u32 Z1219 32),(R Z6750 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2193,(R (R Z7521 u89 89) u125 125),Z2193,Z2193⟩,Z3439⟩,⟨⟨Z401,Z4775,Z401,Z401⟩,⟨Z1485,(R Z6958 u125 125),Z1485,Z1485⟩,⟨(R u48 Z2364 48),Z7769,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3665⟩,⟨⟨(R Z643 u9 9),Z5143,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7193 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2783 u114 114),Z3869⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5743,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1977,(R (R Z7340 u21 21) u85 85),Z1977,Z1977⟩,(R Z3130 u57 57),Z4146⟩⟩,⟨⟨⟨Z293,Z4546,Z293,Z293⟩,⟨Z1312,Z6784,Z1312,Z1312⟩,⟨Z2242,(R (R Z7571 u21 21) u85 85),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4910,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2500 49),Z3706⟩,⟨⟨Z692,Z5209,Z692,Z692⟩,⟨Z1853,(R (R (R Z7230 u21 21) u74 74) u85 85),Z1853,Z1853⟩,(R u119 Z2867 119),Z3978⟩,⟨⟨Z995,(R (R Z6122 u21 21) u85 85),Z995,Z995⟩,⟨(R Z2025 u111 111),Z7402,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3317,Z4230⟩⟩⟩,⟨⟨⟨⟨Z161,Z4318,Z161,Z161⟩,⟨(R Z1119 u21 21),(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2076 112),(R Z7438 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3359⟩,⟨⟨(R Z326 u3 3),Z4667,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1385 u59 59),(R (R Z6826 u21 21) u85 85),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2287 112),(R (R (R Z7659 u21 21) u85 85) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3555⟩,⟨⟨(R Z563 u67 67),Z5062,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1632 32),(R (R Z7110 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2677 u114 114) u115 115),Z3773⟩,⟨⟨(R Z771 u95 95),Z5298,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1893,(R (R Z7277 u74 74) u125 125),Z1893,Z1893⟩,Z2988,Z4050⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1181 119),Z6571,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2135 u97 97),(R (R Z7503 u21 21) u85 85),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3417⟩,⟨⟨Z366,Z4743,Z366,Z366⟩,⟨(R u96 Z1445 96),(R Z6890 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7697 u89 89),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3619⟩,⟨⟨Z616,Z5100,Z616,Z616⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7173 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R Z2755 u50 50),Z3848⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5440,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1948,(R Z7319 u125 125),Z1948,Z1948⟩,(R u123 Z3080 123),Z4098⟩⟩,⟨⟨⟨Z261,Z4482,Z261,Z261⟩,⟨(R u96 Z1235 96),(R Z6755 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2212 u59 59),Z7536,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3451⟩,⟨⟨(R u65 Z443 65),Z4801,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1515 u89 89) u95 95) u125 125),(R (R Z6974 u21 21) u85 85),(R (R (R Z1515 u89 89) u95 95) u125 125),(R (R (R Z1515 u89 89) u95 95) u125 125)⟩,⟨(R u48 Z2406 48),Z7779,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3671⟩,⟨⟨Z651,Z5152,Z651,Z651⟩,⟨Z1818,(R (R (R Z7203 u21 21) u74 74) u85 85),Z1818,Z1818⟩,(R u127 (R u119 Z2821 119) 127),Z3874⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5943,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1999,(R Z7348 u89 89),Z1999,Z1999⟩,Z3165,Z4158⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4570,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1317,(R Z6795 u89 89),Z1317,Z1317⟩,⟨(R u48 Z2249 48),(R (R (R Z7577 u21 21) u85 85) u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3495⟩,⟨⟨Z519,Z4915,Z519,Z519⟩,⟨(R u96 Z1556 96),Z7053,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2517 113),Z3721⟩,⟨⟨Z705,Z5224,Z705,Z705⟩,⟨(R u98 Z1859 98),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2892 u128 128),Z3989⟩,⟨⟨Z1014,(R (R Z6245 u21 21) u85 85),Z1014,Z1014⟩,⟨(R u48 Z2038 48),Z7406,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3322,Z4247⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4330,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,(R (R Z6461 u21 21) u85 85),Z1138,Z1138⟩,⟨(R (R Z2107 u9 9) u57 57),Z7458,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3382⟩,⟨⟨Z336,Z4702,Z336,Z336⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z6838 u89 89) u125 125),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨Z2305,(R (R Z7664 u21 21) u85 85),Z2305,Z2305⟩,Z3561⟩,⟨⟨Z568,Z5066,Z568,Z568⟩,⟨(R u32 Z1642 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2687 49),Z3800⟩,⟨⟨Z777,Z5314,Z777,Z777⟩,⟨Z1899,Z7293,Z1899,Z1899⟩,(R Z2996 u114 114),Z4058⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4426,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1201,Z6726,Z1201,Z1201⟩,⟨(R Z2158 u34 34),(R (R Z7507 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3424⟩,⟨⟨Z377,Z4757,Z377,Z377⟩,⟨(R u96 Z1452 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),(R Z7709 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3645⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7179 u74 74),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z2769,Z3859⟩,⟨⟨Z894,Z5537,Z894,Z894⟩,⟨Z1954,Z7329,Z1954,Z1954⟩,(R u123 Z3087 123),Z4111⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4518,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1244 96),Z6765,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2219,(R Z7545 u125 125),Z2219,Z2219⟩,Z3456⟩,⟨⟨Z471,Z4840,Z471,Z471⟩,⟨(R u32 Z1521 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2458 48),Z3677⟩,⟨⟨Z667,Z5173,Z667,Z667⟩,⟨Z1843,(R Z7212 u74 74),Z1843,Z1843⟩,(R u127 (R u119 Z2828 119) 127),Z3878⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z5982 u21 21) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z2007,Z7363,Z2007,Z2007⟩,Z3184,Z4181⟩⟩,⟨⟨⟨Z304,Z4583,Z304,Z304⟩,⟨Z1351,Z6803,Z1351,Z1351⟩,⟨(R u48 Z2260 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3503⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4932,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z7067 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2645,Z3756⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5258,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1869,(R (R Z7243 u74 74) u89 89),Z1869,Z1869⟩,Z2946,Z4002⟩,⟨⟨Z1018,Z6298,Z1018,Z1018⟩,⟨(R u48 Z2047 48),(R Z7412 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3326,Z4266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26617 ok26617)
