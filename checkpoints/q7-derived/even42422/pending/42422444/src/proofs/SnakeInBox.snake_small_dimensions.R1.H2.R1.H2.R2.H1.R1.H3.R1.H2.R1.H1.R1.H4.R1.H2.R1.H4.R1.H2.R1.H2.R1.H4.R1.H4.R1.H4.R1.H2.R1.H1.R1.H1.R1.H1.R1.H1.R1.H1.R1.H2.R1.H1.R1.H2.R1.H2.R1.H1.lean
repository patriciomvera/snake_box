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
private def s42006 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408159) (lf 1125984577425457172) (lf 286731)) (node (lf 417827) (lf 981877088682983464) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 8855274910680699322396) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 141300532297748) (lf 1056857) (lf 1056857))) (node (node (lf 918828892453707914) (lf 3375437) (lf 137449020801046) (lf 918828892453707914)) (node (lf 130304007577765) (lf 981886979388497978) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9297996775047603634216) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 15570108449) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1243039680132481045) (lf 3506553) (lf 108862657576996) (lf 1243039680132481045)) (node (lf 134152768102564) (lf 684626316653428752) (lf 134152768102564) (lf 134152768102564)) (node (lf 133605361361107) (lf 1080963974583681078) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355683942582) (lf 82472499068936) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 120407194820747) (lf 837753098071392280) (lf 137454792163436) (lf 120407194820747)) (node (lf 12685107373) (lf 8043492068447412797464) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 10805641224) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 127552744914956) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152083657228297) (lf 3424553) (lf 16375513108) (lf 9740205152083657228297)) (node (lf 10846928735012546469922) (lf 927836092177694764) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027399367) (lf 1116978477951549468) (lf 14027399367) (lf 14027399367)) (node (lf 194620672196642) (lf 1157540563022135318) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 9961593105864873607183) (lf 3539285) (lf 90170288537626) (lf 9961593105864873607183)) (node (lf 11879702695) (lf 1135017065582231619) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 7527082324569524437036) (lf 114912858300615) (lf 114912858300615)) (node (lf 15705161902) (lf 141303082745906) (lf 15705161902) (lf 15705161902))) (node (node (lf 118208171548823) (lf 3408255) (lf 8707773020082839044132) (lf 118208171548823)) (node (lf 1515577) (lf 6346391609265000529936) (lf 1515577) (lf 1515577)) (node (lf 134704738771155) (lf 981886981804605498) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 9224110701968642834440) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 734173611149213724) (lf 8707773038774536716358) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 837753102030815256) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 88520081440780) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 6124994650483552600078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3391797) (lf 1098993765584617492) (lf 5033385995)) (node (lf 57728185999397) (lf 981880387217866798) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829174317131) (lf 8043591150937750011934) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835670185) (lf 747687700647411745) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3514795) (lf 108861986488346) (lf 1187857)) (node (lf 7583703081) (lf 981901277938794580) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 7600977387255553949740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056435) (lf 1157562557281550418) (lf 2056435) (lf 2056435))) (node (node (lf 84628054144109948558278664) (lf 774708755769425936) (lf 137450094542886) (lf 84628054144109948558278664)) (node (lf 12416622745) (lf 774698309201002512) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 9298239989218691383372) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135045111048782010) (lf 1098953083654127624) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696838159) (lf 1134992876326117404) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 7895918118056491204636) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 1157554856002420748) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 111060204470286) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9887652997286160605194) (lf 3211591) (lf 7453223278585886048278) (lf 9887652997286160605194)) (node (lf 128104447385737) (lf 837769597188259894) (lf 128104447385737) (lf 128104447385737)) (node (lf 129207314784459) (lf 7896125284738862252062) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 945847192018108454) (lf 16846250187) (lf 16846250187))) (node (node (lf 114910844559503) (lf 3408241) (lf 8707755000186771390490) (lf 114910844559503)) (node (lf 1378133375436873762) (lf 1135039058432458864) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432137) (lf 8043618184630142189620) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 5534662808028219293704) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50029859659787) (lf 1134996725959720976) (lf 129755660517446) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 6346382606463792283672) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 1135026961321525338) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975724) (lf 9395404812) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191075032088930599054) (lf 981871586225709086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 7527055294175667142684) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1157554856136638478) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 693636807732150292) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1098968476816801812) (lf 1335435)) (node (lf 29140078370853) (lf 1134999473396146216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849154) (lf 8043681221830785957916) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827033) (lf 141301337702420) (lf 1827033) (lf 1827033))) (node (node (lf 25839664226315) (lf 3490125) (lf 1098960780235522070) (lf 25839664226315)) (node (lf 130303739076749) (lf 1135009369000796218) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 918826691416653864) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 17248911468) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 30238650343447) (lf 3244411) (lf 129753378816036) (lf 30238650343447)) (node (lf 31339772796967) (lf 6420169578360718196752) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361344659) (lf 8043699252721969889338) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125199448) (lf 6051225685288554807304) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 8043492070650799079562) (lf 927825091357073432) (lf 1098987168514752562) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 7822176175558769311768) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 909815644542287880) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 945832893065084940) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3375405) (lf 129749620244500) (lf 110512261243017)) (node (lf 100617059377319) (lf 1080958476085461027) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 6862945487022662680606) (lf 128107132035271) (lf 128107132035271)) (node (lf 16242262178) (lf 1125988427595989014) (lf 16242262178) (lf 16242262178))) (node (node (lf 96217938927759) (lf 3490135) (lf 8560027925209495666714) (lf 96217938927759)) (node (lf 11745419407) (lf 1080976071694614604) (lf 11745419407) (lf 11745419407)) (node (lf 114912858267791) (lf 8043591158634331406380) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 909835985037639750) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118209782145171) (lf 3539327) (lf 8707809048879858073636) (lf 118209782145171)) (node (lf 8120639543) (lf 7895918111459421437968) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1116994970625966138) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 7453232278088559411208) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103914386186381) (lf 810737553593761820) (lf 9224317901636362715206) (lf 103914386186381)) (node (lf 8523341855) (lf 1080947481909264408) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 725164211797442572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 6051225688587089690638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403045515) (lf 3391803) (lf 1126034055449444372) (lf 10403045515)) (node (lf 89464347826477860678582280) (lf 819754099167117364) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979639883) (lf 7379535385880762466334) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355079848104) (lf 17248321572) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 26939175837705) (lf 3228003) (lf 129752707727386) (lf 26939175837705)) (node (lf 11879702673) (lf 116559172321364) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9298140892434703007788) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 1157562558757945448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119307280507017) (lf 837759150552727568) (lf 9224281855247157641254) (lf 119307280507017)) (node (lf 16711622809) (lf 8043618164838932889616) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 1135019264740130892) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 9224263824355973709832) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 774708756708950046) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1056817) (lf 9297870667660967264284) (lf 1056817) (lf 1056817)) (node (lf 8389369941) (lf 88520215658510) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 134149948997646) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95117487743115) (lf 3342663) (lf 91269531746326) (lf 95117487743115)) (node (lf 8560118009301034123428) (lf 981884785264377910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416439435) (lf 8043735266125826129950) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 409633) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 3506545) (lf 8560235090792355086362) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 1135043456478969976) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 9298140896832749518900) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 7748272096877392019464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426501156891) (lf 702645109250031640) (lf 127556905664586) (lf 10404369013426501156891)) (node (lf 1548349) (lf 7526974227183351070744) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 88520082333708) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204256956) (lf 7305586270103599759372) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1318945) (lf 1134993975838007326) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 6862999529118679597084) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 141297310679060) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 891795194289242132) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 22541666230281) (lf 3260709) (lf 1044926379994693652) (lf 22541666230281)) (node (lf 1315079681447600162) (lf 810742495423397932) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14362935495) (lf 918820094346887196) (lf 14362935495) (lf 14362935495)) (node (lf 1777873) (lf 134151224066068) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3162451) (lf 8560181045397803286550) (lf 43433863553039)) (node (lf 1062946280693858444) (lf 927851479636181027) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 1080956278002286632) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399170220) (lf 16778215457) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1252030385236410391) (lf 3391869) (lf 909817289648783396) (lf 1252030385236410391)) (node (lf 11437260579666835849238) (lf 7379400270195359711248) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1089990970819895442) (lf 8043708259921224646714) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 113643749955257345633878072) (lf 8559982879317617229832) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618172539877081226) (lf 981874339165716504) (lf 1062964968028782642) (lf 8043618172539877081226)) (node (lf 16980091037) (lf 7527046284777389129752) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 1044909887320236040) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260675) (lf 9224263826554996965388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 109962438312073) (lf 3359023) (lf 1044943972181000212) (lf 109962438312073)) (node (lf 1384489) (lf 1135001675037114412) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 6862963501421172195358) (lf 15638143177) (lf 15638143177)) (node (lf 62129453998121) (lf 17248239642) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3440987) (lf 91269800181786) (lf 113810124955787)) (node (lf 3288719405) (lf 1135019264605519939) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 810742499382820908) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 1098987171535028294) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386017198226) (lf 684626310546522128) (lf 9224434976534976888868) (lf 963870386017198226)) (node (lf 3825541145) (lf 6420241635954756255760) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 9298077857433082495048) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306041455445884986) (lf 108860778528776) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 103364831715468) (lf 900809546141335580) (lf 9224471042715391262824) (lf 103364831715468)) (node (lf 12819292335) (lf 6346391615862070296604) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 9395511308) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 6125057700878335901710) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155085) (lf 3375425) (lf 7453178242589612261398) (lf 1155085)) (node (lf 92919941079177) (lf 927840490224205876) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855918146) (lf 7896044219945569435678) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 1157552658589745188) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 945840589646479386) (lf 82209907429036952849072140)) (node (lf 16174686381) (lf 1080983764853276707) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 1135001672554086444) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 630578715964833800) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7969822190145161576584) (lf 927831143100301328) (lf 14093533234) (lf 7969822190145161576584)) (node (lf 67624193450035) (lf 7896125277042280857616) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967038151) (lf 1117009264277127252) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672658419772) (lf 8707908112678497615880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421577519247) (lf 837759151492251678) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564849) (lf 756690507761254428) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 738668412871671822) (lf 8389369885) (lf 8389369885)) (node (lf 3227925) (lf 1098956382189010958) (lf 3227925) (lf 3227925)))) (node (node (node (lf 112711552835723) (lf 3490121) (lf 9224119716864478986262) (lf 112711552835723)) (node (lf 8560118009301034107016) (lf 900822184887869498) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1053962173263995018) (lf 9298140884738121613342) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13429788193594314408012) (lf 13288874054) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 115459056910483) (lf 3309941) (lf 9003074042152501477402) (lf 115459056910483)) (node (lf 64324987297813) (lf 5829855753602429288464) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 9126969352) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102815008792731) (lf 756694357796782104) (lf 127557442535506) (lf 102815008792731)) (node (lf 8389107771) (lf 8855139800492854706200) (lf 8389107771) (lf 8389107771)) (node (lf 103972048106303450790821912) (lf 630578723279699976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093889002893577273406) (lf 90169349013516) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270353) (lf 810740302842593320) (lf 270353) (lf 270353)) (node (lf 680003) (lf 6863008536317934354460) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 91270269943828) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 1125982378402168852) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1188972293469110281) (lf 3211559) (lf 13556596756) (lf 1188972293469110281)) (node (lf 98967322140834) (lf 900814488306286627) (lf 98967322140834) (lf 98967322140834)) (node (lf 12101460473106039095304) (lf 9150566931048665137180) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1712289) (lf 10066599958) (lf 1712289) (lf 1712289))) (node (node (lf 43433863667727) (lf 3293523) (lf 9002920917566147346454) (lf 43433863667727)) (node (lf 1433647) (lf 1080973869248479267) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 7527055302971760164908) (lf 43435743043599) (lf 43435743043599)) (node (lf 16108044494) (lf 108862456250418) (lf 16108044494) (lf 16108044494))) (node (node (lf 87421443301523) (lf 3506557) (lf 7453376408669798318116) (lf 87421443301523)) (node (lf 12819292327) (lf 8043483056850111528976) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 963872583295090746) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712016089) (lf 7453223270889304653832) (lf 16712016089) (lf 16712016089))) (node (node (lf 51129237069845) (lf 1116976278525206552) (lf 1099008059235991602) (lf 51129237069845)) (node (lf 4228341807) (lf 7896026202248525037592) (lf 4228341807) (lf 4228341807)) (node (lf 104575551798932480008470554) (lf 1157559253780561928) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326211) (lf 891790796242714638) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812045835) (lf 3195187) (lf 1062960569982205972) (lf 1812045835)) (node (lf 57727112241189) (lf 900815593925050414) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 6862972508620426952734) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361843598065704) (lf 1157552657918656538) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927828394321764490) (lf 3408225) (lf 7748380193164053757978) (lf 927828394321764490)) (node (lf 3288703017) (lf 1135020364117164067) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 8855274919476792344620) (lf 14966972615) (lf 14966972615)) (node (lf 9445818463007429755056) (lf 1157559258209747018) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13745439023113) (lf 734173610343907344) (lf 115459861659686) (lf 13745439023113)) (node (lf 12416639145) (lf 7600833256674315042832) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 1080973870188331080) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 129751499767816) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915351) (lf 963859940924637212) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 7379409283991684235292) (lf 516145) (lf 516145)) (node (lf 1126021967331868826) (lf 909815644810723340) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 91268994875406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 9002704744784033169430) (lf 24740957921293)) (node (lf 97318121808009) (lf 1080962877555081268) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 9297996769550045495326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 11140382753) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 3178861) (lf 1125984577425653786) (lf 97316511015053)) (node (lf 32439284441139) (lf 1135026961187029059) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 981880384734838830) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 630578717978099720) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 32437673631771) (lf 1080953530431176720) (lf 16778215474) (lf 32437673631771)) (node (lf 138001394393243) (lf 1116971880881782800) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245805) (lf 78074720927756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122606218076303) (lf 927831144039825438) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 8043555121041219354652) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 17248141326) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 8707773007988211138574) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112711552966797) (lf 3244363) (lf 115458787917846) (lf 112711552966797)) (node (lf 11068532865974057410596) (lf 954865386523361338) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12249124504285802504266) (lf 6641602578033813061672) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 17248632906) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 3408249) (lf 747687701452734500) (lf 46732801187861)) (node (lf 134702859460773) (lf 7526956208386795044880) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157846519874) (lf 927841587252805686) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16711868599) (lf 1098953083653881864) (lf 16711868599) (lf 16711868599))) (node (node (lf 102814874558603) (lf 810737553325326360) (lf 129757942218856) (lf 102814874558603)) (node (lf 4094009373) (lf 6346391613663047041048) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1157509775756574728) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 9395650572) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 918826693899681832) (lf 1319057) (lf 1319057)) (node (lf 1671368) (lf 7527109337371195686940) (lf 1671368) (lf 1671368)) (node (lf 778321) (lf 2105364) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 891797393312530452) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548875) (lf 3440927) (lf 11006148628) (lf 548875)) (node (lf 1351843) (lf 1080956280485314600) (lf 1351843) (lf 1351843)) (node (lf 12027664488512367419458) (lf 9150422815860589019164) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056849) (lf 111061479538708) (lf 1056849) (lf 1056849))) (node (node (lf 918828892453732493) (lf 3391821) (lf 909809593067388950) (lf 918828892453732493)) (node (lf 130304007577741) (lf 1080966176089964602) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 837761898123837480) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 17248878696) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243039680132513813) (lf 3539321) (lf 111061680865316) (lf 1243039680132513813)) (node (lf 134153036538020) (lf 5829873768000938803216) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410819158163) (lf 1116992771602710582) (lf 120410819158163) (lf 120410819158163)) (node (lf 16644751542) (lf 7305586267904576503816) (lf 16644751542) (lf 16644751542))) (node (node (lf 120409073901723) (lf 900809545872900120) (lf 137455329034356) (lf 120409073901723)) (node (lf 12685107357) (lf 6346436649659320827928) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 17248092168) (lf 14564270233) (lf 14564270233)) (node (lf 2105585) (lf 129751768203276) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92919001391241) (lf 3457321) (lf 16778215444) (lf 92919001391241)) (node (lf 1324083581899038754) (lf 954857689941966892) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14564270279) (lf 1134992876461064220) (lf 14564270279) (lf 14564270279)) (node (lf 1990891) (lf 1157552657650221078) (lf 1990891) (lf 1990891))) (node (node (lf 9961593105864873598986) (lf 3359063) (lf 738675004639838234) (lf 9961593105864873598986)) (node (lf 11879702671) (lf 109962102554696) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 7600869300864496861228) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 141303619682354) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 3441023) (lf 9002920925262728740900) (lf 118209782161559)) (node (lf 3825655861) (lf 6715326490739862650896) (lf 3825655861) (lf 3825655861)) (node (lf 16443416787) (lf 9298239979323086733370) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 91268592222216) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280084) (lf 756694358065217564) (lf 9002920943954426413126) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 7896125281440327368728) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 76974471151628) (lf 138003676356819) (lf 138003676356819)) (node (lf 3514795) (lf 82472901722126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3424565) (lf 1126015363751493652) (lf 9597722763)) (node (lf 57727112224777) (lf 1080959579020197934) (lf 57727112224777) (lf 57727112224777)) (node (lf 43435877294091) (lf 6863008537417445982238) (lf 43435877294091) (lf 43435877294091)) (node (lf 136355549880520) (lf 747687708901818404) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 9346855575561) (lf 3539297) (lf 111061009776666) (lf 9346855575561)) (node (lf 7583703057) (lf 1117009266760155220) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 8043699245025388494892) (lf 1712209) (lf 1712209)) (node (lf 1990867) (lf 1157554862176436328) (lf 1990867) (lf 1990867))) (node (node (lf 84628054252200188107210772) (lf 783715955024183312) (lf 945847186716246054) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 7527055287578597376016) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 1080976069211586636) (lf 14564384919) (lf 14564384919)) (node (lf 1135045110511911098) (lf 1125974681821003784) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 52228882882575) (lf 1134996726765027356) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 8043492070646436053020) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 1098966829160628236) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 115458251046926) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9887797112474236461066) (lf 3227975) (lf 7748371183765775745046) (lf 9887797112474236461066)) (node (lf 128104984289417) (lf 900819991971561526) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410282221707) (lf 8043699237328807100446) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 1044926379994693665) (lf 1941613) (lf 1941613))) (node (node (lf 6493974569610265067656) (lf 3441009) (lf 9002902905366661087258) (lf 6493974569610265067656)) (node (lf 1482805) (lf 1135039055815114819) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 7527172400960118521908) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 6124958618387998687240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 1134986279256612880) (lf 134153707094086) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 6715317487938654404632) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 1117024657439916144) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 891789696731086860) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104918) (lf 1080953531370700830) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 7600842270470639566876) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 1098966829294845966) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 747680004065902612) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1125990074983677972) (lf 1335443)) (node (lf 10773132750418941878306) (lf 92369916510248) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 900805695837372444) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 141302814277652) (lf 1827025) (lf 1827025))) (node (node (lf 43431850270731) (lf 3359055) (lf 1125982378402398230) (lf 43431850270731)) (node (lf 130304812884109) (lf 102265521160250) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 954855488435683368) (lf 15906513101) (lf 15906513101)) (node (lf 1135039063399415980) (lf 16375513121) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 47830836387863) (lf 3277179) (lf 134151425392676) (lf 47830836387863)) (node (lf 34638307680295) (lf 6641530507245635469328) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970954121427) (lf 8855355991966666555450) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710125199416) (lf 84671522357256) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8043618172539944263826) (lf 954852741401444376) (lf 945866977925742642) (lf 8043618172539944263826)) (node (lf 16980091061) (lf 7895963151853741735960) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 1157536164036034568) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92369178460297) (lf 3391789) (lf 137447141163028) (lf 92369178460297)) (node (lf 95668787273890) (lf 1080958479508570156) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455614601) (lf 7895963155152276619294) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 747686059164614682) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3211609) (lf 8707601877799440515098) (lf 113810124972175)) (node (lf 12819226767) (lf 1117004868713644108) (lf 12819226767) (lf 12819226767)) (node (lf 14027448463) (lf 8855247897879028072492) (lf 14027448463) (lf 14027448463)) (node (lf 111225898279994892218925104) (lf 1157536168196784198) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 94568939282476) (lf 9002956954059747770404) (lf 118209782210711)) (node (lf 3825639465) (lf 8043492064049366286352) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 1135009369135480890) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243630651) (lf 8560036922513145774088) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 87971467575436) (lf 819744752848519196) (lf 9224471024023693590598) (lf 87971467575436)) (node (lf 12819325111) (lf 1116976278928293912) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 1157509776025010188) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3473723) (lf 6051225692985136201750) (lf 13624270987)) (node (lf 89464347826477860678565896) (lf 837768497676632116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081278475) (lf 7527109338470707314718) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621220008) (lf 141298250432548) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 44531361882121) (lf 3260771) (lf 134150754304026) (lf 44531361882121)) (node (lf 16174686383) (lf 981902377450422358) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 981879285223211052) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 1157559260491448428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 828750302635278472) (lf 900799095143424016) (lf 9224317884044176670758) (lf 828750302635278472)) (node (lf 9150418326558640242840) (lf 837748703984304144) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14430134471) (lf 1080977168723214414) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 8560199052099731406856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798358) (lf 783715955963707422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 711654511487467548) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 141296773791758) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 137448483930126) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112709673787531) (lf 3408201) (lf 7748380190965030502422) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 1116992774085738550) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1053962173398221003) (lf 8043744273325080887326) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930605) (lf 1318962) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 3539313) (lf 9002956948562189631514) (lf 10403111059)) (node (lf 64324987412517) (lf 136350381621368) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 981883683269722164) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 9002650693891923230728) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10404369013426366930954) (lf 711652306357305368) (lf 129755928952906) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 7600761203478323494936) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 141303082745889) (lf 8120901705) (lf 8120901705)) (node (lf 1720445434923532382) (lf 6051225687487578062860) (lf 1720445434923532382) (lf 1720445434923532382))) (node (node (lf 270367) (lf 89620801896478) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 7822230220953321111580) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 88521021014036) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 909809593067159572) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 40133852274697) (lf 3309861) (lf 1098969576328445972) (lf 40133852274697)) (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 14362984647) (lf 8043708243428550230044) (lf 14362984647) (lf 14362984647)) (node (lf 2105561) (lf 141303619682324) (lf 2105561) (lf 2105561))) (node (node (lf 25840603750411) (lf 3195219) (lf 8707754997987748134934) (lf 25840603750411)) (node (lf 1062952877965025420) (lf 927851485340483656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027697804) (lf 1116985075021316136) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175161519) (lf 16778535034) (lf 16175161519) (lf 16175161519))) (node (node (lf 1252047977422454807) (lf 3416479) (lf 945846087204618276) (lf 1252047977422454807)) (node (lf 101717107859607) (lf 7526974222785304559632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970954113170) (lf 927843786276061242) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712114409) (lf 6125057697579801018376) (lf 16712114409) (lf 16712114409))) (node (node (lf 1286173) (lf 981868287690825752) (lf 1098993765584617522) (lf 1286173)) (node (lf 9298010295745849426076) (lf 7822194189957278826520) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 50033349713947) (lf 1157552656710696968) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 9224416948942327840780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294652559497) (lf 3457327) (lf 1062958370958917652) (lf 900812294652559497)) (node (lf 26940786663461) (lf 94568939765804) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 7527046288075924013086) (lf 14564270217) (lf 14564270217)) (node (lf 66527500509225) (lf 891801247240732698) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697611) (lf 3490139) (lf 747682203894595610) (lf 113811198697611)) (node (lf 3288719401) (lf 112161125810252) (lf 3288719401) (lf 3288719401)) (node (lf 14966972619) (lf 819749698637578284) (lf 14966972619) (lf 14966972619)) (node (lf 16175145169) (lf 945866983227408458) (lf 16175145169) (lf 16175145169))) (node (node (lf 963870386419859607) (lf 734170311808974864) (lf 11140481062) (lf 963870386419859607)) (node (lf 8120639529) (lf 6641602564839673528336) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897094) (lf 918844283602698312) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13946297033705294348346) (lf 111059801817096) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1302559) (lf 918823944650850332) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 6420178592157042720796) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 10805673996) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326217) (lf 90169483231246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 7748326147769501958166) (lf 15944059559947)) (node (lf 128104447402149) (lf 954862087988478004) (lf 128104447402149) (lf 128104447402149)) (node (lf 99739700883462732043010058) (lf 8043618172535514284062) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 1157554857613033508) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 1044919782925025306) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 1080983768276009050) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 8043618181331607306286) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 6051162634893771505672) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 972878685320454280) (lf 954852740864573456) (lf 15570108466) (lf 972878685320454280)) (node (lf 67623924949019) (lf 9150503874056812068880) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976533143) (lf 1135023662786642004) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658288700) (lf 9003056017858387312648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031895) (lf 837756396606275614) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564833) (lf 6641602571436743295004) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1157516373229092878) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1125977980355887118) (lf 3277077) (lf 3277077)))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 10066739222) (lf 95118293082253)) (node (lf 1417261) (lf 918836589504331834) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 981871588641816606) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429734148749316948012) (lf 17248600134) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 29139004497941) (lf 3342709) (lf 9224434971037418749978) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 6198790635077291409424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12470404365078758056002) (lf 9297996782744185028662) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1135043461982617780) (lf 74770146295816) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194837147) (lf 774708756306296856) (lf 129756465823826) (lf 120407194837147)) (node (lf 4094074925) (lf 9150287705672744402968) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157502079175065608) (lf 14564384981) (lf 14564384981)) (node (lf 1720445434923302974) (lf 7748371178268217606156) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1319071) (lf 819747502097350696) (lf 1319071) (lf 1319071)) (node (lf 14295867593) (lf 8043600157037493141532) (lf 14295867593) (lf 14295867593)) (node (lf 14966972575) (lf 141298384551956) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 738675003700232212) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1188989885655154697) (lf 3260711) (lf 14093533204) (lf 1188989885655154697)) (node (lf 98967590576290) (lf 900814494413422636) (lf 98967590576290) (lf 98967590576290)) (node (lf 12101532535098123534344) (lf 9298140883638609985564) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1153043564894748832) (lf 10805755926) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 9961448981879765196810) (lf 3342675) (lf 9224281846451064619030) (lf 9961448981879765196810)) (node (lf 1360121175547961358) (lf 1080973872671359048) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 100948774286038799349235726) (lf 6715425585324827770924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16108044462) (lf 141300532297778) (lf 16108044462) (lf 16108044462))) (node (node (lf 100615582834835) (lf 3539325) (lf 8560181053094384680996) (lf 100615582834835)) (node (lf 12819292311) (lf 9150287701274697891856) (lf 12819292311) (lf 12819292311)) (node (lf 12544200349672429731860) (lf 8855419042361449857082) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712016057) (lf 7748371176069194350600) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537051025421) (lf 1134996726496591896) (lf 1126029657402867762) (lf 33537051025421)) (node (lf 4228341791) (lf 819738703521300504) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 1125988426656464904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 1044913185855012878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3277107) (lf 1098989367538040852) (lf 5033271307)) (node (lf 26940786663433) (lf 927837191689322542) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 8043564129339985739806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 1157554856941944858) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837190414786698) (lf 3440993) (lf 8560036932408750424090) (lf 927837190414786698)) (node (lf 3288702993) (lf 1135020366734786638) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 9297996777246626889772) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007283) (lf 1157562556744679498) (lf 2007283) (lf 2007283))) (node (node (lf 31337759301653) (lf 756683904920084496) (lf 127554489745446) (lf 31337759301653)) (node (lf 12416639129) (lf 7895981161854204739600) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 1135017065716875336) (lf 14564384979) (lf 14564384979)) (node (lf 138004481663163) (lf 134149546344456) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870927) (lf 981874339434151964) (lf 34636696870927) (lf 34636696870927)) (node (lf 516129) (lf 7526983236581629083676) (lf 516129) (lf 516129)) (node (lf 1126021967331803290) (lf 1157540562351046668) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 8560036925811680657422) (lf 3162383) (lf 3162383)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 6125057705276382412822) (lf 42333143965709)) (node (lf 128104984289445) (lf 1116991674574110772) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 837756400565698590) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726091) (lf 11141390374) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 3244397) (lf 7453376403172240179226) (lf 114908697059469)) (node (lf 11289668611578937106466) (lf 119857707204698) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448521) (lf 1080959576537169966) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 8559919828922833928200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50029859676187) (lf 1116982327450206224) (lf 111063962566726) (lf 50029859676187)) (node (lf 138001528610971) (lf 1134986279391297552) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777753) (lf 1080983765792981082) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 639588116256112652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592731) (lf 954852741804097566) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548449) (lf 9297933718055750565916) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 909815644944941070) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 9224281842053018107918) (lf 3211543) (lf 3211543)))) (node (node (node (lf 774704907479523466) (lf 3260747) (lf 127553416003606) (lf 774704907479523466)) (node (lf 11068532865974057410572) (lf 963872585778118714) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12249052440094493458444) (lf 7896026211044618059816) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127639757) (lf 14093533217) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1243022086335823893) (lf 3424633) (lf 7305658340891777351716) (lf 1243022086335823893)) (node (lf 103366442524836) (lf 7600743184681767469072) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953392339) (lf 954863185017077814) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309215415) (lf 1125974681820758024) (lf 16309215415) (lf 16309215415))) (node (node (lf 120407060603019) (lf 810731500307120152) (lf 134155988795496) (lf 120407060603019)) (node (lf 8389107757) (lf 6641539518842936737816) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 738665108095639560) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 108861046964236) (lf 1056889) (lf 1056889))) (node (node (lf 1335331) (lf 927833893154439208) (lf 1335331) (lf 1335331)) (node (lf 1736904) (lf 7600896313666168111132) (lf 1736904) (lf 1736904)) (node (lf 778273) (lf 10804936724) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 1044919782924828692) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 141841429446666) (lf 3473695) (lf 891802890870751252) (lf 141841429446666)) (node (lf 1368227) (lf 1116985077504344104) (lf 1368227) (lf 1368227)) (node (lf 1468216364308684866) (lf 9297996768450533867548) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 663585) (lf 141300800765972) (lf 663585) (lf 663585))) (node (node (lf 1171471) (lf 3440973) (lf 945838390623223830) (lf 1171471)) (node (lf 103915460010125) (lf 1116994973108994106) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480331) (lf 7527172394363048755240) (lf 15906480331) (lf 15906480331)) (node (lf 132507057627309) (lf 15838576673) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645553180693) (lf 3187075) (lf 115459727441956) (lf 10182981059645553180693)) (node (lf 1098981675520925860) (lf 6198808649475800924176) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133604958691475) (lf 1135007170112225334) (lf 133604958691475) (lf 133604958691475)) (node (lf 16242098358) (lf 8559964864919107715080) (lf 16242098358) (lf 16242098358))) (node (node (lf 120409073868939) (lf 918817891968114712) (lf 909835981346619442) (lf 120409073868939)) (node (lf 16980091067) (lf 6420223625954293252120) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 88519813251080) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 134149814779916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187435657) (lf 3506473) (lf 108856349179924) (lf 110511187435657)) (node (lf 1324087979945549858) (lf 963864889196724268) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15638012103) (lf 6346436652957855711262) (lf 15638012103) (lf 15638012103)) (node (lf 1925283) (lf 1157554856673509398) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3424599) (lf 7305649328194964455450) (lf 87420906365067)) (node (lf 105015105872015) (lf 981896879892283468) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 7822230229749414133804) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188991568) (lf 909835981346619425) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 100615985488019) (lf 3473791) (lf 9224281854147646013476) (lf 100615985488019)) (node (lf 3825655849) (lf 6862900443329807499280) (lf 3825655849) (lf 3825655849)) (node (lf 16443449557) (lf 1080966173606936634) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979451) (lf 747672308289945608) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 774708756574732316) (lf 9224281872839343685702) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 918817895323631640) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 141296639574028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 8559964868217642598414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3359031) (lf 1126027458379579412) (lf 10403029131)) (node (lf 57727649128457) (lf 1135002771931029550) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979623499) (lf 8043600158137004769310) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880488) (lf 11006148641) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 26939175854093) (lf 3162467) (lf 115459056353306) (lf 26939175854093)) (node (lf 11879702701) (lf 1135023665269669972) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 9298077842039919706156) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 1157559260223012968) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210760) (lf 810737552788455440) (lf 1044926379994791974) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 7527091316375616405520) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9298276018015710412876) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298289549712696230074) (lf 7453376393276635529224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52231030431767) (lf 89620667678748) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056825) (lf 8855148809891132719132) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 1157559254048997388) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 127552879132686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9887797121270329483274) (lf 3260743) (lf 8560027923010472411158) (lf 9887797121270329483274)) (node (lf 128105521160329) (lf 927841589735833654) (lf 128105521160329) (lf 128105521160329)) (node (lf 129206375243915) (lf 918821193858514974) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722712141) (lf 1044926383820439590) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 9224263834251578359834) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 131952335110256) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 918833288486420532) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 78074452492296) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738707979) (lf 89619862372368) (lf 137452242026566) (lf 50031738707979)) (node (lf 137451571470490) (lf 6862891440528599253016) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973385289) (lf 1135039055949430896) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606975676) (lf 82472767504396) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104910) (lf 1116979577060089886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 8043564128240474112028) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1157559254183215118) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 10066509844) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 10872832138) (lf 3195173) (lf 11140382740) (lf 10872832138)) (node (lf 1315075283132653602) (lf 783720904101576748) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 117661570236615) (lf 7600977378459460927516) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 129753177489428) (lf 2105567) (lf 2105567))) (node (node (lf 25840603766799) (lf 3408207) (lf 7453376400973216923670) (lf 25840603766799)) (node (lf 846773498580074636) (lf 918844280247222307) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432077) (lf 9298140890235679752232) (lf 14027432077) (lf 14027432077)) (node (lf 1080994218401956012) (lf 16375881844) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832447000599) (lf 3342715) (lf 137449960325156) (lf 47832447000599)) (node (lf 34638307680279) (lf 6715317483540607893520) (lf 34638307680279) (lf 34638307680279)) (node (lf 981902380739747986) (lf 9298077849736501100602) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710125068344) (lf 7305604282303086018568) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618172539944263818) (lf 954846689523949592) (lf 1098989367538040882) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 756688308737998872) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 945844441561317384) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 8707754992490189996044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109961364504713) (lf 3457325) (lf 909835981346619412) (lf 109961364504713)) (node (lf 100066833784994) (lf 1116987276527599660) (lf 100066833784994) (lf 100066833784994)) (node (lf 15638077641) (lf 8043537107742221467678) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 10335035418) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 3359067) (lf 9002749782979330211866) (lf 113811198713999)) (node (lf 855780697969049742) (lf 1135019264605519907) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 9150395803058917769260) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177961) (lf 945864784204152902) (lf 16175177961) (lf 16175177961))) (node (node (lf 819742003801809042) (lf 98966985793588) (lf 9224317882944665042980) (lf 819742003801809042)) (node (lf 3825639449) (lf 7527028265980833103888) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 8855355999663247949896) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827243499579) (lf 9002758780282980319240) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103364831715482) (lf 837759151358033948) (lf 9002956974950468698186) (lf 103364831715482)) (node (lf 12819325103) (lf 1134990677437808664) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 738678858970333196) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227913) (lf 693632411296284686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624369291) (lf 3522875) (lf 84672461881366) (lf 13624369291)) (node (lf 97318121824421) (lf 900818892459933748) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829174300683) (lf 7600896314765679738910) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621220008) (lf 945846092506480676) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82208726765350394861289480) (lf 3309923) (lf 137449289236506) (lf 82208726765350394861289480)) (node (lf 11879686313) (lf 1135024764781297750) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1080958477025542188) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1126029660020228204) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490711134344) (lf 900809545336029200) (lf 13288128562) (lf 972865490711134344)) (node (lf 1531963) (lf 900799098767605776) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1135020364251758670) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 9002920909869565952008) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614550798350) (lf 810737553727979550) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 6862945485923151052828) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 725164211931660302) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 945833992576712718) (lf 3178773) (lf 3178773)))) (node (node (node (lf 95118293049483) (lf 3424585) (lf 8560036930209727168534) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 100066497904694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 981897982156300426) (lf 8855419026968287068190) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129722466349) (lf 2105394) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3178869) (lf 9003056027753991962650) (lf 14161207443)) (node (lf 64324987412501) (lf 138549404876924) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855378520966094717072) (lf 1080962875072053300) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 738665108095533064) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10404369013426501148682) (lf 734173610880778264) (lf 134153975529546) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 7895909108658213191704) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 134151224172660) (lf 5973286937) (lf 5973286937)) (node (lf 1720445434923532350) (lf 84671790792716) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 270365) (lf 774711505823563816) (lf 270365) (lf 270365)) (node (lf 581699) (lf 8043591149838238384156) (lf 581699) (lf 581699)) (node (lf 14967070879) (lf 141297579147284) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 1062931982679457812) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 40134926016521) (lf 3326245) (lf 409620) (lf 40134926016521)) (node (lf 810742502202319010) (lf 837764099630121004) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1646665) (lf 8043735265026314502172) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 141304022384660) (lf 1777825) (lf 1777825))) (node (node (lf 43432789794827) (lf 3227987) (lf 9002902903167637831702) (lf 43432789794827)) (node (lf 1062952877763625100) (lf 954873083104755784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 1134999473530830888) (lf 1695823) (lf 1695823)) (node (lf 16174932143) (lf 16778272890) (lf 16174932143) (lf 16174932143))) (node (node (lf 1252047979033067543) (lf 3441021) (lf 1044925280483164196) (lf 1252047979033067543)) (node (lf 12416639127) (lf 7600761199080276983824) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 16712114393) (lf 90169080578056) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 1080953530968047640) (lf 1126015363751493682) (lf 15944730714125)) (node (lf 1564735) (lf 8043555118842196099096) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 1157554855733985288) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 9529622542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3506479) (lf 1098987168514752532) (lf 1138699)) (node (lf 31338833174565) (lf 810743601377476654) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012041) (lf 8043555122140730982430) (lf 15638012041) (lf 15638012041)) (node (lf 1621361844068098120) (lf 1157536165243994138) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198828687) (lf 3318163) (lf 7305658335394219212826) (lf 113811198828687)) (node (lf 3288719377) (lf 963883580894396494) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 7527109346167288709164) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175145137) (lf 1157540566511796298) (lf 16175145137) (lf 16175145137))) (node (node (lf 963870386419851410) (lf 684626312694005776) (lf 108862791794726) (lf 963870386419851410)) (node (lf 8120639513) (lf 6715389541134645952528) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 9298140907827865796680) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139105067229403) (lf 115457848393736) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 17044242358287) (lf 927831143905607708) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 6641539521041959993372) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967331868874) (lf 17248124940) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 738668407570071566) (lf 3195149) (lf 3195149)))) (node (node (node (lf 42332338626571) (lf 3440961) (lf 8559982887014198624278) (lf 42332338626571)) (node (lf 128104984289447) (lf 963869287243235380) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 8855274911780210950174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 1098968479837356068) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907429036952849055752) (lf 3309929) (lf 1062934181702942746) (lf 82209907429036952849055752)) (node (lf 16174686377) (lf 1135026961187029027) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 9297996778346138517550) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 6124949611188743929864) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1269787) (lf 981874338628845584) (lf 15838576690) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 918813497277120528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967038103) (lf 1080981566769725526) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672121417788) (lf 9224416946743304585224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218076311) (lf 900809546275553310) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105535) (lf 6862963500321660567580) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 9529729038) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 7453376396575170412558) (lf 3293461) (lf 3293461)))) (node (node (node (lf 112710479126669) (lf 3162443) (lf 108861718052886) (lf 112710479126669)) (node (lf 59926403915789) (lf 927843788759089210) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1080950780444147742) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 13556596769) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46731190542357) (lf 3252619) (lf 9224470999834437779482) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 6346364587667236257808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522263958689046594) (lf 900819989488533558) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16712098007) (lf 891787497707831304) (lf 16712098007) (lf 16712098007))) (node (node (lf 102814874558611) (lf 774702703288090648) (lf 134154512400466) (lf 102814874558611)) (node (lf 4094074909) (lf 702645113209454616) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 74775447896072) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 9224110704167666089996) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 837761900606865448) (lf 1319069) (lf 1319069)) (node (lf 14228750536) (lf 819740902544556060) (lf 14228750536) (lf 14228750536)) (node (lf 778333) (lf 270356) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 10334978068) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1188989886728896521) (lf 3309863) (lf 15570108436) (lf 1188989886728896521)) (node (lf 1368103) (lf 918828887084204067) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 981870489130188828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 876611) (lf 17248206870) (lf 876611) (lf 876611))) (node (node (lf 9961593097067841052682) (lf 3391829) (lf 8560235088593331830806) (lf 9961593097067841052682)) (node (lf 11142112670088899641358) (lf 1117002669690388552) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623630) (lf 6862999537914772619308) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 131957100495022) (lf 141301337702450) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 118207768879251) (lf 3359103) (lf 9002902910864219226148) (lf 118207768879251)) (node (lf 12282290327) (lf 702640715162943504) (lf 12282290327) (lf 12282290327)) (node (lf 12544308438262711230484) (lf 9150566947541339553850) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16711884985) (lf 8560027915313891016712) (lf 16711884985) (lf 16711884985))) (node (node (lf 51129237069837) (lf 1134990677303123992) (lf 1126034055449444402) (lf 51129237069837)) (node (lf 8523341883) (lf 7822257240352062128152) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 725157614727577612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 1098956382188765198) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3309875) (lf 1126010965704917012) (lf 1812062219)) (node (lf 57727112241161) (lf 954858789453594670) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 6862999530218191224862) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1157559254988521498) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354318991) (lf 3473761) (lf 9224119719063502241818) (lf 927837191354318991)) (node (lf 7583703085) (lf 1135020364117164099) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 837764097147093036) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 1157552661676752978) (lf 16846332147) (lf 16846332147))) (node (node (lf 48929945346069) (lf 756694357259911184) (lf 129753513033766) (lf 48929945346069)) (node (lf 16711622839) (lf 9150359758868735950864) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 9298140910026889052236) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135045111048913114) (lf 137448081276936) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 52228882915343) (lf 1080953531236483100) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 7600770212876601507868) (lf 1056831) (lf 1056831)) (node (lf 1126020317460381850) (lf 1044923633632083980) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 9529868302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 90170020102166) (lf 42334217707533)) (node (lf 101716168319113) (lf 1135006073083625524) (lf 101716168319113) (lf 101716168319113)) (node (lf 129206509478091) (lf 8043681222930297585694) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056427) (lf 11141128230) (lf 2056427) (lf 2056427))) (node (node (lf 97316511015049) (lf 3285391) (lf 7748524308352129875994) (lf 97316511015049)) (node (lf 1378131176279400482) (lf 1117024659922944112) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948559) (lf 1135002772065714222) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 8707493781512778776584) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437539397643) (lf 1116971880478695440) (lf 115462009143366) (lf 32437539397643)) (node (lf 104466222637210) (lf 5829873772398985314328) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401685) (lf 9298276025712291807322) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180221) (lf 675616911396077580) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 963859941058854942) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105533) (lf 774704906270769180) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 945844441963970574) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8560235084195285319694) (lf 3277079) (lf 3277079)))) (node (node (node (lf 918820095555379338) (lf 3293515) (lf 129752439291926) (lf 918820095555379338)) (node (lf 90673421238059478307602444) (lf 963872580610580538) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 819747499614322728) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639725) (lf 14094180434) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039678521868309) (lf 3449251) (lf 7748380198661611896868) (lf 1243039678521868309)) (node (lf 1098981675520925860) (lf 7895891089861657165840) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092925651) (lf 9298140897932261146678) (lf 133605092925651) (lf 133605092925651)) (node (lf 16644980950) (lf 6051207670890045292552) (lf 16644980950) (lf 16644980950))) (node (node (lf 120409073885339) (lf 819744752580083736) (lf 137454523727976) (lf 120409073885339)) (node (lf 8389107741) (lf 6862900447727854010392) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 747672307484598280) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 111060070252556) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 954855490918711336) (lf 303139) (lf 303139)) (node (lf 1736908) (lf 7822257242551085383708) (lf 1736908) (lf 1736908)) (node (lf 761945) (lf 17247387668) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 1062934181702746132) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1204363) (lf 3490079) (lf 945846087204503572) (lf 1204363)) (node (lf 1351717) (lf 1134999476013858856) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 837755301054070812) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 115459526115348) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 17043571204107) (lf 3457357) (lf 1062931982679687190) (lf 17043571204107)) (node (lf 130304812884133) (lf 1135009371618508858) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 900812292907139112) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 15839010924) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3219847) (lf 127554355527716) (lf 1237015)) (node (lf 1499191) (lf 6346382602065745772560) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 8043681238323460374586) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 9224047651573859532808) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 927831143637172248) (lf 945864778902454322) (lf 6862900449933387776138)) (node (lf 12685058221) (lf 6715371531134182948888) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 141296371384328) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3187075) (lf 137448349712396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261177481) (lf 3522857) (lf 115454224252948) (lf 110512261177481)) (node (lf 1324087980348203042) (lf 981879287706239020) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13490512009) (lf 6715371534432717832222) (lf 13490512009) (lf 13490512009)) (node (lf 1990819) (lf 1157559254720086038) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 3473751) (lf 7748371185964799000602) (lf 113809185431691)) (node (lf 12819226791) (lf 1080976068271767587) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 7896017206044386557996) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132188794928) (lf 909835987185123398) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118208171532435) (lf 3506559) (lf 8560235096289913225252) (lf 118208171532435)) (node (lf 3825655833) (lf 7526983229984559317008) (lf 3825655833) (lf 3825655833)) (node (lf 134154915848402) (lf 9298276008120105762874) (lf 134154915848402) (lf 134154915848402)) (node (lf 68727732002907) (lf 7305658325498614562824) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 85837127663781805736230924) (lf 783715955829489692) (lf 9002956972751445442630) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 954846692342661144) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 1157507577001721868) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 9224047654872394416142) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624254603) (lf 3359035) (lf 1099008059235991572) (lf 13624254603)) (node (lf 89462576903014139050622984) (lf 95668451393582) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 58829040082955) (lf 819742002056183838) (lf 58829040082955) (lf 58829040082955)) (node (lf 131957033337000) (lf 11007172644) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 26939175854089) (lf 3195235) (lf 127553684439066) (lf 26939175854089)) (node (lf 11879702697) (lf 1135023662652096579) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 918828890439909420) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 1126027460996972648) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 819744752043212816) (lf 7748542329347709157414) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 819734305474789392) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 1117004866230616140) (lf 14967038163) (lf 14967038163)) (node (lf 1130536563082215610) (lf 9002902895471056437256) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 86440483642843358226989070) (lf 756694358199435294) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 401441) (lf 9150296715071022415900) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 1157562552583929868) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 129751902421006) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9887797121271134814221) (lf 3293511) (lf 9224110709665224228886) (lf 9887797121271134814221)) (node (lf 6789194545579406164104) (lf 963870386754863158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314800843) (lf 8043708244528061857822) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 1157559255793827878) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 8707773014585280905242) (lf 7674638256168252850312)) (node (lf 64325524299827) (lf 1135043453861691427) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 9150566944242804670516) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 7305550239107557474312) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10404368998033204142090) (lf 734172511369134104) (lf 115462277578826) (lf 10404368998033204142090)) (node (lf 137451705688218) (lf 7379400274593406222360) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901717) (lf 1135043453995942008) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606910140) (lf 675616913275142156) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843072142) (lf 1134996726899245086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 783712105525526556) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1157562552718147598) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 82466727706644) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1122313) (lf 3227941) (lf 945847186716147732) (lf 1122313)) (node (lf 1315079681179164706) (lf 810742501865848876) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 13826064583) (lf 8043699236229295472668) (lf 13826064583) (lf 13826064583)) (node (lf 1826977) (lf 141303082745876) (lf 1826977) (lf 1826977))) (node (node (lf 43432789811215) (lf 3457359) (lf 7748524306153106620438) (lf 43432789811215)) (node (lf 1062952877965025444) (lf 918844286085726280) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323533) (lf 981877086199955496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 17248977012) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 3375485) (lf 891802890870865956) (lf 47832447049751)) (node (lf 30239992635415) (lf 6862891436130552741904) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 918836587021303866) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070709319761976) (lf 7748326140072920563720) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8043618171440365453450) (lf 963859940656201752) (lf 1126010965704917042) (lf 8043618171440365453450)) (node (lf 16980091053) (lf 6641602569237720039448) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 1157540562082611208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 9002902897670079692812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109962438246537) (lf 3506477) (lf 945864778902454292) (lf 109962438246537)) (node (lf 100067236438178) (lf 1135001672419213347) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399305) (lf 6641602572536254922782) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642281) (lf 10805788698) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3391835) (lf 9224110711864247484442) (lf 96217938911371)) (node (lf 1450033) (lf 1135019267223158860) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 9297969755648862617644) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 1157540566243360838) (lf 16175177937) (lf 16175177937))) (node (node (lf 963857191877664914) (lf 138549404860483) (lf 9224416962136467374116) (lf 963857191877664914)) (node (lf 8120639541) (lf 756683910691487760) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 9150503904843137646664) (lf 52232641470487) (lf 52232641470487)) (node (lf 67627146502203) (lf 9127215112) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 846764701413228684) (lf 837755297094647836) (lf 9224416983027188301898) (lf 846764701413228684)) (node (lf 12819325087) (lf 6198817663272125448220) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 1157515273583230988) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7748326143371455447054) (lf 3260681) (lf 3260681)))) (node (node (node (lf 909811796654784651) (lf 3350935) (lf 7305604289999667413014) (lf 909811796654784651)) (node (lf 101716168335525) (lf 918833290969448500) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979607051) (lf 7822257243650597011486) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925227) (lf 1044925284308811812) (lf 1925227) (lf 1925227))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 891797393312727066) (lf 82209907356971112272592904)) (node (lf 11879686289) (lf 117658683949142) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 1116987274044571692) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 1157562559026380908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454294) (lf 918823943845543952) (lf 13556596786) (lf 972878685320454294)) (node (lf 67624059232307) (lf 7600977371862391160848) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430134423) (lf 1080980467258097748) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366077) (lf 9224281838754483224584) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614550765582) (lf 819744752982736926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 8043537106642709839900) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1157509776159227918) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 1044913185855258638) (lf 3195157) (lf 3195157)))) (node (node (node (lf 112710479093899) (lf 3457353) (lf 9002758787979561713686) (lf 112710479093899)) (node (lf 8560118009301034123400) (lf 900822190994817082) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053955576194228362) (lf 9150566932148176764958) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68726792233005) (lf 13288128545) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161240211) (lf 3277173) (lf 9224416956638909235226) (lf 14161240211)) (node (lf 33538661720085) (lf 5756068777307456864272) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1135006070600597556) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 747672307484491784) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421711769747) (lf 711652308504789016) (lf 137452510462026) (lf 87421711769747)) (node (lf 4094124061) (lf 8043483061248158040088) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 725156514947497992) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577273406) (lf 693631311784656908) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270361) (lf 783718705078321192) (lf 270361) (lf 270361)) (node (lf 614467) (lf 810733703289798684) (lf 614467) (lf 614467)) (node (lf 14967038159) (lf 141298250317844) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 1098960780235292692) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40134926082057) (lf 3162407) (lf 13288128532) (lf 40134926082057)) (node (lf 94569275629730) (lf 837764093187670060) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729259986953) (lf 8855419025868775440412) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 1157509776696098838) (lf 2105553) (lf 2105553))) (node (node (lf 43433863536651) (lf 3277139) (lf 9224263832052555104278) (lf 43433863536651)) (node (lf 8707709976289488437388) (lf 963880282359513160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 6641611587432091074604) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772278959) (lf 17249026170) (lf 15772278959) (lf 15772278959))) (node (node (lf 1252047979033116695) (lf 3473789) (lf 1125990074983792676) (lf 1252047979033116695)) (node (lf 105015642742935) (lf 7895909104260166680592) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995624981) (lf 8043744288718243676218) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 738665109035188232) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025429) (lf 1116982327987077144) (lf 1126027458379579442) (lf 33537051025429)) (node (lf 4228341815) (lf 8043591147639215128600) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 1098966828892192776) (lf 67626072629275) (lf 67626072629275)) (node (lf 3318163) (lf 78068681179150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 3162419) (lf 1126008766681628692) (lf 1006739467)) (node (lf 22542605918217) (lf 837765199141748782) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 774706005782396958) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 1157540563290570778) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 783713206245908618) (lf 3375457) (lf 7453232287984164061210) (lf 783713206245908618)) (node (lf 7583703087) (lf 981897979403911246) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 8043618180232095678508) (lf 13893197967) (lf 13893197967)) (node (lf 16174948529) (lf 1157552661139882058) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253401) (lf 734172510832263184) (lf 111061815083046) (lf 1253401)) (node (lf 12416639157) (lf 7527046280379342618640) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656798742) (lf 981894678385999944) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139105067163867) (lf 127552476479496) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 34636696870935) (lf 954852741669879836) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 6862900449926877265948) (lf 516153) (lf 516153)) (node (lf 999919527894007962) (lf 891801246301208588) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 8560027918612425900046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957888523) (lf 3473729) (lf 8707556839604143472662) (lf 24740957888523)) (node (lf 128104447402121) (lf 981883685752750132) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233316286277107722) (lf 9150422816960100646942) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941739) (lf 1157559255659610148) (lf 1941739) (lf 1941739))) (node (node (lf 79724190736521) (lf 3342697) (lf 1098962979258777626) (lf 79724190736521)) (node (lf 16174686353) (lf 1135026963804553306) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 837765196658720814) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 76974940848136) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 17044376608779) (lf 1080943082922598416) (lf 16375513138) (lf 17044376608779)) (node (lf 11585104751533025091610) (lf 1080943083862753296) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14430036119) (lf 1135024762298269782) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792886373586534460) (lf 6051171644292049518604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014032031887) (lf 918823944785068062) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 7600833263271384809500) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 10805690382) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 9224263827654508593166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112711552868493) (lf 3195211) (lf 111060741341206) (lf 112711552868493)) (node (lf 11068316686594672459788) (lf 927843783054745658) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 1134993975972691998) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 13557309514) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 3375481) (lf 91270471270436) (lf 46732801155093)) (node (lf 134702591025317) (lf 6715299469142098378768) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157712302146) (lf 918834387998048310) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16712097975) (lf 1044909887320129544) (lf 16712097975) (lf 16712097975))) (node (node (lf 120407060603027) (lf 783715955561054232) (lf 137453047332946) (lf 120407060603027)) (node (lf 8389107765) (lf 6198817661073102192664) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 141296371138568) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 91268860657676) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 900812295390167080) (lf 1319065) (lf 1319065)) (node (lf 14228750536) (lf 7379535384781250838556) (lf 14228750536) (lf 14228750536)) (node (lf 778329) (lf 1318932) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 84665750994964) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1188989886728962057) (lf 3326247) (lf 15838576660) (lf 1188989886728962057)) (node (lf 30239724216359) (lf 918828892922937388) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593320968) (lf 1080949680932519964) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 876579) (lf 141297310908438) (lf 876579) (lf 876579))) (node (node (lf 9961593105863934074890) (lf 3424597) (lf 9224470997635414523926) (lf 9961593105863934074890)) (node (lf 97318524477583) (lf 1135017068199903304) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720590862) (lf 7379508371979579588652) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16107815086) (lf 141302814277682) (lf 16107815086) (lf 16107815086))) (node (node (lf 100615985504407) (lf 3383707) (lf 7748542328248197529636) (lf 100615985504407)) (node (lf 855785096552431766) (lf 6198817656675055681552) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368595) (lf 9298140900131284402234) (lf 14564368595) (lf 14564368595)) (node (lf 9445854496202495295672) (lf 9002749773083725561864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569877) (lf 89620399243288) (lf 7748542346939895201862) (lf 51131384569877)) (node (lf 4228309039) (lf 8043618169236979400728) (lf 4228309039) (lf 4228309039)) (node (lf 104576584816600607743361050) (lf 1157503178955145228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 5682272792713718054926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033287691) (lf 3326259) (lf 1044950569250865172) (lf 5033287691)) (node (lf 57727649128485) (lf 963865988708352046) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 7822230222052832739358) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789159081) (lf 1157562553523453978) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354310794) (lf 3490145) (lf 10335174682) (lf 927837191354310794)) (node (lf 3288670225) (lf 113260637438030) (lf 3288670225) (lf 3288670225)) (node (lf 14966972559) (lf 7527172396562072010796) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 1062964971585765458) (lf 16443662547) (lf 16443662547))) (node (node (lf 84626873552489231146975240) (lf 774698303698001936) (lf 134151559610406) (lf 84626873552489231146975240)) (node (lf 12416622761) (lf 9297933711458680799248) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 981896877409255500) (lf 14564384967) (lf 14564384967)) (node (lf 1135045111048913082) (lf 1044909887320375304) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 52231030431771) (lf 1116982328255512604) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 7822131141761518780444) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 1157552656979132428) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 108861181181966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 738672805616582678) (lf 42334217805837)) (node (lf 128105521160357) (lf 98966986276916) (lf 128105521160357) (lf 128105521160357)) (node (lf 113813212455051) (lf 7600977379558972555294) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925323) (lf 17248337958) (lf 1925323) (lf 1925323))) (node (node (lf 114908697059465) (lf 3375473) (lf 8560181047596826542106) (lf 114908697059465)) (node (lf 1378133375302656034) (lf 1135039055815114787) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448465) (lf 819754096684089396) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 639585915219591176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738724379) (lf 1134986279256350736) (lf 127556637229126) (lf 50031738724379)) (node (lf 137451705696443) (lf 6198808653873847435288) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 1117012562812010586) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 747674506507747340) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 981874339568369694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 6862972507520915324956) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1157552657113350158) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 9224434964440348983310) (lf 3293463) (lf 3293463)))) (node (node (node (lf 918828891648401546) (lf 3342667) (lf 134150485868566) (lf 918828891648401546)) (node (lf 97318390243469) (lf 981886984287633466) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 8043618178033072422952) (lf 14027432139) (lf 14027432139)) (node (lf 130307900154029) (lf 17248698450) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645553180693) (lf 3473785) (lf 11006263332) (lf 10182981059645553180693)) (node (lf 134153036562613) (lf 8043465042451602014224) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211795902611) (lf 981884782781349942) (lf 118211795902611) (lf 118211795902611)) (node (lf 16644980918) (lf 6124994647185017716744) (lf 16644980918) (lf 16644980918))) (node (node (lf 120407194820755) (lf 837759151089598488) (lf 134156257230956) (lf 120407194820755)) (node (lf 12685107381) (lf 7822131139562495524888) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 9127075848) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 115458116829196) (lf 2105597) (lf 2105597))) (node (node (lf 319523) (lf 963862690173468712) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8043618171436002656284) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 108862456250388) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 1098962979258581012) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p42006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc07452eda5ce337a974c7830efe395c34587811a06341453683e325d24bae35f8628a5d3495c9728cdea5b31e0c68087811a0618b467a8e570efe4b6434483f325a71dfc682878125a6340a973c21306094b6e3d287eaa5b31e0c3bf8e570d121a2c68087811a0618b467a862f18fa0f8c1ee83f30de63b2610982fa9caf4b6c31192d91cad33fe75b8ec90c1a16d475e859119fd4b6e1f183dd25ce4b6c971c6c705fd4b6e97187830efe4b6a971d2e70c46198c3c08d030f0634043bf8d050eea0fa41ee81b117ea17441be875712221e744708e8f0dd64b8c1f9869119ee084c2678c7d058218bc35552e78c461e04681877f1a0a337c37692e58d963a3a971c7811a061e0c6808cf50c864b863168e82a5bf057c96ec7291c7d33e667c85e5188d4b6e14484910d21395e3c08d030efe34141f183dd060a337c3658e571c260ba475152d98efe1e041f183dd05f61bb296bd23511f14b5648288c4a5a733ec3648e8ea5a30fa41ee81b0a59f06c45fa52cd8c260fa41f183dd01d60bfc0a78e1319be03cc5cd52cb9bca185c1f483e71b32039c0618b46a5930fbc01f8454a58f01240c852c58f061dfc32b8688912f13e43c8c005112e23743c852c3803a3a6e40b87a9920a1ea240fc81f1d36101a960c54d08254afe07792bd8092003295dc2f104214ae631e871ea5234a349484bdba5720dc41b68bdaa5732f541bd8c04a56f1dec2b085d50c0d4ad61e5870f24fa2152959d27b034d4a1e306928682f30f5430681e482eb05e40ba800ca563011403f52af87124aae0fa81ac8edf181c955876ea55b181c91c92ab923a22da954c38903ea05dc0d652a7a4d648ea952d2930b6d46de1ef83cf236d4a8e35e8628a5430b14149418d8af6149a0c5c18d000e062a94fc4db0bd64a2430d845b253b15ec1fe46b98f06139c35c529b8c1a183c1f552998f061ae294bc45b09814a5642983caa513136c944861aa527143428786c50b754a461178266a4d749ac1e5528f842609c2946c203040a099a945c6bb0dfd4a2621184c0a50f130432f869aa50b011403d52838d821bf2940c7a5118549fe114831ea4fb1e7c47d527b8c0e1fd448988b8a4a7494c0d05279922620aa93bc1f500f206ba93ac913113922fe3d188bf0c0d49ce1bd926ea4e31824260526f8b9a19bc13e847d105e22264608888a4db0f2c91c926b90a2247648f891c8fb7241c3ed526982da499e44a87ed91ea1fb2932c6590d1d498e320871ea4c319643464daf859a0e1c1098daf1b5a0faa92fc2cd070e084c146525d83ee491c30983eaa4b7069c17a87f7108723f442152598d8218a292bc213070e0bf20a5c1f70295077e0f981dea4ab196431452538ff60f2c928c7a310b1493e0f981f716ed49367368e6b07d5397e72d8e5f07d5492e1d5835ca437486c3ed52498ca6407a6fccdf71bf20faa0a8c1f70b060542923c1f702a149160f983af03bd490e43c8894a48323d43df47738eee177c3b9452f8a5e14ac3034847923e211a91fc65d0c5148f621f847aa4771ddc2f18772a4731ddc3b952378ef217441e581a710a648d648987f4a4671df435488758796239447388568f0f1e1c43a490991ea2422451c91f1145226648f888a8f2f226436b879711e1236648288d88f0f1e1c46c8674a463206411148c7918e1882917c81b0fbb23743ee522d8c1a0fa41ea817f0b7203b40f1522b8c2e0fa41f3807701c947fe36191fea43f489c2024867916a219a757d1ef102d1e6e3cd881e9d3b207c2048e9b8f3621a23c5c65d043a07fc3c187810efe1834360873d0e7e47fc34c86fd0dfe16241a685b7092a14a418384af1d360b8490188391d5e1e2c1f6886108113a6e74e8e9b24330fc490f47bd920e1ef28fec3ed09324862113c1ff23fa089a914c3ed03fe1e0c3c086430c8a105411884050446489e43388b5103920ee20a83f88f2720ec3c992258f220012911c65d24431e0c34c521f881213e490ec8612437241c44952198ca6477a43cc8f510f11e163c28004a42f149c67d48158f362052903c7830efe481a90ac48707f9484e3c1877f07ce0f7402384870d120a3c04044f787e213da908c3e307ba0bfa8e9c00523a608423e6c9050f9905ae01c819502d5483e1f886cb0d920b7c90084f6a41b22d444c48cb8c4213dc465920b91ba225a904c4250c8520663108819120e231a903c4850d1148161ae873ea4070fc427c82e12403226445a883ca3cb18848f282e0a3ff1e041f183d50dfa1bfc2a7831ea3fb20643c5883905c147ee07b8e12a3f3065408151f7a38220e28fac2dd10721e2c40c8224a3e7232c31051f1906e47be482880aa3db0bac16f51eb87de194c3c751e985da479e31082df23cb232c8f1c8dd10751e3647a878ca3c3035c02180baa3bf471422c51dd87ba0f541ae487d916a21f23c7c45710f21e3c8edc78d000947168e28878a3b3471c43b51d78f02152c37e51cba39620628eac621119a1e563cb87950009474e40589050f094746021800ca39f10248e6c86123971e2c3c4c7890009472646391c7920e21828e2c78f1193232431051c38a9a144a8e0c90710313aae1f683ef1d5546fe0ff8e5ea37b3a0c11c8e48a37707fc11342db84020b6a8dcc20105b913ce1f884f2a36f081415651b589a60b0431886a8a3670f9c1f1822904d1) (ReplayFast.packedGroup 6 0xf74663866b1b82016476552e58c2e0fa41f3802701d13b2e0d88c109d871e043c1864499f33b0c3c0878307d20f740d88c110c8a3b2c6728ec31d921dfc6a487831a86185c1f483e70426098466380e919f22d52966c7830f02094c3224ecb9d921e046a3877f1a920b8c36592cd1d964b4e35d86eca59b1dfc6a48ec90f06350c1f383dd25993b0e1ee8ec907ce1e0c6a1877f1a923b0c966c66b0526331a462c8c50c413b263c08d470f06350c3bf86911d924b3492f8645191218bc74152cd8efe1e046a38d4919ca4b4c9724ec98efe1e0c34882891d924b3474792d38f061e043bf86ed0c461a22966c77f0f061a4414492cb87c60f7417d4ec98f02351c3bf8d4907c60f7436386cb060a33926f2c7f512261f8a6e2c7a111c9340e0a98ba49a030f8c1ee8cff8d8e0c1267dc3e707ba0a3a67cc19304e619ac02c80831b8133de3c187810c8a00a43214cf58f021bfa66fc0ef001932ce3888c7d883e311e47f886f91ce21ba5fac2890d152fbe07b80f517dd2e6e471879f10da107a5a3c207060919363d2882680e301c474780710f02340c3bf8d0507c60f7436582ff19bd01c63c1878100e2190c326482384260a3a326c7831a021dfc682864d0f02340c0388cf50c5a3b0c3348cf70cd632cc3638b9b0ad60f8c1ee8523188e0144243807700f233fc5a38bf50d7a208c37683331d9231f2623c7831a021e04681807119ea18b43bf8d050c9a3b0c3358cb307ce0f741494b9b80e20fea0e2c7830f02190a038c617038a003c3098c47087618ac3c18d0100e233dc267877f1a0a19a42e687811a061dd41f183dd1736014423e8883110e1e743d088e1122e1aac1e082bd05821d5c6598c7d0d8e1b2c9764c478c9a1e0c680877f1a0a01c467b86691ad6133c2e681c5001e1e046818a6d0eea0f9c1f184251d8618bc63e826f045e2e6c028847d188e220c3ce88b911c2181c67c8b4705861a9a67cc61707d20f9c07380ad015233e25cdc07119ee0714007861707d20f9c0748dc5168d01c61f987831a0201c463e81c5001e1dfc682861307d20f8c5cd866b25e632ca5cdc77f1a0a1e046818cfb0d9219346f28eca80e30714007864d14da184c1f483e307ba01c41f98cfb1c1e054c5cd80f502722fd471281b100de06b471ec0eb001937963c0877f0d761baa623c1c5001e1e04681861307d20f8c2b792f090471dfc682837d0ba21e0c68084d7058607c43c08d030eea0fa438888f911f61e743cf87f50f8a22ec0d280d10c0e05540de808502f2311a038c7831a021dfc682866b19664bec0e2800f0f02340c3ba861307d20f8c1ee83f319f61b242b385c900e218ac38888f90f3a227428e8153173603d497c40718efe34141f98cfb0b921e0468185670d921e0c68081c5001e19ac65992ef168e135c0f8864d14da1dd41f483e707c60f74138826f042608bc66f86f306ee0aa41498de5259601c403c800d17ea4b3407c8e3d02f24acc0de8c46838b19343c08d030f0634043bf8d0507ce0f8c411862b0c5e31f40e28d9504e219ac3348cb319ee084c1f98cdf0de61b2c6cc41c58f0634043c08d03104618bc63e877f1a0a4bfc014802717362d1c0f784d7038a33dc2e686691b8a014406a87c30f3a220c23e4dc58f0634043bf8d050cd219346e0805b260507163c18d010f02340c411862f18fa009c5a3802917364c0497f81c507e637149698cb300b24c0e9688bf4a5fb013400652d38f0634043c08d030c5e31f4326877f07ce0f7414b92d304261bca6e2c77f1a0a1e046818cfb0d9219343c18d0107ce0f746e08dc50cd61bcc6598213052d07163c18d0109ae1e04681856f03de1dfc682805101aa1f0c3e287c70f3a1e7c3d087f510561f9442b88bd028a07145fa8079196619ac1bd827a838b041c3bf8d050eea18341f483d50ba20df430381a5079607140aa81e3188d208e97d92fd10454bee3c08d030c260fa41f1833526024bc272bc0710019208e3c08d0319f6159c3bf8d050d921e0c68092fb0cd233dc3358cb30c9a1dd41f383dd0e2223ec3cf87c51046364c9778d99168e0b0c3798e57052e084c32248238f02340c67d85670efe341436487750e2223fc3d0882311f61e7c3e287831a024bec3348cf70cd632cc32683e707ba4bfc72b8297086a081c762824b0de6084c63e4e5780a201dc5a381f11cad4bee32692faa6030ccc19a8c7d00522e6a97fc2c1058631f40138b46a5fb19343c18d010efe34141f98cf70cd24bee6ca84351d854bd61618e5789ae0352326ce570f02340c3c1877f0d124bd432652d98586135c355521786ee1d5a326c64d0f061dfc72b86890d160fa41ee921725b24be65fa807903614b6696c86630f02340c3c18d010efe34143ba861307d20f8c2e8837d0eae4bdc48883c306660cd43ce8c7d173623840a986ab0052134c67a52178f02340c3bf8d050c261b1c3649216a5ef0df42e887110eae4ba647c92cf92262442326c7830efe395c344868b25b2198c3c08d031a0234143ba83e907ba4ba463e83330582193497b871111f223ec3ce879f1222238c35585ff09ae1d5c5a3837d00ee4b3a97bc7830efe395c34487811a064bd62b3856b19f60fcc67a464da5d2395c3c1877f0d124b643c08d031a0a1b2467d83f30c9a3a0a979d2ef168e0044978c15317354bbe30b83e907ce)) (q (ReplayFast.packedGroup 6 0x49c21d8cf518ea1e046b18d3317520cd42b781ef0efe35943ba86c70d761bf438686eb081623ec1f98d4b0f3e0af42f284c511764c3a093d2d71a660f8c1ee802b2422035c17d931325ae1e0c572821700e648ac60f82bd07fa1b843bf87831aca0df42e88cf518ea049c3c08d631a662ea42b7805115ca1dd4306822b0c52197c32e86970b6a399c9808d5aa3f707bc8fd53179a6600c467d52d78f060f8c1ee82fb05fe081c1098ccd25ae4c563c0928aa6271e043bf852326171afc37552d78efe1e0c6b2837b19ea31d409387811ac634cc5d4833503de01443ba822919b60e9415883cb2616214a6f3c0eb1b33011400648558796051442a87e591fa1f9267accf5024e1e0c572860d07d20f5418e81e723a21e0c1ea860d07d233d4093831d03c605543c08d631a662ea419a856f03de01443bf8d650eea05bc0778c1f198e17441be86c7034a4b5c3864cf58f0634cc5d487810dfe1aec3618cc78efe1e0c6b287811ac6184c1f183dd05fe149c6634c89983e17440798ea31bca050a5f7c85507951e2e6cc81391c2505be1f483dd02de06b2093c78315ca1e04644878b001a2fbc63a8125024e1c0a5f7c78319122b943c5800d1a662ea45f786c70f02358c19a856f0eea33d43ce8dd391f21c3267ac77f0f0635941ee8c8915ca1e2c00680eb07d206b460f837d0ba234cc5d48bef0d8e03b40f780510eea18343fa8911034a1d4c0ad87210b72356a3c5c7830efe0fa41f383d5008601143c582ad02f2336c63a808d16ae01ac03482bd0d2233947444bef8efe1e0c6b287811ac6184c1f483e307ba03b407582ff0a4e06b46768d4f17de1b2c7094c8987c60f7464482ff07c60f5435d831f19e932263c187810efe33b4969877f0f0635943c08d630d963222663cd4f198e33b23c5c77f0f06359430683dd07aa010c02280471ba61e2c1b185bb1bce4c4669287291ab54a1e3c18617250e1a7a987c5cd0c0d4c2e3ce882b04ed4c260f7814701aa1f9447e87c4a60f121c2604d33a60634cc08ec781023a046c3814d33a606041c028878315ca0fa41ee83d5001a010c02280471a6605e460f8c75260e4c2c03881231aaa1784984877f0f0635941be85d103da1dd41ee83d5034a1fcc3fd87a70f461ffc48c81cb0ea60e6c390930d86c63492985c77f0f0635941be85d103da1dd430683a1261606943f987fb0f4e1e8c3ff891903961d4c2ed87210b76356a985c78307ba0f54984c15906ba3492422c91f10894c1e3c1877f1aca1e046b183e307ba4c1636386cb05fe33b2699c3e907ba34ca981c3e907c6184c0a7530183da056c2ed927b03494bfe48092fb91821fa297cc04b0019351e3188d46a5e71e0c154869aa42f048c9234ea386fa069a733c783099e13146a54e278d96485a644cea31cce0f8c1ea8e27063e32226b5c7830f021dfc37586230d15321e3c18c870c5a35aa643c783190e34e2947c3e707c64a3a5d2c62f17494bc692d88b6a5df181c976c7e511fa22ea965c7a10f8d496e48f87fea3f7051c6f281a6a3eb0d4c8f24e4b83fa08047254ecb84a2086216ec2010f021dfc35d86fd0dfe1bb4294830705c613d490082dc9d931e041f183d5063e1aec2ab86fc9d4307fc8fa4d3f8f021dfc31386ec99cb1e0c3bf8ce51a7e3592729c6230dd535ae3198c908433080c10c4c878c5e321a6a3c0151b25350e2ac86fc9a7f19b46684ce58f063392687c33525ed33ee3c187810c96358c5d48c911a7218cc00b8d9299cb19a43378ccc998f1b2c8fd42bd857a3b243c18d430efe3524672866b19f6331a681c31d0e0533967648ea1057a394c9658ce505d2383a67cc43507f1095e3c1878104ae1912644c30f00e131963d287ca98230f9c15e8ec90efe35243c18d4307ba0a5c663866b1d112e960088d9286a3472431042bd8f02351c3c18d43057a32243178e830f021e0c32282bd87f233e402882070efe35243c18d43057a003c0138b5503e20b0c26b80d50f861e74415835119ca084c663866b06f609f21a8c2bd00522e940138b550f02351c3bf8d490d960d4215ec7811a8e1dfc6a483e307ba0af436386cb05fe3392414c61707d20f9c04180810086039a15eccf900a2081c3c08d470efe352430b861307d20f9c1f18d0f16aa039c02182bd182202042e8837d04263394197882901e6340a414c1ed24b50af630b83e707d2039c0428cf900a2081c764877f1a921e0c6a187750c260f8c1ee8073198e0af4335837b1ad6365413e8829105a1e9c3d087ff122e054c70781ad0eae2e9409c81550bea38940e481d118c9343e67c83e907ba03046878213010601fc699c0450359343e30983e907c6339468183518f02351c197877f1a920ddc3c18d43058607c467c82070eea0fa41ee856f1a6603cc60881ad008a3b2c3ce884112220bcc1a883cb10aa1e7c47d870c86a31dfc6a4877525da31940b881731a1e34fc1a885c30ea54bb6559839b02ea343a765c7811a8e0cbc3bf8d4906ee1e0c6a182c303e22acc3ba8853079605d40068d0f02de0e6c6324d338f02351c2b7832f0efe35241bb87831a86135c16181f119f2014410387750c1a0fa41ea82f510821e743e187e310a603440a183cb010a041c0e081e718c933e676483e707ba0a4c3c08d470f06350c67c862d1a6618bc64492e516aa3b243bf8d4907d2) (q (ReplayFast.packedGroup 6 0x1dfc3c18d6506fa17443c08d630eea0f8c1ee859d115a1e9c48793050ea50bce2c4877f1055060608e81070f061dfc30683e907aa078c63a81811ab6056c1798e3f10571984197c6c10e790bce3bf87831aca0f741ea87210e524c320c0c11d020e1e0c30983e907c60cbc415878307aa183408e810707d2078c63a877f021604246aa8071030222746a784fb0b72198437d873e83030604179489d81ea37b2420c11d020e4c0a415c78307aa183408e810707d2078c63a81591a4a060430983e30c970bcc197c14f17510bce3c183d50c1a047408383e903c631d4572810b0212355403886fb0c51071e974870c83030f741ea866106c504763bf87831aca0df42e887811ac61dd41f183dd03021e74488811d038e198c713875719fe33b20e3c1271b6a071c3c1812707ba0f9c08e8297199a09d472441c78f0604740c0879d12221dfc6b2837d0ba21e046b187751c4e1d5c6808cec823b06043ce89110efe1e0c6b2837d0ba21e046b1877507c60f7408e86631c4e1d5c9718cec823b04740e381810f3a22743bf87831aca17440938ae50f02358c1f383dd05e60fcc6a786c90ace147407a8ba900520a4c10b42f3857a049c1f383dd065e0bcc6e0432f824e1e0c1f383dd00be34ca179c29319c9047608e83fa84ef198c30b83e707ba0134149849319ca0af208ec20703021e74488884110561dfc3c18d6506fa17440938ae50f02358c3ba83e707ba32443258cc719da1b2c1978e2701e61d4c1798663175204740068c87009209dc699c2931999321e390878307ba0f541b08d2506a638c208ec3e907c6184c08e814e8c97071c093878315ca1e046b1861707d20f9c643864b1c4636fc0ca802f1c72039467ac0491c79331e10381810f3a2444415877f0f0635941be85d1024e2b943ba8213199a09dc90886c70ea61d5c6728c11198e003429187210efe1e0c6b2860d07ba0f541af8d250e52356c2dc80eb1c3909de3bf87831aca0df4093861707d20f9c0728b5700b20aec13b4cc78efe1e0c6b2837d0ba2049c3ba86170c1a0f741ea80490096124c331868b0eaa19642dd8363262132461f383e307ba0f546fc41c783021e743bf87831aca1e046b18d330d9633b46488cf5024e1e0c30b83e707d203a45ab877f1aca17440f681810f3a1fd469987811ac61b2c6768c911d46016c60881c707e6353a648c783038e353c30b83e707d2049c0748b5711061dfc6b285d10c260f8c663815317520fcc15e805b09a2324423e4d338f0606043ce81c71a9e185c1f383e9024e03a45ab89110fea1dfc6b2837d0ba21dd430983e30eae34cc0a98ba901e633b466383f3057a016c648cce51ae6084c0088c90998f1e0c1f483e30c26054c5d480f319da185c1f3812701d22d5c69c8cfb198e084c02c8ccc9a671e0c30b83e707d2049c0748b570efe35942e881ed1d46016c60883f319eb34e43c1861707ce0fa409380e916ae184c1f181531aee004c5d441c78f0622743bf8d650ba21e046b186c90ace14743c1861307d20f8c07a81c6998f1e0c30b83e707d2049c0748b570c260f8c6b98013038f054c5d441818efe1e0c6b2837d03da049c3c08d630c2e0fa41f387e311f2331c6768181175215bc19a81450286003c07a80e91a9e2d5c0088013192234e40e382070426333402c82bb07e60af4268926e838f1dd41f383e307ba0c1413886c70c561c420c0c61307d20f8c0a788f9024e1e043c18d630eea185c1f483e7038e35542b0818116ae03a467a802319220ccc38741818f021e0c6b181c71aaa331c6768da71a660ccc0c08c909a671e0c6638ced038e355447c83e30f021e0c6b185610eea0f7417f86c70e1906061f483e30c26054c00787810f06358c2b088b90f861dfc6b285d103da2b943ba80291a72135430392b701a617846ad808518ea04640bc81810019071e3c188530efe35941be81ed0f02358c3ba8121024631d4038832907420f2c3c18cc719da20040f681270f02358c30b861307d20f9c1f181531a66369c5ab802301ca33d432580851c1636fc0ca81c69b4f049c3c182bf0576324492f8ccc9a671e0c012802916ae0afc6484cc790a620043f1877f0f0635941be81ed024e1e046b187750c2e0fa41f3832f19122ea466385f70ac215ac6aa8d39260604840918c7500e20e841e581cf010a03945ab8d330f06184c1f183b9057e031464881cf005231d409092469a671e0c3c08d63198e15ac69c85611aaa17dc3f18c8917520cbc42988010efe35941be81ed024e1dd46d38121024631d403883a10796073c15f80c7192200a46b94cf5804600946434cc78f021e0c6b1832f0efe359436587751ba5322619781ed0ade03cc0a141278efe1e0c6b287811ac601446998ba903de15bc19a812719da331c6448cc70f0633d463a8d33175207bc57283e907ba06b40aa804502ea399c0068d25121e05dc1cd87a71ab61ffc2ed81ca9ccf1dfc3c18d650f02358c0938ced0d960ddc5728775008a05d40068d2502ee356c2e187290ea5331e3bf87831aca1e046b1812719da1b2c67a8c751a662ea419a856f00a22b943ba810b0212355403886fb0e1a23e43ce87f52456307c7338045001a03bc3768cc6a45707bc2e880f31d45399e1f483dd03591e7e0ad92dc824f1e0c3c092d70c8a0f8c1ee82ff0f064b5c30b93170c26) (ReplayFast.packedGroup 6 0x1af43a040a787ba0fa40d7861707ce0f5405380af1a422a2c05880e502f22d2c62d815b1b56373c02c805b0186023c046879f182235e46898b2f05260a3433f82ad0cc63b2c25781270dc218a2058c0af1a420f741f481af014e013c309860d07c60f540598e3f065238d42c88e370162053c0f18e171742316c085854b1a310ca63c0877f096211b42398623081e09e61f986ea816702143bf8d2b06fa174469086c707fe04743ba860d07d20f540ad8c5b03c602c40598ec10ea6164c2c6890f1d761e9c258888b1a26132424d40b38b2a36ec0ca8e08816303b435f91c2815f38c474b83531cd9029e3bf8c23183a301c3948e96809f1b1c1f483e707ba0f5432581af009e012c053829306ba1e940c080b101662cbc0578279183a301c5e581631c6109e61ee83e705260f541ae87a503020ca4989827881671e0c14c869e81630f741ea835d00961e940c080850efe02c40598b2f0f42308c5e58c1d180e1ca40b18e3e83031dfc0c047a58efe18342dd85b70cb21b1439f47a187ba0f541ae8663065207b43bf87751a56348462d85d106fa1d5c2ed83a502b6246c0e684658f4a2022194cba71c6109e66908c5b02b638d471b85911c7d029e027804b010a0f741f4864b035e1b1c3c187810efe18341ea84650c461bac3ce86630d2219641f985bb06c6103c20880a7016202cc59782790f3e36d408e87810efe1dd430983e907c60ca40a9805916b22d6c5a68b010c5a15ac687479f8efe334461b8ccb0f3e32f2194c1ed023a0adc3c0877f0eea184c1f483e3001e00b40a7812300e20ca426b805901a6334466787c906fa494444e4329823a1e043bf877516b22d6c5a683290c5a15ac97b479d8096185c1f483e709261d4407480a7084e103a232c04b07ba0fa40d7861708ca124c3a880a7244111963c1877f0d15013e1ee83e90c9606bc30b83e701ca2d5c027875108be119491047518f061dfc15e869119ca210213cc11d0f021dfc3ba83e707c630846118b1d17ba301c5e58bdb03e2135c161866b07362f9c5e887511222245c3ce87a110a6238441683cb0d5609e419a862b0c5a081c5ba82710052302a3a8c77f18461dd430687570ea2170c39085bb18392f9e3178333175721d43554ba9823a1e04694862f19052e9e0af815918e52e36212840e96af192c1f383dd009e0a4c5a0c65b240d2cbe5f3877f19ba336496f8cd68c97185c1f483e707ba09dc02480e50362192c15e92c510830f9c1ee8dc105261fd63c58b1d00be2d023c5c05b00ba2f72325c3e9009a185c1f3804901ca09dc0aa80090f061e043bf8493024e195c34592d30dc219fc31441278c2e124c98983dd07d206c436387810efe184c30683e307aa1bcc6b583fb0dd6497c21384250d7a054c2da835f024e192c6b38d5116b2324c5d585d106fa15a407a801106620bca325c3e907c6184c0a9811d0efe1dd43fa856f066a192c5ad878b165d1fd608e877f0eea2e9c5c68bad0ace0ccc3c5c62f25ed192e08e877f174a323c6458c9519061ca407a8e14824f04743c08c2117a22c745d28b74823b1e0c1f483dd024e04740d88c1e830319643a1411d824e1e0c30b83e907ce0f8c1ee83d5023a041c32580e924ba2d5c5d48181057a016c6b981391b49071e3488ce51b8106063c087831ac60f9c1ea83dd07c60474083864b24ba2ea430b83e9024e03a45ab877f1aca06040e386c90d96353c67683f31a7233ec0098d7300b24b9c66641c783021e0c1f383d507ba0f8c08e81070c9649743c58ba88303185c09381810926198c3c087831ac60f9c1ea83dd07c60474083864b24ba2ea419a856f0efe35941be85d10eea1b1c0e3464b83021dfc3c18d6506fa174409387811ac61dd430b8841175215bc19a8c750d8e192c6088c910925192e0f6877f0f0635942e8837d0c961fd40d2812707ce0f7402f8ccd05261e0c3bf8d650ba20df44208ba90f02358c2b7833518ea1b1c3ba8c918cc6071e0e3875698eb1dfc3c18d650ba20df4007864b10822ea43c08d630ade0cd417980f3242233b23fac783001e21045d4877f1aca17441be864b0f02358c2b7833505e603cc67683e307ba4b8c3fa879d11f21e0c4208ba90f02358c2b783350eea1c3239dce3508ee36aa179c1ed05e5192e0c0811d020e1e0c309860d07d20f8c1ea815503c631d40ac815b1a4a356c2dd873b0c9520ae2b381ed066a03d4179c1471bca068a0c0cc9103021e0c1798d5b009a047466d87831055336e2d785b3020e1e0c57286130c1a0fa41f1922d029e31d45d48109021601c46aa85590df618a4213846107f132460c0878305e6356c2d9804d023a041c0938ae50c2e0fa41f383e307ba0f54074925d16ae2ea4648922d18ea042408580711aaa1bec314865b08ce11841498d4b01720af46728cc7811e3782648c78303020134415cae50019167e309860d081e1562179c78305e617546aa811d020e184c30685d71a960f541f485db18ea079c258855909de1dfc6b285d10302055421e85f9010a02ac5ab80b519b60ad441587a7115a167c390858901de01340c9818f07ba0d7a415c11d020e1dfc3c18d6506fa17440f683e707c60f741ea87c10fe6034c0d1800f027249745d442f38efe1e0c6b282f31a4a1ca441542f385e6321e1ee83d506bd2276194839f079520ae0c08155087a)))) (q (q (ReplayFast.packedGroup 6 0x33446a4821307e633bc6a986cd1c2520a6028811d0efe1e046b3859f0c5a34ec3178c9500522eb4413804f0efe0f8c1ee8e13060a37bc67782eb1bf9209e027877f07d20f8c1ee81b1060a1fee61180f319dd167e2cf84350ff5202607a85cb23f51fee2cf87eb023a1dfc3ba83e90c2e18341f387fb0d52135c26484cf16b635346a4930701c91fee2cf804f1d8a1fac007877f0f02359c1f183dd11ca23ac473885d104e1fec5d68029192a0ccc12582070fff382c18282f119dd1fee47f877f0f02359c3ba83350ade1c3a3f5c11d0efe0b041618c95004e2d6a2cfc00f0efe1e046b3811d0eea34ec269856b0b3e2eb420f8871118223a435491b5058632540118b5a8b3f167c083877f0f02359c69d856b023a134c00781ef066a05143f5885d10e6107a3c5ccef0d9a354a2cfc77f26062eb469d800f0efe1e046b3856b023a18b42698775066a31f4387458f91d2163646087c882df0b0c26b80d0809f013c31586c70efe1e046b387830eea0fa41ee858d02de167c0d88c230f162eb419a856f0e2223ec47e87c511c6163c97286448b1f07b4007862b023a1dfc3ba83e707ba2d6c01582c309ae4b64130858f01a91e2e0278cf70b19167e027858d0efe167c67b8bac8b3f01442c6800f009e18ac363877f0f02359c08e877503de0cd42b7871111f623f43e2859f25ea2d6a2cfc7810b1a013c0b78783004e19122c7c0590cc60a5c668458d8efe1e046b383e907c6184c0a98bad0ade0cd4363804f0c561dd4388890111821fa40f7858d020e05140b788fb11fa22ec47c89131106185c1f383dd2626167c1f98d490b1e06c40748c2316b63224008805b19de325492f81c68b1f0474267877f15da1dd41f4860d07ba01446f381ad1846173c303847b087a16dc6b0858b0b1e38da2cfc77f0eea1b1c027862b07d20f8c3098153175a1e046b3858d020e1e7c1ee8d5307fa03d461181ad036201bc2cf458d82de013c21293130b191c2e3c086fc8b1b184c306855902eb1e0435d86fc82df1e0402787830c85013e3bf87811ace2bb408e83e90c260f8c1ee804f035a06c4022816f02a62eb40ba8d3b0c5a382c6c981391c7a388a0bac77f0f02359c1f483e30c2605bc0a98bad0ade0cd41ee804f036201440d680450d8e2bb408e87750c2e10ec00681771ac21aec38686eb0dfa23e41f9840b122635246a68883099e170491e416f87ba0fa402781b1035a01140aa86c70efe1e046b38aed023a1dd4309860d07c6003c006817501de05bc0bb80eb1a5631dc6b0814f073607ac2ed8bad066a15bc38688f7123e1ffc40481cb1a76042c21388408a5f2e9464a40698efe1e046b3878b0239013e3bf87fb19de1b1c3c08d67023a1dd4989804f1a76134c316856b00d2003c20f8871118224043844069823a1dfc3c08d670c5a3af47058aed07d2185c309860d07ce0f8c0a98d93175a005c0098139192a2d6c711928f01d2039c41491d1090e03ac75b85b71c72164c6b0404fa6261dfc3fd8cef184607b436387811ace2bb408e877507d2185c309860d07c614bc0a9843b175a013c19a856f00a21c2c6a48829099e173c9478c950c5e2e947058d931d7a1c445ad813911f223ec0348e23122623f40068883117603ac23d86071c7210f42c685b71ac11c2e98987810efe18341f984871aa61bac07a86bd1c12385470285b50b223582297c77f0f02359c2978333066a32540148bac8a5f003c363877f0f02359c08e87750e162eb42b7852f0c5e32540138b5b0e1a047426b82c30efe1e046b3856f03da23ec48088fd11821f143f480d5028e016c07a8d4910a70fcc6a9452f8efe1e046b3870b175a15bc213800f262607b4363811d0eea184c3068e0b1d7a1c4407a88fb1202354c47e88c107e622ec3f48d49028a133c2e781070a5e21062ac8d568e17003c0f686c70efe1e046b3811d0eea00940148b5b192a0b0c26b862f0e161aec47d86eb11fa0fcc3e28d4900b60352404c4d30c5a15ac65947fb8f021dfc17192d28f4f06b43d0c04519bd1e2e9708d3a824f351c69d40a78ba23a8c3258756809f029c02781270b3f03ac2cf41c78f061dfc0e382bc8b3f003422ec3e307ba080c17d8d3e824f185c09393130f161e8403886bb1d92081431487810dfa1dfc37583f30b3e117432b84928f4704743bf866b00b2308a3c5c3e907c6184c0a783dd03621e0c3bf861707ce0af43488ce51c1e38946e0878b0f4603a46ca813916011e8e21383f8824f0fa41f1804f014e0f741f3828d0c26080c00680eb029e06c43d3880916ea07b43bf8bad0ba20df40aa82930cc61b1c3ba875712321e8c3fd81a501de185c09386bb001e18a4074867f1602016c15e47a7814e013c1ee83e7051a080c00680ef01d61e043bf8e1f0f4e3882404c13707ba0f9c146804f014e080c00680ef101204e4093c3dd07ce0a3410182930f021dfc35d86ed0dd618a492f85150cb6049c6c58d8f1b0e0fbc16e48098f021dfc6fe8e090f4f0fc435d82dd0a2a1baa3d0c30726291e7e0f783350ade050c97f87108c972464194c8c10ff505e635d8628824f109c01840a7a3ba029a059c0b3183a301c0b18bca81672e9c62d815b1a4102c66df8e39032a382a053c60d014e02c4053804f0f021dfc30686bd0e7e189433086eb0b6e140c00640b1a62616e2053c0a70efe) (q (ReplayFast.packedGroup 6 0x4a5a3f4c4e10c351aa63be86a88f9713a407247c98dd21d920d8c1f503611f1e16782928f4f0df43aa412382460cec05847a58c16124a3d1c5750bde136c30d479d8cae1a823c5c4cd08f91dd630392f1039d1c2e0f6836f02be068a348c5630216050a2cfc1f100b6173c0d343e983da0de402c81a684ef1de42e486cf0ead071617582f1204906b619a856f024f181c9768142816315e40a740698d821cfa027c127010a1dfc08e87830f021dd41f486170c260f9c1f183dd00d218ac05880430092012c0d78c2303da06b40748b5b0586135c0e2866325b223a446087c901a605bc02d8d49009e054c5d6801301ea214c69d41c58c2e0f9c1ee829309261d420d6c4350c85013e09380b1008636940278e130efe01241ee83e9035e308c3c08d670c2e184c1f383e301d2054c6bb8b5b175a0044009805b00b2325469d8d4919a20fcc92f878a81631dfc57680b10019060640f8224816302c4027877f0f02359c1f183dd1c2606b46a986cd030102c6034877f07d2184c1f183dd016210d40a98bad035a354c07a8c230f4606c20d6c04f0c26149c28284ff0e1502c60e28069824e0214027877f0f02359c08e86170c260f8c1ee80690162354c2b382770c5a18bc69d8c950876009c014800f0fd62d6c5d681f109ae034c19a87c711ce1f9c0a380f703030bfc67740b184ee02c40348127010a013c3bf87811ace2bb408e86170c2618b43178d3b192a10ec1f98027001e1fac6a4800d16b6133c0f880d30f962174461852709fe140c6ab8d610b824ada058c069024e02143bf87811ace04741f486170c260f740218049035e308c0f680b10c5a18bc69d8c950876009c00787eb00522d6c5d684d7066a15bc06987c711ce1f9c0a380f501e6209c6a98cef07e6084c3a840b18efe049c02183dd07d201240d780b1184501a603481270efe2bb41f483e707ba0f5421381ad23a20034024804b035e0d7469580af03020a4c3ce41818f4a06020d6c04f0efe0fa430983e307ba06b407580ef029e1a4417f85270b3e2eb20d6c04f0efe0fa430983e307ba054c34881ad05fe1fec5d64277809e3b143bf83e307ba382c17f8e9f05da33ba0cfc7830f024822093c19f0f4e10943d38127033e1dfc3c08d67023a0f9c1f182770c5e325421382708f4f049c3bf87811ace047469d862d038a09de0278ec51ca21dfc1f183dd0ffd071e199824a824f067c027877f15da0fa430b83e707c60f740938b5b01ce039421383f900ee0bfc10d4127833e049c213877f07ba0fa409381c70362308c007811d09ae03040cf83ff0f02359c57687750c260f8c69d802d005e18b42b5814f04c202c420e80eb10e20034460827711d24b620e3c00f023a135c16181f1033e0ffc3bf87811ace014406a87cb10ba21cc0e38d3b0c5a15ac20e41c7884e067a093c19f024e071c348c04f1c261dfc3c08d670c260f8c1ee82ff19de1b346a985270a5f1b0c8eb41c78efe01440e38d3b07d20f8c3098153175a03040cf87811ace04743d184250fd214ba0e3c77f07d20f8c3098153175a1e046b387a70239049e3bf83e907c6184c0a98bad040e04741ee81b11052308c07a80f31aa633bc0e3805900b633446a4821307e632547618126838f1dfc3c08d67023a0f8c1ea8d730f4e004469d8c9507e636bc0e3419f8efe0fa430b861307ce0f8c1ee819f01ce2d6c348815303622eb4611882901ea354c44583f31a92016c0e39287258a4a82445c6910efe185c1f383e9033e039c5ad87811ace047469d862d038a377c6c980c31b7d20a66d28d770186372a348c77f15da0fa430683d50d2220a463b4841890e011c03e46918efe1a44028861707ce0fa40cf80e716b61e046b3811d0c2618341f18153175a1e9c69d843b1082004464a87e91b963804046808f19ba353491484c10d2e37cc96692129083067c3bf861707ce0fa40738b5b0d22184c08e87811ace01441f18153175a1e9c69d843b0f0635dc3f486448f4f15bc26b82c303e218b400980d5083e1f2c42e88728d231dfc57687a7108231dc348800c90831dfc57683e90c1a0f54414c1e71bce07923d3c77f0f4e34ec30b83e707d2067c0738b5b009e1dfc57683e90c2618341f183dd02a606b45d68de701de05dc00985270ab235846c78d5309e2355a348c77f0c2e0f9c1f4819f01ce2d6c08e87830c1a011c036806f098233443488d491a9a19b466347a7833e184c30b87a30efe0f9c1f480e716b62bb430683e307ba0f540a98d77035a2eb40088de7192a079c6f4928718ee042493f8d048f47013c3bf8aed07d2184c1f183dd02a606b45d68045001a03bc0c682ff0b3f354c07b8cee833f1dfc3c08d6715da04741f486130c1a0f741ea800f0b3e18b43178d3b192a1fac0148027175a2d6c0f783350ade135c3d180d526121f243e587c711822174473885911861f9c0a2810703ce31dc0858d570ab2067c3d387e9809e1dfc1f183dd184603d40798d5319de0fcc18282130105067e3bf860d07aa0fa408381e718ee1dd41ee8d9f036207040e18c230796067c30347a38efe04743c08d670b3e18b469d862f192a009c5ad8029175a1fac00783e907ba014441487a30362308c02c80f319a2084c67747a380a2047426b877f0f02359c5d6856f066a07bc0278775028e1fa446088e90d4e4b4461187a300b6) (ReplayFast.packedGroup 6 0xfd26cac459248613da6c9c867080d363e32e92a284ab0a8412a822a9b1706240fa861a9b0f146427a4d798a2a13da6bbc33510b51d0e210840e8e831d0c31187409ae708dc1064d6b89b20fe26b3c3ef0f29359640383ca9ac7476422c4d61a4fa248a6adc88f116d356621284109aaf11d428a83fc9aab0fec2b9861a9aa7162427c4d5185d608426a7c2eb2371353620a8d4b8a2a0fea1adc407082a0d6c1fd4d498b12115a6a3c0d7005d350e20b84069a7f08c410b421584a20852647cc8f0c4134ee1fc83fd082a1454203921d09e934e609c81150fba4892699c7951a5720f48dc4d2583a202da1adc51509e90d661ac835a9a431af432e87469a330bdc12782189a2746e407b84f49a1f0bb48dc435b86b60faa686c39103613416150824d045534068dc86d5117620da67fc0c300c933f624c8b0099f70fec67bc415080d33ce26e82d5253133be121820c99db0c1c1174ce58a5212542094cdfa41a204a66ec2a90455331e1748cc699b714641768cd989ea334690091b8999f0a64666c6a30d39332606191db0f6e0192663d1b9198747c41084cb58cba2e9a659c3810525325645f8926906720cc3cc4c9387e20012648c2031bcd323e90684f497cf115420a8bd188ea0fe25d3c2032545247e213802c922711dc22a49078b2613e2482c499081123f63538dc5116d0b061608be691eb07b495948ef83da494a476c20123d1209e26a8826835b07bc0d640a783da029a16ec3f105b9239e0f6923691bb080490748098ad22022415c5cb1055236e8ff8bd091a701345d348298ad220a23cfc77b0f3d1a460f786908f17171c3c547a78ef21e9a468c77b1c4d23060f68ea2916b1e0495c48b3867249fa42ec78124c51c463bd87108e1f1dec38747098ef61c220d2c1ed0349068e0f681a2834307b40d041a783da069a3b8c7770ee11dae3bb876a8edb1ddc3b640cd83e20332067c1f1019d1c363bd870c841b07f4106440387da100a203c3ed080d083e0fe820e841707f410540d583e20352068c1f101a11a963be86a48d571df4355414783de051a0a0c1ef0281050e0f78142827f07bc09f414583de05123a9c7790ea51d5e3bc87568eab1de43aa445587de115222bc3ef08ad114e1f7845288a30fbc228445987de1162353c77d0d4d213642e884c8ffb21743fe48a9918222ca427c8c11151201e4608806800b213c002483f909e20fa3f0c84f0fc11f5e42787d68f73213c3dc47b3909e1eca3f8c8b50fe11f7e45a87de8fab22d43ea47b1916a1ec2447c8e7111d221e47388869067239c419482d91ce20b2452c8fd1149227e47e889e90db23f443648af922622ba441c913110521264898848915b247c45648cd91ba23ba3f7c8dd0fdd1f4e46e87d2918723d446d47b791ea1eda2b8c9070ae122f648388d28f57241c3d548bb920a23b245cc90511a1188646686208c0f230c30348b7917a181a455c8bb0c0d216645c860690af22dc3034571915615c21e5c85907951e6642b83ca800b1e6400244f587e213d227cc3f109f107260f581c8839707ac0e541cd83d60732069c1f101a5322e10091ec85bf080416f422583fe0892110c1ff0441088e0ff822288130fb420441cf83d6073a197c661065d207e269881e8fd717ac3f547c98efe1f223ffc1f90ffd1f2e0fc87ca816307dc058427786ee09da0b7c1f102dd1c2e2e2870a99131df496c4c8383fa4aea63ec33f24ad03a60fc80e881c707e407140e783f2039a072c1f901c906ae0fa81aa835f07d40d741e783e6079a0f1c1f303c5054e0fb8152829b07dc0a6414f83ee053a115c20504551da63bf87688e3f1e0438f422d840a08b2117c205045d085e1018216842b080c10a421b8406086a0f0c1f303c107960f981e48ecf1dfc3b347658efe1d923b1c77f0ec51d863bf87608ff707e43fd412383ee048a63bc38d24ed208647e882090b70f2c303928110b5214642883ca98eb0f2c42e885a986f074405c4c23897a104a610c04301ae01fa60fc0eb03a24b1a60ec6550ca245aa47dc04911f5304601f91fc83030fb40c04831923e20c2605d1c7101906060ff8180980f1bfc18e8d4297bb080490146fb825a1bec09740698efe01a25e5c20117950cbe3bf85b3065d2f463c086130c1a0f8c1ea831f0ab21c0a202d1cd08092f2e175820a975b1e0437f86fd060e14a45ab480b83fa202a3c6c03d0f19229e44788e7114d2e9e2d78472842307f4108490b91ba242a170c20105c121864838861174b0fb4202480b8422188496a880a97431e0408e8d5f0c5e323a472c60d0b7603bc2da407191ca238c0384b5b832a2ffa038c77f00e223943928cfc96b31e0c3bf811d1ab21c9468d4b5787da3a748dd4b4d87da487c8dd4b4b840247925a1c20123e92cbe14d8807118220d258ec0eb03a204d2580c3ed239d245e01380b89223206411248fb83a202fa467c8cf0c4123963bf807119e21c8c67948e38e5a1ca402748e18efe0af468687231a1121ce3918cba8e7710f439d859710e5227665a872d19851cee39d8e3a911732dc3928cc890e7371c23b8ece90e32d0c5a78099164d214e0ff92308f7f18848e484048f1b06d405180050f1a1efa414c1ed01ea0cc40a3482780260aec02c93088dbb1b74314481f8efa0b0431886aa8fff0b3c07247fb89d60b5c07347eb89b2))) (q (ReplayFast.packedGroup 6 0x301e3c086130c1a301a439c72100d21dfc1f383dd07aa11c4026804706c60a4c44588e310e5331608e8669009d32fe02580be990b01342d7847098b74a5c34d4bad98a2310c0868b7c95a31c8c62d4ab9808e121c23747bf80264c221a8c6c119d10b760ba862b0f063aac73c82dd16822eb45688e730f7e1a6432e8cbf08ea321474b86530efe1d2c6ec8499174a2ae41a84cbf8ca632fc6ec8861893221849644cbf8f061a6432e869f0532194c31582a9237e0f9c1f183dd07aa3a5c72f874b1192214c4618231237a385433a47bf9ce62b4473c8b410ca60b7475581750c56185c30684950982321423a920f00021efa642c04300d2185c30983e707ba0ff41fc843b01ae01fc03e828f0406063495f92aa95a32eb45a08e791d5605d4034861709262b4424a8e730ca632146da803b241d2b463c1869f0d320a6432e8ad1190b11dc6da4ad18c56185c3098ad10876194c642874b1d2d32161f383dd00d20a4c3c187810efe0f8c1ea8d45198a35043178bf508ba214c72f4bad85ba3a3a568c0690f061e043bf83e707ba34b46988d2f175a1b2c3178cbf15a2338a16ed31305b92eb63c1877f1a5a19ac6984ad1904632120bac7830c2e18340ba8ad10cba1a6c34c8299092a13049798e730d820f9c1f183dd07aa2eb472f417582ea3a5c32e9221097a2d041f383e307ba0f5473c924d1bb20fbc32982010c4200fc6b34ce98cba3ae43c1865d0d321e0c1f383d5097a339e32e82ad0d35307e25e840e97eb3a2472482751b692ea629383fa95a305d474b48d991ee1b4648e877089e709440184175882a1b4408e8b410ca22364391874b07f62fd47478ba90f062b448f9920b0a2a4c4c0ba852909e639fa5fac7210c1a16d49898e8e95c7072c232860691b31dfc3c186d115be2b8c20a8b410ca2231446c8bd10ce12b9e29484f88da31b440348e890c5a1d2c57387231d1e1c841ee83d506be1c843068d5f262616d2573c7210c1a0f741ea8e8f26260d7c2da8d288da339e43168721082a1e043bf860d07f61b442da8d5d0b2239fa368c5150efe1e04573865507de4c4c46288bb0da23a3a5a0c0691d11237611c822288bb094410b4069a3ae0a643c1877f07ce0f74034819f0cae1a2c3448491051a4b346938495240e39ca038c2f1041d01a67418b411cf2195c7368eb500d2117431591d70f061dfc9008071183e3a5c5d08229236647fc5fa868b24be237260fceb500d211743c187810efe1bfc361868b1d2e2e8463e88dd9d1e39fc3c0877f0b22237468e86cb1a3d01c690086571cda3ad4034845d0f061e043bf8e8f183e1bfc361868b1d2e238c0388e7f05b2237463e8ba091bb1e043bf8ce719d223746754c1f9cda195c75a8069015e48048eb83e707aa480c11488b3183e0ab2901ce6d0cae3ad4034920117423a5a900c6571cda3ad40348b410c1a16d436191ff1d7308143144eb584021e043bf83dd07aa0d341af835d0d821cf437e86ff0b1216c42948307240639fa736c3e707c60f741ea924c88bb195c35d845c85bb1e043bf86bb0dd6145473f82dd1cd93abe90082de9c3f3abc1114d278f0647223c7c3ef0f1d117622e8628991b08c470f4c818cae18a25d4c3f107de3ad49898eb8974332045d488e3174132063c187810efe323447187231a46349c3178c80991b1dfc5ac8d5f0c5e32343928c7e9abf1e043bf8d5d0e4a3472694c7811abe238c6944d37974a39ca5fac7830efe2fd269ac77f1a0e34dc3928d34a54347d435352978f060f9c1ea82ad096e1a62197c3dd07aa01a4197835ca50f1e0c2578698a503219c5d2527f9026083293bc03d0f2949be09281e2a4c7080c314525da59e216292bc2010c41494e2c884f8a4a307fc464523d89fa149a91bc45b0b6948c61878b4a99ff00dc67f4cc9806e3322916c91d2471480690084f691bb1c9446e521f841a484e4069211a38208928e5d1cb0449483e22a886190c221da904ce4903fa1efa903c3e707c60f741ea92291cbd47f63d98868a3eb371449251ed88760fe28f4c25104552e9e32c8ba6a3cb14a46c951dd8cb6011c244846ea3b30f9c1f183dd07aa397a8ebc783239f195c34d51c98cae1a628dac65b08dd40960f888b711564b2c3f280d30786051a767c38d05253b261da81e49d8b00a41a281529d87108c1fd4ec18d8a16c407785109d7b0b240744ced853233b23dcc7b910fd3aee96792949d6f064c0c74ea3860e08b274fc7b723b53a7604880d29ccf0ebc1ae4e51858a085a71fc5b101de36ba71ec3d907be0bfa71dc2cd052538e61bf835c9c6f078c05f4e35870e0b141f54dcb9b961cfa713c6bd0dd21d12700ce0105aa0fe4712c4e32531388e1f788529c4315fc0a74e1f85c608626d2c2250462369410c4e1789ca00ba70ac273042d33de8e38cf69c2713742074e0f84a608aa705d26b0ee1382667289069c0b14a42094e018d720b5416882169bfb1a7416b80ba84bf097c6f9c2f7043137be29484109bdb11d41fe4de98a5210226f0c43507f5377e28a85109ba7129c3a14dcf8e8e1cf41c287689b970e2c3b44429894e10a42074d4988ea35225f3c49917cd33ee285852919f52f9e5f38ba49b8f148c1fd4dc1847a08926dfc2391db5168e2d1861a9b77148c1fe4daf8d8a144a6d5c8670811369e189822c9b4b0b8c8dc4d9f882a) (q (ReplayFast.packedGroup 6 0x27c06080c31ef2020c03d8475000e011c8a7845510ee1eac3de801f014606cc70e4e97842e0e1c10c4e8f88aa453a56fce89050e2ab61c5821a954f08040ff822f226528a6129822c9097105420b840f229920b6416884a943b28a45538a1d0cd62ab2514ca290cda19a45174a29945219bc56f4e8983fa080487f47bb8dfe1c142bb871e813f000404f801d0f521eea741c4171cff04e400f4e798b063b12739c5eb0bde144a736c5ad1b5d397e2ba83649c971bdc3144e4988460af271ac3b3025638c62f881e69c5717cc3504e2390ce1ec45d2801d092a030405d4e1d840204dc09c812d20e5385612986489bf31f5c44d4dd9840239aa6dac40b0981360e0fc81f71b05362e71581951be1360e128802a9acf14c490c4d5586be061a6a0c38b0d021f241fe4d378d1634d61c587648c3b187c30e87889a4717c40f04d0b822e10243f0c7e110d1340e2b98cf38bde0af23dac69b0d4233cc115406580ca00743d587b499af16b42384cd58caa165c22c4ccb87de477a662c1ff061e472a65ec04301ae308403e8cbb871a4aaa65cc699015a1a6a643c6f724a931ee076854f0d86143a42ec34710b9316e1cb832325292fd693c827a96b3174402f866f034a192c3aa4b41823e053a471c0bd017617c409583b30092078a445c485236921ce1c786870ecd1fa62c2834902a51e8e16b80e88f0715d42c181308f0316140a7477f8ece197495187688c3733e40a946178aae104a309c5850e3d168e2d686c508e2001c288450589220fe222fc6ad0d310fae040807d059e039a1f3c6ad0d19013e0278e3487bb013c6aa43d5809e362a1b3c04f0b450d66027835886cb013c3f4432f809e1e8a181c04f253d0c060279288857b013c30d411d809e0faa057c365079a0d9a034c30307ae0c02027c0af009e1984197404f815e3a5c5ac8623250e488424a804f11c639cc3618e7f24322d643618e7f0c4602bc9438e730f061a6c94b85290a6231ec70e404f87ba0f541af8e971682013c08e80af16b2188c3c1922100d21dfc1f383dd1a461c8c68d845b1a1619bc65c82bd051d013e0348e89009e392c22f8b590c4602bc94383ed1ce5117e74b86510f061e0422f8643082a231c8e380af16b2188c9108495250e34da22fc04f015e2d643119221092a4a1c74b8069168219447418e491ce607f41f688c7118a471c8f78ba5082a18c41fc848717ea0832027c0691d12013c13980af16b2188c3c1869b252e4b3491092870c4e185c309845d043610ec1fc83fb08be1b8400685050a4d013e0278e9716b2188c05780690efe0f9c1ee83d511160af42c48873090e0a4c1af8cba986b01dc017488b809e3a5c39182bd815e2d6431187830d364a5c96692871d2e185c30982bd07f20ff4439843b0a02094410c86e10a4d0af60578b590c46488425b92871d2e01a43bf83e707ba0f543f5848705260d7c445404f815e01a41f383dd07aa013c15e866b090e0a4c1af8cbc986334f46384c0582b63012613c0370f29301e66a8cd70e46334a5accb59015e1e0c314820518b52e8641f82de96b3197c0574ad5892a2e92488c251045923fe118821891cb179c1d4876e91c30ea43b848db8fba044244ec3070a52336a1a8cc0f18c60564684417581de16c40c440af82ea0d440574751976230d40af8c308e7713ec2db46f38c4a189c39e81830e7d183606b802c82eb05d474b452f834a067e0b792cb0ff105d6057819f02e90af666282bc87c7371447f42dd83fe244212bc23d044505d6057852f1d0601a474481750e4218342da8e790caa02bc3c0877f1cfe16446438ba116b234d412b874b0cd219ac74788e1084e0fcc379928f1116332a12bc0af1cf21dfc56a82dd0a2a37b41f788c910f247cc905825708a10d8e0c987cd02050b761f788ca84af12545738412815f0b7474180af1cf21e0c3c0864504620d8c14c8257092a1a643278e2286c71e0c12b84950d3d095e73c83630e760f8c12b87830f02190c20a80691ce63a2474b8e31174a194c02085971ac51cee057821d0f06185c30683e707aa1304156869e8b1f1aa42c780d287c70b7474183e7015e08743c1878107c61914321843504cd0d8e05782dd0f06488c32e869b0532125474192291ce5095e10180af043a33d446d40af8c2e18341f383e307ba0f5468184c1015e19749798e5e815f3a5c05788e50f061e0461386430c8a185c3068d03098201a41f383dd23b208149668d41051e474495e80690c2e124c3908e790efe18341ee83d506c616ec0d78751113a1cec44540af87ce0f8c1ee83d51cbe185c3068d0309824bcc32e82a9045e188c6138257015d239661386170c1a340c2608d6723b2095c97982a90c46197411780af9d2e0c746c18c8711ca002c73c861307ce0f8c1ee83d51c3a491c60392bf1c6202bc6fc859702722e7a6b3cc270c2e183468184c107ce0f8c1ee83d51cbe01a410292cd23a22fd2681c2dd1d060f9c1f183dd07aa397c3c187810c86105473c83ef259a1a7c91082a90c9e39cc6ec8499241131ee3c08d02984f0b747414b87984e31ec0858b869abf0c3c8dc4d5d882a2e926a2c049186d35068e892e49a7b347c0ac8c1a9a63116443b8d2f8f7a027a470c77f057a34f439288e09a5b010422c4d29a38a1142693d27d115533ae8f98ce9a3c646e2671c6310419) (ReplayFast.packedGroup 6 0x49360fc81f3017149160fc81f3096312c405c523d882a00b2911d22303f207d473e85af1c5e00e44208db2a45339dc01f8dd6a3cf0ba48f3522383e607d41ed83d3006a488473e8d5581de05d46aa52219cee01047174d298e261bb2001cdb3007639da000c0010006195469452098fca2fba903c5e707520732901c37d0ea548063898648a3ff00446c051e987320f2a8efc79305c146ce0fc81f7046200440198d6e9d8b02346ce4e8f89be3b12498c33f12613a26311838707161a3a728c28904351cee2f4873a852b165427c429185220f6414a4e13866e0862548c031005615d427482bc951b0b0c26b86a8938302341d281ce8f930ce4163822904dd1ed619a870c8dc349141d781e50a9217b428944f38b2a13da14fc57b0ae61042142c2870502047213fc27f050a0472032d1b300ca08ac7448e51053d11562118410842b0e2c3e44065842a1154032869f0972376425e84af094e3654180841080cb46cc153806488ab46cc10a8e8909e6093412984550c3f1ae4709929888ab080474491b309e60944797821508aa1a8c118825322a618dc46a87b1003a030443e865724c6187c207841308461b847bc80c31f7a0aa447188768dc30a24248821b07fa1b8491e461f842a376424a84af097a12e430f830107f113ce8d9822b05960a7e8d9822b045a0ec474482011d2e2a3410c42159d1246cc3da84f3042a0a948f44215842a3a243da91b304a22704548822c842b3a248d987b509e63a3c10a829f23d1085674491b30f6a09442798215054a08aa10ace8923661ed412884f30402493410a829301ae46d40154e8f9d1246cc4e087b49c47139c50cc4e307f101968d98a1904520192700c66124b1187e00082010c3e11d42428e8e95233a241008a19042e08641408a8d866e493250cd1b31d120804126824f24991ed61008f2f236613cc8a68e89055208ac707823122a6105c50c88d50c6e1a8c3da91cf22a91ed674491b309e60aa470786630f6a08048a68e89236613cc1548e0f22a6105c0fd80010c3e197432f9159229e380424a8ba510c621e45488cd508b2003485f8591151938068d984f315330aa434f4a918002080430f8049008642fc7bc859708ee115a546c0ef22a128667448201229a46cc27982a91c1e454c20b822b0462000430f886710fa388c5d2804b0092010c24a914f217e3de43ce91551c0211dc34e84570cba165c8ac494b8cbe12dc23744f3a3663a246ec84f31277094422e91e9045a0864153894a89e73a2427982011f7a45348d98dd91e5e24ec10b821b049a094c8a9841714322a348a7865f008e121c5148ab8951b0b8c100861f093221845d2847510be020c1fe87cd032614540819014943308047de87fb01ce13a427284df15222a645468a19093219b48a791dd22a924ee10091b31d120a1413f893b249a47661538319045d475e3d4801ca39714c427a493b9d1246cc127893b043113ce74491b309e6086474b893b1a0a08048d9924d054e08aa49dd1b312630cdc11644f3840245347de8f791d1246cc6ec84f3239624c420a8f2f0186000430f8231049a093c129801d22a61eb43d887a910f2235442f8637174a2f9c3518495229e197c34e82a71275472e68280e289e7094422e91e91a0a086415384f3009d2a4627484df15214716118801ca37f13a407351bd862e08ba70ac22d0762252e19b804e926346cc744820112623cbc128802e926346cc7448201001e030c4a5841722a6094c70a87e9126113ce27991b5867608b2279c02b0f9613ca49dc22900ca0472488c4df01d1085610a8337122124c606189311296005c49d51b3840207fc8994ec5859202b40724eb98b023ad62be83fa9d571d043a386bd0ed1397e34c86a105964a6270ec5e9154e0af26cac32f0bde0f7256fc573057928a61fe847107f215ec2f584db05792876207841312d717a472f495f8be23b224abc74b0dad24fe2c88d94909749743a940a38b2213da04fc21b067e085a032c09f092a0f64744820103fe44cc4e08f2f1d563ef456f9155014609cc1c782851ef2038c061895f109608b44a580010462094c03286b90cd2255a425c2011d1207fc89989c11e5e1054207914d082e454c1298e968147080474481ff22662704797809f092a28a48a9884b04023a240ff913313823cbc7558fbd15be455475a901507120e2c5149153013e12541eb83d91bb2028c74b8231127e0304047807b0106001c023914f09324534207841309c215d40a982bd0be238744b5493f84023cbc00e87b111aa18dc3518a1d091a039c49f866b12bd028e10091551f7a3cbc7bc80e30186028c49f894b0cd61ae44ab4eb584363a2256fcadf013e08047558fbd0cae3a240ff9133050e28a44e084950d161a3c3518eb5229a1264242914e9d6b08040ff913322a63cbc207822d082a08c431b88d509221ec47bc80c300393aae10081ff10ee44ca553c575145f15cc1fd49c184a23a5a43bc2a9045d028e51789c100b2257a04fc20103fe44cc11682011d121154553809f1ef20a14051409f84023a240ff913304a23cbc118829905523ef4061809e814711541008e8904360e24051901488ab08040ff91331d12094c8a982511e5e376420a8417229a103c20883f907f6136468140a384023a240ff913304a23cbc11880010c3e08bc14c82a91f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x30ec38681f7173e07d45ff81f9169207cc6298c070c2a0f840f483db07ca0f2c94a8bef0b1a4bec61692cf1042341c6338c7f002220a468a8c190ed21c7c69e862b0c7617443d3824b1a36081c26b866b01aa32dc028829698cf0edc7638c3b0e1a07e45a48c07263e319c26b8d1a9d8f07cc62981f518df0ea40594c3b83ea0edc5ff81f318a60f6c1ba837d19c230ec69e4c6783ee2e7c0fa8bff03f22d240f98c530c2a07a41e5929525f64b3c6168d0710ba306468a85cb0ad203d442d81b9028530b697d858d0ada366a60cc6c70dc634f42e887528e1b07e45a482bf058631fc98f8d1a876f301c0fc81f303d207d4693870d02b20dbc59583b70bee18042b4856d0ade31a462e8c6f0d2602cc450890318ea0afc1618c2d1b9231b2481c61503e60cc41968c2d18821b9c42e48a192521dc2349c1f303ea22821dbc1f30e1a056460381f5076e30b40598d27066207e40f9815916560afc008836f03d21ddc1ce890318ea0f2c0ca89290b1a03542fc8770876f07cc386815903f22cac6938c0703d207d41ed8c190d260edc1938335065a31146378c41263e31b426b80b30df231ac2ef8771124e22fc9908c3b8dca1da24f0cdc515191a4e0f981f50d2622861ce80b28d271c340ac8c1903f207cc5958c0703d207d41ed88a1056a0b0c61d8c6d0d26372434a8c5d18ce02cc75584d50bc61d9c3b89321192922863868159183207e40f98b2b06de349c603861503d231d45f783cb12361f942c68d9b18ba278462088a118de217436386e526421d4c63848a18e1a05640f989e11882349c0fc8b2b03d230641b78bef0fca0f2c2c68d9b18ba37246368c751142246c1ed8ec70ed21b1c3748c690b9614724f0c1e90e1a056460c836f17de1f9469380f313c2051a28ec0f50a393b1e386836f02b2301c0f981f507b60f949908c710f4e1d4c365866b1882208c3a84dc98c320f9431f92989b37004c26a8147032a035260cc1f30efa1dec636931f18dd27860f9870d02b2277c1ed89e10ef21dfc63849e18e1a07cc0ac89e11bb2349c0fc8b2b02ba001444d801318ba03cc1b781e903ea31d45f783cb11421f9419481430b3e0d4460c8c1b87e631a260cc59f1bb207e40f986190b960fa40d380511992124c6e4804b0962146c6ff853109f1240e00882bf2412051a386c1f50e1a306c0fa83db0ece1da44dd8d8e8e1b07cc0fa8bc30736349c3a483711b36306419a856f0e8207d460381f30e1a18ac38788f7123a1db4059470d980e3b343bc81f503f22c640f981e90c320f9494c8ec7182e0b0c316866918ea30241a889030e1a0fcc60a4d9b86e21de43a481f303ea2f0c1cd81f91632349c603861507c207a430c83e50e8202cc6cd92990e3e305c36382c30eda248449492cf18ea1d4c19685c917da1b9c60a4d9b980e07d40fc8b192666366c0098011181219045e75333886a07e40fb802ca66300cc0088d9aa65f22ac996c8a50a694cae0fc81f3164a0b0c62a532983e607d462b815b180530160f981f518094c9e0f981f503ee2d940ad8b7ca64b05bc0ca8142a64730640ac8c6ea64305642e88c709a4f07cc0fa81f7170205645b74d178ef60cd42b78d270e1d301e1ed87210ece07e40f981e903ea18641f281f701661ddc98b931518a62d2468f8bff173e179c2e88d1705860afc15a8d1b18fe301c94c863d0c7e1a5468e8d071a2215bc00984d5011e22dc81292cb032a033a68bc1f517fe0f6c39087671a3e17441be81f318a6179c1d4877703d249b40f98c530bce0ea40fb8b9f03f22d243bb861503d20cc41938335065a31fc6788d1d19c24c7c68d84d726424bd437c8d152472345c2ae8c94a64318ac32086a91a0e23a42b688bea63f18641f2931d8c7a4a6298dd2cb0f314c6608483271aca073a98bc1f303ea1cb43928c30a62b07cc0fa8723180b301462c5313a5d221a45d253118f2213da987c1ed03e207ac581802517714c362f48558a60f1fb40b34e63868236462bf81529afb398c6c882391af9398e11b82431cc51c362b386c90e194c1609593038be2078a980c55f0bba181a97bc07903614bd61a186e70e3d4bce16780e8a5e300f400245258a4a0af2976c48508e14ba60ff8004a5cb0c7443b52e38822136c209466783fa320c17886210cce1b5a970c38705f54b7e1c782c505194b7636086590e8d49a614a859524d14b6623884d908e535061448e5109221a346a0868ea5af057c16f52d5884e1042969c87f08b14b461488a1ea59b25ac1fd52c981de234c2d792c58c46144a6e7c48708d911a63308dce88cf119c22d84691451340e26c86c51b5e340c28852bd8a3e0fea95dc54b08254ae629e850ca567197c239528f8fa62042944c88b0bd611c2465c3f11195488e2c4860f244613bc94485b7251e000c01a81f503f201ec03e849108ea07cc1ed83e5051e080c67a8e771d0e386c32980b9092a114443d920b09f214c425e8e70a51f48a4944d2230b124a3c24a845b25124acc28a84f71126471c95bcd5d07f14ace947845b07f94a7e13a820ca5134a249438035248a39c26e6c1f303ee155c0974da99b9a00dc01e8da89b9b367401c8dcca52f0d3416f528fa51200d40fc81f301724a1e9438db2a51307e40fa8840a50f00dc6eb527983e607dc075831d0259336e298830f19b5497e20a82310c91) (q (ReplayFast.packedGroup 6 0x16c0fb8b9f07c20f6c3fc922b19c20c141448db2837f17443bc81f9169207dc5cf81f318a606e40ce86630c2a0f840f481f5037e135c5fd871f1d8e18ac64488e911d637142c68c4f18fe217468380b30ada179c45b419b82ae07e45a481f7173e067434186871a36342402d85cf03361fe40d3820b01e63382105c3e107b60bfa0cdc1f91692135c161819d0cc6065e6e286a682af06e40f98c5302ae07e45a481f7173e06741df83c106f2066c1ba819706fa32dc6708d1f0d06346c33e8011041631fc3638c7c8cfb07e45a484d703ee2e7c0ce86630c2a0354984858d0ad215bc4748d1517f61aac31592f4841732dc0ce867d19c207e45a481f7173e29fc5408dd9002231fc3ca82131026082c31486df1ca92eae16184d71755334e0fa81f916322ffc0dc819d05760b0c5ec8683182d31ce0f981b9033a3144633815b18db27446214c6798a206740fa8c59935a310a628c19d037207cc0fa815f02c626846214c1783e607d460b815918d9313e008833101aa066c63a4c438cae05e25fdc1b917f63472618c1b903e607d46184c3b873a1dc260cd1f90f9a1e12603c15917d92fee0f981f526452fc60dc81f303ea33c4621815b17e11e5e175879709e92f7e45d86d69767011c2384b47909a246a568c6570d5a1a6a47ec6c30a96144a473c4b7256520a60fc81f3001202e2412c2c30d4d192e32581a48eff0b0c26b88fc8ed715bc6bb47538cb6011c24484708e9f098410b451d8e26190a000c0010f1d0dde19a856f25690a5e14b87290e4a31ca14bcad118a506e60f981f5031638ba0cec1f303ea062c717861507c207e40f981e903ea0f6c0fb8c07033a0a5c0b1815f16ba2c0c0dc8bc50efa0b0c26b837701662f7c1ce87670ee22f244908925123a170c1b892cf1b8a215c3a986a90ade1b1c315871f178d0ede1f98bb886ef06740e3c1f303ea23020dcc19d03e607d4460819d052e058c0af83b706ee07cc0fa89a10c320f9494c81b917920dc42e187790c5607e458181f716ba301c0f488bf11562464412886d0ea6071c5dc8013083d071e36381f303ea268430c83e5253206e45e4862b03f22c0c0fb8b5d07c20f6c28e8dc9178e2ebc3658011057e071c5a38bb4876f07cc0fb81f516ba15b42b78bb90a3a2f1a1bbc29703e606740b1815f03ea26840dc8bc906e21de40fc8b0303ee2d7460381e90bf2132c26a8bbd17721a5428e80b317662f1c1ce82b5066a382a14bc19d180e07e40f981e903ea0f6c99383b7176e2c944e88829052e4ca419a83770bf2135c2658c55189a1a543bf80b3187230141d382b506fa382a1bbc19d264e0a5c994856f03d207cc0fa83b7176e171441480b30bb222fc4938c070ed50a5e41481f3076e06740fa874f06ee0a5c460c5d901650dde0f983b703ea2edc0ce93270c2a0f842b485630ada313c6288c490166147499588c117f61c7c97a86f90dc630f46218c0506ee03cc19683a311cd2fee28e932b03e631543a781f9164a18ac3208c29002203542c688e90d5123060f981f9164a07d45db805b07e6312a28ec61907ca14723a7c1f303f22c9430c83e509ae135462a8c490a3b18ec94c4297833a07cc0fa83b7176e17140fc8b25264e07a430c83e5117e21643038919104a48d493a8c6525b60a5c62a9299263e18ec6148c49057e0cc46cd4297833a07cc0fa83b7176e17140fc8b25264e301c30a83e107b61a8c161851d0d8e1da438f8c050c561e9c334866b18961d443a78c4f052e30f41968d9b07e6312214bc1f303f22c941f083db052e014406a8011060a084c614429787b60f9414b821307e6191a3a7c1f303f22c940fa8bb707b60f9407a86cf118230f40288297040e084c61480110662092a28ec1f303ea2edc1ed920318b21da4371851d189d1c364808710876f07e40fa819d02b62c3c3868c0109ae0b0c0f980b30eee0edc2ed9327180e18541f081e907b61dc449289271b8a1aa43158bdf0ece30142e188bf0ade4ca43a7871e97bf0f6c32e8eaa8e9f1b1c49092cf124e07a40fa85c30ea622fc1bb856917d21b9c5fe470d83e607d40598777076e07e40ce815b161e26b42ed9327180e18641f281f7253218ac0dc8771180a1d0449189271252170c766927d0e1a4ca498f863b26622f32386c1f903ea2c3c0f483350ade1c4445f874f099631d45fd82b50d2a2f7a1dbc1f503e631ba0cec1f303ea0edc6298c6f03ea0edc5ff81f318a629fc0ce8d1b037234f41be85d103ee2e7c3868d1d0ade0cd441481f91692301c0f480b30bce1dc44938929117e31d426582b51097344434a8cd29047179c47041b987b61dfa0cec1f7076e2e7c3868d1d0ade0cd441481f517fe07e45a481f318a607a41ed83e50586135c763819906ea0de40cb819b19c232dc9848011104631fa0ccc1b909ae0b0c42d83cb033206742c692fb02de06d40a141b9858606e20dfc2c30ade0cd41be884b037306fc0de81b90796163497d932490970df42e884d7058615bc19a885b0c0e06ec0db8c6502de06540d6470d90520edc0fb8b9f03ea2ffc0fc8b4903e6314c603861503d20f6c61d870d06620cb463f8ce1263e346c05984d70bce212c3b4885d1a7a341c2e8856d11c9212e0fb8b9f03ea2ffc0f98c5303d21b1c37386e51a2a34f42e58569109520a60f981f50eee02ca386c3b71d8e) (ReplayFast.packedGroup 6 0xf6c0da81bb0d5a30043be8c89175623a447592fb0c9a04fc125820705de0c145f443c18aae10421dfc1f903ea2c3c5e68011057e0f8430a871f0c561f142c6886d11d21aac600863b17ee0d462b6841e838f0f8430a80c718ce1c7c31581b9033a07cc0fa8163038e0d443568bc486a307cc0fa81b9018e058c0fc8b03033a198c64488df123a02cc105c72d1875055e0dc80c703320f8430a8c670e3e18ac0ce866302ae21741a881f903ea4c9c5878c0104162fda1a8c3e10c2a031c633871f0c5606e40ce866303f207cc0fa81f702c62c0c5ae8bc51772082e26b8c890ada004c5cd41c7818e071c0dc419983e607d49948163178d055e063861507c207d40ab8c0318ce22d20abc0c7037218541f081f303ea058c5e38c511169031e0dc819d0c2a0f840fc81f502ae26ec5ff8b1903320afc1618bcf182e031c5fd8c431169031e0ce8157033206e40fa8bff03f22c641618c17018e0afc5e782b517ca0f0c0f98bc303ee2dbc1e9856f04160514083810911662fca105c1570332334c61881f503f22c6415d8bd9033a06e45ff82c3182e1a1460785cd0782198c3f192cf077e1d520dec1b5037a4bbc0a240c783ea07e458c82bf179e0ad45f282bb17b207dc5b783e107ca003c00980c9018e302431f827104de0a241548d9c837f15bc19a8854833306640df92dd033906fe0fa8157137606741ed8c430ec906660df81f502ae2ffc0dc81f317860e6c0fc8b19186206642fa85cd0b920d4460a820b016618041e280d30da21f021e2c1f703ea2dbc0fc83c5163118060ab81f503e62f0c0fc8b19011e304c0468be5037202cc0cc820b037e2ffc0ce86630d2a208c9508c16878b004c1f98c08841730c40fa8157137606743a6865702f23a320ccc1f502ae2ffc61881f30372066410543bf83e607d40dc8c3102ae06645ff420b83ea055c5ff837103e62f0c1cd81b9033a198c3aa890f123a02cc2f38770837f07d40ab8bff03e62f0c1cd81f716de07e458c89bb0372067433181e90c0617fc26884d706a2305c34286790d0230c45ed81bf0eaa246c63a8327066a2fcc7258bfa837f06e40f981f503331c9405941578372055c0df820b0d26066213ec4d71049082e0fc81f30372055c0ac8b2b033a07d43be8779182e31c4340868318c6020c02d8d68837f07e40f981b902ae056459582c3182e06740fa82bb0ea21a0c6188741052e3a4a0ccc1f30372055c0ac836f1a4e07a40fa83db033217dc2b4856f0ada31a45fd8c5d120602cc63a88a10e424c5c3718764833307cc0dc815702b2349c0ce866303ea06641938335065a31145fd8c41016606fc6189321262e1e9c487891d0ee2177c37c8c6a837f06741ed86e503374b743b2419983f207cc0dc815702b22cac1b78d2703d207d43cc8c75252a0f2c4438dc5123630b462e81990336216c2e785cb18360d420cdc1b902ae05640f9836f033a198c2fa86a7182e066c61882970ea9066e0fc81f30372055c0ac8b2b033a198c0fa86830d021d44631805908f906660fc81f30372055c0ac8b2b06de067433181f509a2135c1a88c170d0a1d4402c8bf482af06741df81f7173e0f145fd856f0ef606fc0ab81f9169207cc62981b903d207d40cd8d1b18de06620cdc1f318a606e40fa8c6f078a2fec3bd81bf04fa055c0fc8b49033a198c0f481f5033631d4105891b196e01646e180830d0230c42e88756833707dc5cf83c517f615bc3bd827d02ae07e45a481f318a606e40ce866303d207d415d8cb703361a146188d09016617443ab84d10bce49721e2c1bf04fa055c0fc8b4903ee2e7c0dc819d0cc618541f081e91d8e0f146b6871f0c562eac68d88b50c7631fc01980111b2d0f160ce83bf94fe310a0dfc27d02ae07e45a481f7173e07cc62981b9033a198c0f481f5078a0cd41968bfb19c202cc2f381bf0dca1b9c6188d150ba215a407a8757014e246402c805b117e32dc1a884d70d0a346a0dfc1f7173e0cd45fd832717e20cc463f83c314fe067430a83e107b622d46438d1b0eca06fc618427d83ee2e7c53f819d07b61b1c13e8d1f0eca0efc193833517e2321c5fd43bf833a0f6c363827d1a3e1d9432c81f7173e29fc30a83bf01ea345429383e98d8a18a21dfc1f916920efc65b82bb02ae06e40f4867d0c0217f41f483291d8e0f2a33ec1f916920efc65b81f7173e06e40f981f5104e341c33e85cf0b960d441f98d148cfb07e45a481f7173e0efc65b88271a0e016415d86c702ae07cc62981b90c2a07a41f491fb0fee0ca400887e518fe050c42e81b717f61dec1e5427d8dbe2fec3648d150d9633840fb8b9f066a19f40fc8b49077e32dc02c82bb0d8e055c0dc819d0cc60f841ed8305040e0fcc13e8d07185a20ba36fc6c703f22d241df8cb7057606fc68d877902ae07dc5cf81b90c2a0f840f4871f1d8e22d431d8c7f1a0e0cc461683ca8cfb1b1c0fc8b49077e32dc15d81bf1a3601640fb8b9f0c2a0f840fa8d09010619f45fd871f116a18ec8d98c7e8cfb07e45a484d1077e32dc02c82bb0d8e0f841ed86cb19c20c141039272877f1b1c0fc8b490c2a0f841ed819b1862082c15f82c318fe346c45a8bfb0d964b9c670420b833630c40fc8b4903e6314c0ce81bf1a361a1468484d100b6082c96580d1011a023c425420b83f22d240ce819b186206fc68d86851a12))) (q (ReplayFast.packedGroup 6 0x30ee1c192aa987311cc96c8cf29863492c1ae83ad045d30b62f681e098530cec0a74c1b80fa0e3403f4c178592039a604cc091f3a0ba47e84c13841e0a2e674881085070a2c141811c981f205441f8bfe98130bac1788f96980b0bac5ff4c038b26115a600c813107a2ffe10782311d4646e25fec53908212fee409820e97f31c1c36a4bf797ea226c4834bf5808200125f9c4af08252fc62c48bb2943b12bc2398a1d08dd2f9e02384a3090611ba5f2c7a910be101a5edc409092a354c2394bd9a3de20dc6454bd590fe115a5e7c2eb1abd2f36175820e97932f1436b4bc78fc6233a223c6551f951116222844726212f164668810977f2efc32a86511fb12efe7ed86531fbd2ee62c8865511952ede3838700975b0c1c3824bab8a622e7e1a9859517b92e6e2dc80b296fb0d4c2ca8eae96b33f2c3288fc6881b15e42064b4985960ab25a0c6090b712c9644d84f2963312bc95d4b0f84e60202514c03f17cd1dae0f7876a923307bc98c490f840233aa481c3f1191d06fe0f781be91cb07c45d5437783de0dda44bc201112d234601f8cfc8c3715fc30d48c183d623921eac04507a90b063bd82c083330e5c0cc48b583de345a459c4c72601228610092f090bb0dac62d485588423922425ca2908dd20be0fe8794904f15b441341ad8ef606b2053c37d014d209626c81c68fc70fb497447b58672384a3d3c48525111e8e10192d08c3b00dc30e47998cba49623c0c37b16b1031e2b780c68eff1744901426d8cb64bb2135c26d07be09aa3abc65d0d311d4621892bc8e9b15bc3da44b1809612c23a0c0ed23851bd60238dce8dbf0cec5a0445f8cae117a368c66119ad1a4e0208cd48b4719842d1467f8d821c1233ec5d10f4d19e61d888b28c270ecc9824603871a4bda300c57d25e91726025924489a3160442e43c58692184a1dfc4eb0f450ede1a4878086a3003401680eb060b0d140a742ef89be039214bc38f0ecd092e3568644838f136c1fc41bd87a20f7c18f41bb8a32232a0dcc31d045d06de2b5862d0e1d067616282ac83370a2410b419986d60c8c3cc4197858e0ec411482ac82af0f7c1ec82fa818f0cd438740b383e607d40dc80b302ae06e4063819702be07cc0fb81f502c62d7419a856f03f22c0c3bd819d0cc607a439685d9073a06645e485c306e21d5448c891b117e31d426884d705762eec5e286850ea106660cb839d018e055c0dc815f03e607dc0fa816316ba0cd40fc8b030ef6067433181e9033217042df8bbb177e1a043438bc50ea20db45d5862d076d06660ce81b9018e065c0af816303320e742ec872d02ae07cc0fb81f516ba15bc3bd81e90edd06660fa81f903e62c0c26884d717761a045e24197818e06e40cc815b03e606746368196833307d40ce8c59032f07d406381b90336056c99381990b8216fc5fe81bd033a06e406381990336056c0fa85c117f216fc5fe81f9161e06dc60084d70586055c99383350ade198c0dd81b5028a065c3f341bd83ea06f45fc41bb83f207d458784d70586034c2c688e9191218b40dd41bd83f207d4587801303770fcc5fb419983f207d406381b90336056c58781b71802176c0ab93270ade1dec0cc819c836f07d406381b90336056c2ed8157264e15bc3bd819d0cc607cc0f4824b036e2f340dd88b7117e221c48c82ef17aa071c5fc8681037a0a5c60242ef849607d433183e107b61a0c60288d125ce2fa20e3c1f903ea2c3c02e847c837b092c33181f50d0a1a045ed8755180906ee06381b90336056c0fa81f9161e055c99383350ef606740f984d117f21a145ea82bb01660ea40dd81c6836f06740dc80c702b6092c0fc81f5161e176c0ab9327066a15bc3bd81f303d206f42688bf90d0230140db82978e4602ca0dbc15b03ea07e458781e9264e176c12581bd09a22fe43408c050d0a2f6c00882bf0cc6071c3aa81b7122a1f940a2424b83ea170c2e08c050d022fe20dec011057e06f43038c6501a5071e0fc81f5161e198c0f485ff09a22fe4342868117b6301463a891b0ea9066e0f981f9164a06e40ce81f5038e4cac15d87510d0a312c268819a838f031c0f981f5176e17140fc8b2502ae06e499383350ef6067433181e9016606ec0cd84d109ae132c6258c55189a1a1434086950ea2301461c83790eaa0e9c75d419b8372031c0f981f5016606ec2ec8bb70b8a055c993856f0ef6067433181e907b622fc48c87a7033630120ddc3db0e421d9498a41998cc607a43bf4157818e06e40ce86630c2a0f840fc81f303d207d40fb815702b617140af8b2516fa315c0dd81c710ba1c7c45a8c490c56066462a856d0efa322447488c1117d071e0ab81b9018e057c0ad819d03e631b20ddc0c70372055c0ad81f302be30a463981b9018e055c0af81f703e6056c5be81f9164a004415f8c5713a20674331861507c207d438f81990376035402c805b0ea2312c343867f0c52301437b86f50d820a5c5d681331c5106ee0f981f9164a0f8430a871f033218ac0fb8b7d00220afc3e2858d10da23a43558c550c760d44624419989ae135462a863b1891055e06381b9033a198c30a83e103f207d40cc8c670e3e055c0e39327161e06ec12584d709aa300431d8bf6849707e40fa8b0f179a004415f83bf01a506ee0fc81f5161e2f3400882bf066207cc5db83e10c2a1c7c315866303d2) (q (ReplayFast.packedGroup 6 0x1c12674c2df19d21cca9d5c20525f134a635d8d28a4cb1d6493253a98d5a190a624c00718914e9e09b8132889b14c49d3844d089e359a9d3c2011602112444b52ed8cc24bb2709c6611c254e4e9c99100a74b211c1ab5097a1ca03ac84b53a38e0e19229d0c30f1b494e7e0f6939e91ff0b8c16c88fea73f07bc07e539da18203ac83a539b8ae61c029ccc2190436093c13f539786320a94117539583d607bc088539392763cc2398c7770ef21cc29c8c41518e14e3e0208593112d4e3632f8178a7171aec38986eaa66b478c48582df266a1cca9c4c65122c14e1e1a9816aa70b21dc7ca53838b2645ba9c0d1650caa456a9bfc59523494df63ac8688a6f700ec7b64c498ea612241448c491ca14de616980e69c13486c27a4d2d8b26226c43f8e091a594dde32a9080a6eb1ab43234ea185c608c475053738caa408a9b8cd5f0d5a2a629b7c00b26db19649515267a4ce05aa9b5c7590de14da601b8f64a6cf41ec07590c6a6cb04e408a53638b6e02ca9aed35d1d5537e66fc84f4a6c33fbc8dc512da23e1954896535fa2ce19548bb535d84021e529adcc1d2301477e10091dea6b30d4c8c05357868a491a9a7c8a30a6d2e6e100934e86c30f4c1ed8361173545262c99148a6ab0bb45be5353846237629a8c31d01e10a2e1458dd8a69f303c467416d8b2a0d4c01e81b502da48929a6c6eb07160bea9a5c66108e511b630584e10b7211b26c1d06901d642c249dcd8312754d2601f8fb8a68f4284075905ca67f1aec99f5345a4724d0e0e7934188ca24a299fc7130ddd4cee20a8e7e9c2b1c4c37e4e0f8b2e115a094c12904590a5e389821b052e1bb24abce0f04a6086470a821692630bb44ab48ff91fe0892027c931009d2066100881926754cf601f8fc2953312f454c533b861e243c64682249b3707fc6cd4a1d8cbe287299cc65322dd4cd63a49334a66f0d4c88643e98cc20fa299ac2e30de14cc67f480ed205d4476176911ca657155c611532984723762992c34d05c134ce1878d32a6470dfc17f51df861e477a623c70f188e107297bc2ed121d123e24782bca1cf4bdc87353218272040298cc0ef21b54c5e020914ea62b01048b553118486376225dc4bb09520af2982c5510976104a981c243102637621a8c351005d4c061e8828ea5ef010486452f58aa24bbe25c8412a5db16cc23852e7903a089296ec38f0e7d4b4e32990189abf308c25e82a910ee33749698d5f11c54b4e61184bd055221dc66e88e3004e103a0b6c7ef02d94b461d882aca57b001c61182a910ee12f430980bea56b0d4c8b252a9875e4c0a950c27519914a6e20b8139047a007a601c04118054a5628c84f6a513010424c8d5325a5358e19e871e920b12646b18904990f14c46435063a0c603bc076904aa0c7429c0759062990f0fb43108867241a321c27c844b8896475293bcfe501da406a93ad07701d6430a693cd271fc9221683f80ed22e921b64368884a4e71de43bd86d2a07f3fec077903ea13b427407780ed20a9427687480eb213949760f681ef01f5492e06392ff028949160779006a45745cc07790c8a43b49f4063415d82ba0b7a5a3cb4706ad470e8e18ff4a39b0fb48e68c70a4270ba480c520984ea41f2901cc83202947de2f981e29bd312546f44d1f9a3e08e440b91ef1bb147c607790b0a38703bc80d4fa9806e3ea28d9d01505e2455a339c2750ce546661789198983300e40fe82f11831445684480eb21ad43e683980eb217d320e13a8c828f2308041f687909ffb31c490e91ca9fdf1f3441b4fed80561f2c0184bf991762fe27efc2ed23f13f6e16892989fb347c416f491ba5b6246a6a8c519239523ae13a8d508c9b0bac6004249849219344754f9d85d60ba48104f97a27a09d47bb4ecd979e47dc68f4ec78f7a0272755c83d05bd3a8e11b8e49a4263762714c81d2375384e2d984729bb30ba41074dcf85d237261878d9f846e484c1074d9b807a47526cbd0cd0ca243225a1c651168535de38386389adb0fb493b4d6986f2069268fc2391a3d357e1698d149abb035c0154d5387da4bc269ec495190d349e0758ff49a3f0c3c1124bdd8b122f7268ecfef01d63ffa5edc86911362f6a68dcffd01d63fb2678c53119e231c268bc13702013456115822f067209c2688d115047a43e2684c23900e1341e4338cfd8a2a35741fb4cf3863a08b2678d21d09f1334e178851919a533ae176810099d320fc4864ce388660fda670c24317f720bc5fd4cd799be01c266ac13905e214641218cd382024a3c0384bf78a620fb45fb4cbb88ea367a65bc57902990c1606b860d060a00ba636cc6d005531f600380d718fa17b405c4c8f8592047263ec00718f919ce6718672990f14c42044c7d81ae478405c8c73876a078a3c8c791239531c6298840698df0b3c1474c6d8296053c2c1802e98d74aac03d4c69823a4a6c30a855898cf17ac2dd4c6380823eaa62ec2d105ae01fa62dc4730bd216e262cc387051d315e1a1871e98ab111c7e04c5383ea07e403d4c4187120e1c62083d907120e1c073807a98a311bc2f585b8989f0dfc17e4c4d9f82203e3298fc68ceb084433a88c3101d312e6058ba498934aa40404c4590d2101a620c08109ca01ea241c483057930f665d807e980f10ac0164be997d2301c5da815f1881301e0b18c0697d32fa4670815b1879) (ReplayFast.packedGroup 6 0x46e441c88bd07f6105431a86a30d31112e1838cd086c72abc3d1866b155107ee2248627040607ec37586ef07160bec19b87010aea0fea0fdc7150891064e102900d040a44cc10190f70c4e189417481fb2282064c3ea883d252e1d1a0c9c205040643dc89982e90f02145408183631fb211243c08205040643dc89982e9032619cc22586e90422081410190f70012189413980810d1e3e5a225c20503f6450410190f722660ba422580090c4a19cc23891370892189c3768a4f0eb244f423b8b0e86c7064c1b1800b040a00241a6815f0f2d07ee102820321ee44cc17487810a2a07ec3e991e302062e8416f41fb840a0024312867308e244dc32a83ef03f647ca1b1c7810a2a11241029133040643dc80682e90f264504291913909ee3abc448836312112e860c989088f2711243c08205040643dc899900d05d2295c28a86251c4e0d34757852322711e0633983fc889719cc1fe82050ce61124899820321ee1b9c2258793149d112e22486e70dc62e84102900d0a2a081400486250ce611c489b8e5b2266080c87b862700160ba452b8a5d087e112c52893e5227216442c982df107a20dc3ea91ef02061e0410853e5865e144a5d0c3f90ce7081431386730892396c00486250dfa1c545d0913725b211cc25982bc9743081422486270ce61c1418391330016144c89c83f10c4a2e843a3873d0eb20d3489e865316952e8622486270ce61bf45d082050016144c89c9133040643dc8a0859115ae1b943c98a56a7c7081489982030f2643da5d0c2050c4e18943a48ba1069a112c3a2914127c31c9456d4ba18e920814313862517421d1453f91410e462a2a9efc34105f52e863a482051742450431386250e792e86313800b0ce6002439080af174206241c1835f07561c125d0c721015e081431386730892396c31283af06be0f5c1bf83810de21bb42be8ba1227a1a2c27182bd23cf0754601c31f0e092e8610291330c4e002c339851322720fc410190f703f619448f3900c92130814899800b00120d341a98797831e42c2339c2052266080c87b86730f270ba48064673840a44cc3398793227214a4224800b001218941fd900d0a2a13d4448889b0f9a20fc08182df03260d340c790b106a6057c8a08e2714ad1e4e22486270016148c288467387e6081400486251cb60cbc23991370a52112489986270016144489c86730de21cf417191410b2213e456d8ad711361c945d04673840a00243128e5b065e11cc89b84e10aea0af42f8852908ea002c3a487932282164432a84f90ce62254858890903220d343994793840a44cc00486251cb60cbc239913707de13842ba82bd0be214a423a8449040643dc313800b03f61d643a3913d09260d3432986732162062403a900d01720ba47dc82df007e1e4a339c9072486300a224c205227e4f7c89c84490a324032225c34d0c4e0814312874927c111261028e5b0896112433983fd12d644cc9ef91390a5244fc10190f70c4e189427a87971582226c3a4883f19160d349f0c7290e8a4502339c20527be44e42258529089214541f984f50ce622429efc20508961124899820321ee44fc1758e5b0c4e002c00486251a9e0fcc27d8471065e01a489b8a5114ae10fc5274d4f87fa25ac288444b840a44cc10190f7227e0bac313800b0896143c89c8069201a14645294d0186a645025e2c7070df924b63138704889711241f98205227e189c3398837175a112a339c515040a080c87b913f22660bac31291ef1176084436b82730e921a3c89e866f00d2293a225c2052266080c6a790f68893081410190f7227e44cc175862708920fec28a87050dfa0c1c3838d008893081410190f7226644fc1758bc5125a19cc72d81fb001218941ee85ef0bd229442398a57226e11242254b0f84222c3c7bb53dd949a29442008a54a7ab04c409a857f0be60af25e2c20300d119ce9ea8205178a44ec33993db89160fe2339c2050012189433991371ad64f6623f846e8ce7081489e81fb07de194c46788c9102a230c102913d040643dc5e883f9091a3ddc148867327af09d450d53d5840a44cc10190f7227e0bac004862509b61384274846f226e0fbc9ea913d0ca6202c139827500fe3dda9eac62509c2136c273868d0d120e3c3ab8764a7a710b41fc4bc5885a4f4a369cbc50da54f4e5e893d30e36189435993d509b21a629eac2052266080c87b913f05d618945278aa905fa0e1c1c5868d143e2abc335913ca7a71acc2168642a7a30ec418f53cf830e17b40c753c7890e0fe27ccd3c71ec13d8e7cc80371ec54f3601b8f70a543013485041fd83fa4a8248cc3a1123111b626d846c920b00fc48253cb87da1e525fac3ef17e9225e1f8889691cb1df4472531387da4c4a460c77711814c561029258a59b08140bc50e7a62a439a649d2cd07f907fe0ff8c92814f1de405353c9840a1e82631c03f18c51e9e32d87a6a5db01349764e13809a384a5f3c65f17cd199e4788666881b160c20653c5806e3f22609d3c518254f1e01b8f94a78b0ba480b53c3807a3f129e0c04714393a8610d8ea1042d4efe10181788c3f0b5430f53bd859a0e3c14953bb87020d729dcc7590e794ede01e8fb8a76b19842578a1d0d420f4c1f282ac84031254235416d840205b29d9c66125454ec63ed889309f134ce1008d32a75f098410c53ad8bde)))) (q (q (ReplayFast.packedGroup 6 0x183c1ed83d326c535560f981f507b60f4c6aa53f18cb2498a9f5c60f07b60f4c0759362a7bf07e40fa83db07ca0a3c14693eb27e201f400493dea7e307e40fa800700f94f7e02293ed0cb218a49f6860f0d8a16dc9ef53ef84ce191a9f6c60f0b764f92759c3f107de3aca9f5c3db07ca0a3c248828ca6c70d749b14ea787da0fbc75352978f2a204a032c065252d309e0328c26a16f019485b41fb80ca07ea5e3c065178d2ee60328bb8a51301949444c8780ca321a978c06525e1474e03291d29adb01946b64d5380ca354a8e6c06523994f2e03293ca97eb01945fa4bf780ca2fda0ddc065037511160328444a3ab01948ea48d180ca2342465c0651195332e0328cca92070194481478f80ca1e3a69cc0651a711e2603287888f0b01943c251db80ca476a912c0652449233e03288cea3e701948f948c580ca2312464c065119118860328620918f0194463400580ca00123c6c0650f192c060328b009823019460851eb80ca47aa9f4c243047a390a664c06519914f9e6eb80651b6633246c053e581660f6c1e9835e8f2b01943ca53e383f207cc15480b6a7bf185430781f307b618641e980b307aa0d729d8c35d01650006032865500014e56213842504dd4dfe1a280b0a6c315fc0a64c579d72315a986d30d045e0ed408e51f784b247dc01953558f9a4c823f0c7e1080d4c3e2be850ea61b08b4163822ea61715e42bf850ea60f0b4c07452e784261bc296bc3d1079e18ec273871f242f310c94c51f5808a011c2dd51a9879e0f3417d41e1876604c40f050dd8bc61ddc161926c9b4b04c40f14c8fa6160bfa302c60521b64dfc8cf46058c0a46a42cb90dc8c0b164c2c890e48bf710fc2e08859093f22bc2ce406f815201ba1e3c401093d0eee30283c7077617ec354c6a916ef47d43b84915808e0032421c205063d1e5e4bf800c85eb0ec4647417b859e0a320b3c9d50019049648a884305e9048e4e8800c823f139403a84928237164c0b3406f84560c7a036c4eb0f2d01860f881eb00c239ec0368e191b4a145408d81250246047c1fd83fd082a0094987893916520034278806f165605ec0d5412580c239ec0368e191b4a145408d81ef03da07a41fd83fd085e10cc09283b302562ddc5b684f116de17b41b24b7783de07a40f882bd03aa06ac03a8933242d04960f781ed03e207ac5ae8af100ea180c013914b042e2de45bb8b7b0412391208dc1ef03da07c40f580eb024a046c5ae8af107fa01d40d55297984e4b9a90bc1ef03e207ac578800d1bce47440238e2d03ca39d42f6859315fd36960368e19060e0c747348e591b4a37d2767c2cd1d9d369690b8e45273e1f3c3ea91c1107a369290bc2e926c24e7a8fbc2cf042d3a7e983889480db018473d83071bea4e543ec87dd0f9a21949cf851507f610542138c711cdd01861838e69242e47dc0308e191bea0ba47228ecb0432396411893950fba206c1124061a3ee485c734806503da07c40768df505d23914101800d043600d4139806d0f4201346d88e7500c20fbc74f406da3ee39a46fa82e91c8a03b4101800d242e0bb4745821b043207bc0f681f103d64a5c0368b0300462d72036c38d00da06ba94bc0ed02560c428fbc30723ee39a290bce69060e0b8c8fbcdf503de07b49b080faa2970e240d85149843239128a3c7cd273d42f619d9216a1730e940e650b787e21e52855c51926a9397615391bc9c3f08dc70f820e9c4f4b5c27b4d4f9a9e452c85c8597228d353e6a785950b2242da6a7d1492179119e23385ba99a3116c2dd4ba1a762045a5a0d0ab0e9642b2587cb410a4d2aa624a888a952302dc8fb80ba92130dac1958850908b0f64955479785ae03923c9c6bf0a2111261d882cb02391016356836f8d1a1a241c7876486231afc291850e847f15cc61c41fb882e10120c9c1fb0892148c3c986350c16184441287430ab2041c28a820522664f8c0c9858922723abc80684f7113620fc8dc8397040643dc44887cd02060dbc080832723de396472e8311108a214411f913b085a0fe4271851c847f08fc1074793a7c6081489981fb0892148c89c900d0326162428a84f7113620fc8dc830711221f3408081370c6a189c00592e3026244d483485310e02295438986008c6b07ec28a93e30326162422482051cb644cc31382410a4644e427b889b107e2eb48dc42418ae617a415e41fb8326081472d81fb0c6a17a415e81930b1218d429482050f2644e427c889123de09049f18449040643dc3cb820f046248023cbc42d04811e4e102800b0c4e396c33986348483081400586271cb618d4120867322711e0626f840e8ce7353c1fd4241840a080c87b913b032618d42f4852927c616242248e5b0c4e13e444891ef04821bbc375838b041e08c41218f2327be2a42120d3e3040a44cc0c985890c6a14a427c889b107e46e416f8397112247bc277820321ee44ec2f481fb0892396472e8e5b0f021b9415e8a5f0422083c1b6823f048219cc42885b5123a1c843b64781872e0d34102820321ee44ec0c986350bd207ec9f18e5b2266189c312873f22820d3c15e85b5041e19ce31a81fb0326081472c8e5d040643dc121823f04823c8c42888450622041c986842b0942103a31ac63507f608140fd8e5b06ca0ff231ac205032617ac899862727c6112431286fd0e0a1c1c38983072276) (q (ReplayFast.packedGroup 6 0xfb4002886907c20c7c6c580090cbe07d40fc884103e618641f280b71b661fac34e888b08de4a6423a9333252231a49f34d8b9b8607cc0fa81f71356259c08489a098d307e46c58059127a251c10f89428fd70ffc24a87eb256d0d86727816107c20f4c17f831f06c205841f083db07ca0f4c3cc867f001231a42e493b49c9f4d8c0b083e107a60bfc18f86c31c9e0fec20a8e550a961c1272ad2211d4e00144348e550a52101c7384e55a7da05841f083d3063e19fa727c3db07a60d7405993ed02c20f8417f831f0e7619fa17fc20505fe1b0c314865f040a1e649f64e339b1a3abc6c24e2f840618a432f845c9c231b0410186191c024fc42494df19bd639f2660cdf1259a3842619c139244a1f4c07d4c0d88ae19547494bbda7f2114a5ddc6510c412e4657c8b2700b62da602f8af4964f07e40fa81f715f22d8402e8aee96432c9c5904af983ea07dc5b481f903ee2e4402c8af8964f07e40f981f5177a2eec02c8b26977b07e40f981f500be01745814bb18b222ef24a5c04b12952c860fc81f303ea30cc5d8805b16412d3e0fc81f5169e330402c8c0c9c5307d40fb8b6100b62e4270dcead1bd638ca67eccfd09ed37ae0778dea9c0b20544674e0380c61edc8ed4deb83e607d46f54c3f81de16bc61f4deb8b5e01340c44de3882a0fea6e6d1f52509370e0b08e1a9b6f21048fa4da98d821c02489c03b0ca6244a6aac0390f2934ae3d4878499cf08dc9618224993308dc1074c8f8a522c5a62fd1bb244e101a5a8c3ed16a2088a622c43504d130fe0f981f5280d30567198dff032a36da5f0cbe127d239925f0c237047a393a5a8c79510392cee2c48b1787e23052584cb171676017c5a8487183f207cc0fa8b0910e230fc64c805917c130fe046809118bd30c63ca8e2882c305847354c1596f613e2601c16b0fda476a5f6c0491aa92fae3ca8d2a97bb0fb424c8bb5a7f6100a145c2e9051505860b080ed03e607dc5da8bdd09f604ba5eec16107b60f4c059835d06be153c71f4bb598f605825cec3ed18892e5e29488d096ff12141fc416182c239f244ec23717f51bee9518c8a82c3058400580eb05ff2e741b0416182c22e5c17f81f303ee04b45bf8361025e0c1c29486fb113a0fb46f5938f176a380c911803908d21d4c6d04b7f83e607dc0968307025e14a45bf803507da2ed644b87950b1220f499280b2972f3a3444ec89d01d648f40f981f7113a03ac096830724f205841f681f5172e39846478d8d0f32080c0048e4d031208dc91192110f112e5e0f981f701d604b40978529060e1aec30c8b7f0012011402686290cb2124c69d489d86c207dc0f9889d172e04b244ecbb5001222725dac3610d7a0f6c30c83e507a62f745f58bb5253219743ac9204976b0c741b0816103f207d41f283d30e2647ac3128bb526c60ab420a88411b521a8424a93130c3218d25f5c1f903e6493434a80b697bb2f7492684b726c52f7618e836107ca0f4c6734bb587c207e41f281f7005a4a343244b9d9c024d8a5cbc00b180505865cb80eb02c2002c44e4b979b9a39c25bfc1f303ea061c0c4834d17b922768f5836082c337dc0b080eb113a0bb46e68eb0913b03ac73e83f103e607d40fb812d025e0c1c29491b9107a483427c8589031200d43ca42ff83e607dc096889d025d058671786150a4e39f40f983db07a607dc0b082ed1d620bfc07980f916fe05641ae8b9c85ff0bb41748e550c2a149c1ed83d305fe2e5c2c493b0972f07d41f88c1509ee488c5bdc00511350bfe1ed83e105fe1854293860f03f207cc0fa83e503ee03dc5778b5d07fa0fec10c939516f62dbc2db845b0b922dac0478de296f707dc0fa81f316ba0f6c0b18c31264d05861ed83e105fe185429383f103e607d45f585191d622dec5da83fd172e058c0b0935c972f183c0fa8bed244616dc22d8e05112d2dee30781f903e607d40fb80f5032a2dec6e1815b108216dc5cb4beb83e607d45f58c3f02b6056475752a38f2a20f291ec36103e607d41ed83d327ea0d7c0268186a3d74a8c330936286c3183c1b04c8f83e607dc096812f060e0c7429485571cc23ab40fc81f7005600b421a923c988b00146224c039c024faa5dec00517a9117622e820328192cc623b91ea88bb080c3cc83db28124fdc3b3861923ea07e40fa93ed250a124c02482170436001c30781f307ca0f4c0fb93f506be02cc22e82ad180613045de812f16612ef61f083db09f6323c98f869e96630f841e9831f0a1e1c04300864107f12c260fc81f3177a4f7c584805f164202645984b0983f207cc0fa8b0901322c0a9efc1f303ea0174047805b17612ef659c805b17792ce60fc81f51672017c58a4c0387c20f4c6e6854b1805117622e825327be152c28786010df94f7e30c8253092618548f651f5a7be503c8fa9401800e50028fad3df04064fd436191f50019503e1018798a81b1e64a00540b8d824fc2a04c6c30d824fd2a03c0490311376e6ed8d89199236e2a02cd890272380a8fac20323ea18a291ec3e103f20f940fb823104de48f40c0540382162c028fac60f07b60f949fb865d052647d49f25401a7da35549fa4be383120d725dec1f303ea2f8c0468bbca7ff10549fecba527f7001443453f990f2476a9f5c0ed27d54fde32b9262a7eb183c1ed83d306be16d405953f383f207cc25e80b8a6c7) (ReplayFast.packedGroup 6 0x12141fe41e98096239a0e0c07725e5061610b83f90d0a191a0bac28105aa085a0b0c04b0f4d02f62c9878e816704bc043c33b02a5000e17f81f503f209c417f8003017a186402684930012195ca0486288007021c05e861902c2124c1f680b3069a061432c80031b8639ac8ef93151cb502ce0438dc302ea14c400180b30b120b020bac2ff03e607d40c281751cf9061605e8161010e000c1f6800510fe11d49f28589181a39da0b0c2ff1bd639f40438dc300060fb4002886905fe14c40b08d3d1c25021e04380bd0c3206140e084928387196498a41c180060bfc0f981f50b1206240778eb30f2a20f40c5834d1b86070432c91f51cd6477c16f82e30436070c1748c8b1981070e98a8e4283830bfc0f981f50b1250040c4418585fe07cc0fa80870b1206240778db3017a11d4001815503f207dc24281c11c363afc48f84b11b1a06146ee80c3126a1e2466481fd0f5609cc7268d3f00310706043858907e24f9473880bd090a36cc23a81f903e607dc48f84b11d0e36046eb81fd1c22391a0b0c00316764f9205ec0bd1bae36cc2e480bd05fe058430a860f03f207cc0fa83db07ca07040268deb08ba15642c4808703860a4c445849503d20d846308bc100b62ca20f4c3f9082a07e40fb81e906c20f4c57e436186c2370a1e9c1f503ee2db402d8ba283d30fb40018dc302162ed20e1c0870006370c5908829011e500c2d841c19b86183c0fc81e903ea18641f283d323ea130459083d510e2070c0e0808f055a1a5c0848829281238bc1f08b37160e2cd426285cf0df22cf43fa877b0ade325491d43e190522c846e18697021207e40f481f507c22c4c5a2837904521be45968b5316aa0cc415c877b254d0f861f081f903d207d41ed805f161a08a437c8b0516361fd417d833105721dec91d8b0b12520dcc63a48299b862c8434b810b03f207d458445c99b6607dc0fc891f1b020ffc043858908ba47d42e48dc301861a5c09c8df68d2f07e40fb8af916d22c9a2e4c0bd1bad117617f92ed27c902f617f804903e607d405e818900161e649f242c1912e39aa05ec2c10b1207e40f9845d092a02f414c8db323ea07e40fb8b211722370c04383ed00061e5440e82ff00924f8c08491bb1cb511768fa81f903ee36cc590845d172116c657c805d1c5111760438dc30006500a1eac1f5169e2ce402e805b17ad0b066e182ff00924bb49f28589010e493424a8c3f05820d862988e7c8583021c580800383ea00d40fc80031b6e01ea001d28703e600d40fc80b9096e0bfc0fc81f51b9a000a0c2c2ff01de370c22e8e06810f0f540c2922301660d34160836105c2021a22ec1391b19021e0c28dc303f207dc74c8dfb123e021c09c8d8486c30f540c2922305fe07cc0fa8035031203bc059834d0a52370c0fc81f7107a21f4738891f010e042c5e18b2b00a62f846d08413108201f42488495280a11d4706865308a1021e91181f303ea07e40fb8aff17022dbc043805306c211745c3800288bb07e40fb922315fe07cc5c0808703ea2dbc029922906c307e40fa88410b923672160cdc303e607dc087810d170109c64208dcc830b0f54738852905fe370c0fc81f7123e0d84022804d23ea104c24a8185021636cc5908475280a0fbc5de418585fe0d8402691f5008a07e40f981f503ee06145ae8af10b622de20c2c5291052104c24a8411082a0bfc1b0804d23ea01140fb81f9123e07d40c2893515de2bd4002878910fe1eac6d9801b00be114c6c4418585fe01342098d5903ee07e448f83e107ca061422e8270830b186417f8049009a12548fa8045001207dc0fc891f03d207d4115822d042e1a5434b8af3163e25d45b78b7516c22dc459381850752135c2498b650cc6392c1b682c116e525d60fb805b00b225d45de8dda963f35bc6de82431b592bce8fa81f503ee2d7c2d88b8290530bfc1b0804d23ea14a46ac8049008a07dc0fc891f07c207d41f283d3055a09bc10b882915e60bfc02691f5008a370c0fc81f303ea042c58f43618a522e145ca8360963f2c7c5d785b118490d860fc8dc3021a042c0fb891f0a5235640b083e103f207cc1f283d304de0c7c59191ff06c12e565f98bec970b14a49f98b951ab22e145f6c20528192e168fa83e507a60ab40fb81f9123e0bfc1f081f507ca09bc942821710522bce5af8af317062e1492780591d892e562948bf28b6301646d943d59ce20f540fa81f9108217249438b171be20bfa1eacb9505fe07cc0fa83d5170e0124001817527e63ab444b8e9887ab2e541ea85b124522c5c70345b185fe38fc2a58dfe87ab47d45ca82ff03f207dc5f683ef1d4e3acc48f80ef0b620f525f6cb951ce207dc0fc891f1b8648a46c08e6b1a720c3c0c9879887ab370ca0283d4972b2fb47388c151ced0f5617f86150c1e07e40f981f50c3207dc1ea8b6f15fe2e5402c8db8982b48a41f7800510fe4fd4749865508b2125495d4beda7ea2fb417f4be19b8604e407980f51c652e2e3308e6d0b5a001c2394b87808647d462947eb8d8a142a1b0c7eb06c2370a414cbe11b011fae6e181f303ee2e1a1b0c361021e043492743619b8607cc0fb8b8b021230aa17fc16107c207e40fa83d305fe0c7c727884106c21b0c717865f0c52362c3f58b1918291fae1f283d310520ab43f54829896e20a23f5c16107b60f4c1ae80b32446))) (q (ReplayFast.packedGroup 6 0xd0c52481671a252a4e005812d0be204c23e2cb9512f9059e18686d90692003c75c81f502ce1f14499801513061f0431d8c948f8b0c3475c81f502ce003c36c8bc30e361f0621d86418aa2104a0b3c7c507be0c3400780e7010a190436c800b040a00241018347067a0d241eb83cf0e3630743e08a931982005c5da8a9b05b24a64537879d15460d7405483a32476055469c816699830214005800907ae0f3c4be82d90f2e267c660835d074648ec4b681551a73249c40392069983189c0058205001218942f881d90bda02a41ae84730a2626445ca87471a9d1906007830d0db20d0c1a483df12f2190400b8945149a039c2c081f50f821f1431d8a588f8b1a8c64a47c18b024c1421d430d8db20d0c1a4830d1a7225e43208017128a13a4526430d998231bc1a48343068e34f46898979198229342b68a51067a292426186d9064225146b782bf236e021469f80d317821f043e2891d0fca0514186923b14bd35ee27386989adf25145288205001228d405d821f01223b8a2c7d1b7010a163a69ec02b09d200c269ccd3d0e3613a41a4833d068e1b6469c800b040a002410183d7079e30742d882d906be252400887969a7b0d2419e83470db234e4102820307ae0f3c69f8c1d05b234f269fc6b30c8d34f669e8017178629bc275875706bd34f6005800913061e5c00a835f126613ac3ab4a93930e005c5494d3992fa2ed400884e9128d340e31286b30d39324e7928f2d05d63c4a634c6250d661a62630c031112d1b666348343068e27c41a4871704060cf438e86d918c2137c64946d98e3a340c1a483471a7200c427481f513f60d0c4f88971067a27cc38b8627001218941018a0b0e0a15542f885e9138e11cc50081091a7a10fc4fc86d907e6281c39e89fd0e4603dc7f84d3da132418417590829a7331a41a1834713e2344e38b8d118406225a681c34718d20d0c4f8871704060d24649c02b112d31a61a3834912e231a46298c931983139c64ac6250d31324e4b889f7002624f4637c4e507f131a61a4833d068e3ae40fa85d3001e25c44f983df0e3624b42a885f10876282c4e389f707460424009893d01ce02149a24c6183ea189c9d64c5389be136c49e8c3f802627da61cc9f9140624f4004862500fe27b4346805d0cda3b72615c20504063c1477e82391dfd3096121906c983b344411b82432289305600a8982981b29a452b82d914fd301e11c8f189783080c5e04bed84723bba5e0cbc11e2d2f861a98f3c97af27ec4fb840113fd2f0e0088017129906861ba81a09783081479282391e7d2ef64f7820914192ed64f9801714c52ebe51084011449299e5d78a67021227725d7c10b021a273a5d1c9b1137210044da49b781ee03cc4db4b9592e2087c4bb46d987ae1b64270858103ea0cf43b487050d022e462f786988db31b643608764970f072c9a08770970b17842f38ace943b002c00480af075a28725c1cb490d312dbe313800b16dd2e06208854107b92de6533840114c52dd616382ac96e735ac0fa4b718c220b025b7c57b0aea143a5b6c411081e17bc5b4c4a703e92d961f791d496c3189c005850f0bd214425afc6270016151420985eb0a2519061028203001e004c0088a4d13e219041354b5d840a080c31f826a96ab03e407b896695d3137c03e4a5d95d22b143668a5c96a7189c101806906824d325a7c00b001229fc0ad8122968b280c502862d13ed2cf6166928c92c300b431382050406316414783d7071e099c4b08a9f0dda29745038015112d07860f081e496770e141af4b39a15a0bb47f94b358012080c148838116692cde28c90148f47198c13a84770f452cd6637807c965b080c1c0828c96571a141484b2981ee051a341c38f04061a0c168828e964f2c9c1749198964f40a41759046964740ac1759048893b131421f849c96434b445204b1f8c4e0814378901296374e0c8bb4b13a18616448624b0d811a269a585c02925192c2602c805b143d2c1e312820305221a24168828c960b0d9c0344b018e420d7a0abc20302ad270e4e1866f13652bfe1d78e3895fb0a7c7614af98c56081410180611afa390411e8d7a95eb0adc8f44af38586034a56fc41325c617ac0fa4087825e04d42bf8086951f07440974a1d83120e0c1af4975861e25ae8dd922f022d255e41c88931a25247e2128b8d1ab217bc3fa48e787224aaa44bc8971e2e3c7c1768eec912f225c7a082f11de5225e17582e91df121f67a98f1d05d63cfa438c4d927a521562f783f909b20b02425cc670a25210635f8523000520a636292548feb0fe43c0c48d05811a5e2c88cca8ce7307499c935a8c332994006461588561e0460340038006143a307c2230b93489c20445b189b6139c3ab4525951e18a2001c0030ce5013e001804e85eb000c17a44bb80062b7a224c003089108fe001823e8963000c61c44678006119a120c0030481123e00193d48907000c986445d80064e621f2c003091d0f86001895687bb000c25d43db8006120a1eac00327810f4e0018a1c8507000c14143678006149213fc00304fd0a16001828486cb000c4b543618006324a1acc0031a050cbe0018e1c8607000c6ca43018006215217fc00310950b0600183dc857b000c1b3428180060d62138c00306c907f6001832e83f3000c18141f780060c020fac00305790476001811c83e7) (q (ReplayFast.packedGroup 6 0x32a42f68cb1185e0e740ac81cc8e6b174c64e85f10bd230bc5f48711873607322b3c3d70b06159a2fec1a50346016c5c98b330acf00940a9441d80d60e3c1c580c50666328c1c28c9d07360e445e9815906d220044039235124e068c6c6841d193e07d4264c57b0b062e4a20ec36900d60e3c1c2838b193a0e445e98159100248d40d2805108ca03141998ca30ef607b41ec856b0c0e135426684d31666328465580e50d0212dc249406b871e0e2c062833319460e1464e839b07222f4c0ac8a0f07b217f42e585cf0b8a32946508ca90bd6116c12081f5194e15fc2bd8b8f193e042c19a81cb10061f945da800f00262ccc074806b001a140c2da813b8e6e1cd431440c5871e0e141c58c9d07360e445e981590c16184406285cf194209c427284e309b2327c5998cab194618b404781cd13c22012062c4c3071e0e141c58c9d07222f4c0ac877b03da0f5c3a4841d018a496c42b856b0ac215bc64f8ca7171e13840588d81194103162618c9d073605643bd81ed039a031491a88590ad6158464f8ca703fa13a4651808f1665031664e839b02b207340e584c3083a14543bd8a1106d206940d180371a7a1e545c788f10ed615bc09d8c15018a240459984eb09d232ac64f862d0dae1c4220ecc9d02b21dec0f68369194a159c42c8607246a11940d18d3d17250cce1c78385071632741cd839117a605643bd81ed06d20f6420e8ca709920ccc3f99235123a496c0e68085011e2ccc073800f0eea32942b3882b10b22e3c2638025193d1dd61c78385071632741cd82411b1113261c5838f083a329c1c88bd30b9636542b98ca486670e2c1c7841d194e0e1464e839b07222f4c0ac877b03da0f5c1b481a3099232945c98567016234f408383330eea2cca264c38b071e10746538385193a0e6c1c88bd302b21dec1eb8369048215cc6548cb1099215bc5c780b1020e3612264c38f070a0e2c64e872d07360e445e9815906d20f646888770883b0e3c1c2838b193a0e6c1c88bd302b21dec0f683d706d20f642b0841d1002496c23292351b420694459885700a2327c26584c9098a2ccc6558ca101d20fcc6b74da187b20f5c1c5838f07222f4c1c28c9d02b20e6c20e8803114a15842e58ca51b2a15fc2bd8b8f193e042c6cec4010a6d36561c7838b07222f4c2e28ca91b2a07d220ec5610ef607b40e681cb010a023c083810b16662e3c0738023001e009463c8c9f0c66131c200841d10de22dc2e58e21194934460f68921124e48d440388bf034a07342658051010a34426cac38f070a0e2c64e839b07222f4c0ac85e9194e32c491d8927100e072c083810f0216326c6148b8e9b1b174c6c5c5eb1b1332c4654872d0ee136160e58801246a496c3bd81ed034a361442b856b0ade327c5c783f302a63284012805b1665361626384c5193e0fcc6504d81820e0e3c1c2838b193a0e6c0e58801246a119492d861109860e445e981ed06d2173c0d2805b166613ac27484df1956327c651877d1166215c653856b195a1b8c2a785269afb05640af8c2f195217b40f2433386d2200491a81a500a2119492d838f071603e428a8b9307ae0f641998153004a353464f4d6f8d02378471243338c2216142c1857901d232b464f8ca700461dec63c88b30666328c4288e8f0566325a69ecc9d073605641eb836907b2072c0e68107010a053c0a583b7016218442ad8583195a329c64f810f193634f4599802301ca31e402883330c6606943fb927d0e1d34f63bd8085193a0e6c0ac81eb06d2023426a8c9710b248d40d280c510b60ccc0cb8c789a27133442c9235034a014402d8d1181ca2cca5c9cb93171e03d46524b9381f203cc5c9477583d6132c04787748bab13c42ea932e9927054c0fa833b0bde04d23bac5e50ee90d261a48585248d31861d781e6838313940e043c78bba0f1a60ac1ef0ade22fa579c4d715e52f06880916104ea3dea594c32d16512ed60858144972b1b0c2a3851294b30dfc1d6811c91c712f44718c22923308ac1168219042e1e761d8804e8e3b222c13681f916fd1c6e28f81f48b1f136c21d43478cbe121c17f430d80723ea209fc33d0c4e04fc9d6813f068e0cf41a4830d12fa1c5c5da858e8e2f160436cc4db03e9163e1a1833d061a29241a4871704060d1c630430d827e1b6438b834706860d2475c81f50986137c26d84dd1a7a191c0b38d11128a2964186863114990c3615f82051e56163c10f8a3482cf2f0c60a8932827f0c3409f871d03e904fe0b3871b0db204fc5e08b95061a1c5c102820306860cf41a4860915261f04615840f061e324c793897927ba04242f889cc827f2e5438d8167061a1b6438b862704060d1c1a1833d06920f5c1ef802b006216040fa85d3192a4a643ce8705236e02a42a3808501ae0a346b7813f130e2afc51089d90eee0dcc15c8918827f0c8409f8cc103de04246894cc1933e25cc4b68777074648ec1b982b903d649aa09fc08503ea2a4c2e98203064204fc4b98cc10412417a09fc1ef027e344e4f589c90eee0e8c689413f8742073c40188070fca249c09f923b01ee149c5644d6f92f2294452f89cd074648ec0849342972b0d2419e897d03de0d0c524871b061a1b641a38b9500563254532820306420f5c1ef92990f3a29b48db80a90eee035c4e7828d0752284c689d23b06e60ae49354b95867a) (ReplayFast.packedGroup 6 0x1ff402881a302aa056461781e3020e0504007801301d22cca105c1a703ea0e3c1c581bf070a32741ce806f193e15ac0938cab09a60bcc1c88bd303da0da41ec83cd0416329c2bc8b8f17260a742f18ca306ee031c16182b711f22ccc64b9235015a032c0d1429d866a07b4455876b11ea1f941618051028e2ccc00780e88417177c45f892712021dc438487210d8e1d820dfc38f071601bc64f81271956134c0d384bb03ea329c2bf85df116a2e3a093c38f0716049c65840b1824202c2093c1a703ea049c0d3806f071606fc105933f0d7612ec37e420b8c560e3c1c2838b193a0e7465693a90ec21c84941876d0af2248c90e8b8e837f0e3c1c2838b193a0e740378c9f024e32b42b581a705e60e445e981ed141e0f641e692990eba1a046408ca10d86133495685e70bc617642ef8c2f194632a465385b50a8612dc0f3412785e60e3c1c5806f193e0e445e981ed141e0f5c1ec81bf25321d7c3408cb10e3e0f14650855b0afa15dc5c78b9319021bdc2668ca71936177c193810d024d06fe0d381ad8e3207d20d3c38f071601bc64f839117a60e1464e836907b2069c65081bf056a06b20dfc609071e0e2c1eb85650ad6157c2b68ca5195a329c5c786e30e3e155467c9246835b133438685d303da344c303808508ca1c4461785ed0be632a46588ca30e5a17ea0d3c38b071e0e1464e839117a61c342e9806f193e07b41b481a7166606b4617839b041624a414e82f30c0e131c0df42f387160e3c15ac77719610a762e9838f070a0e2c64e855f194e17a46c4420b86d20f643fe8465034a1c44028808501c906b638681ed0539069e1c5838f070a32741c88bd30e1a01bc64f81ed07ae0da426a81a7035a2e3c2b6820b185e0a762f685f30be232a46588ca3194e1cb43bb839d116621341ab420b8ba60e6c105808f194617bc6588ca70eee042c571420b839a201492d92cb10ae0f2406941ad87220e3c1c58bd3070a32740378c9f07ae069c26a85d303da0f641058c2f1a7a06b4402841d259632b457980d319560afc340931d18f1082e2e985ed0be232a46588ca70e5a1ddc1ce855f0edd06b626a85d303da023c69e8ca324b617bc6588ca70eee157c42b41a78c120326007801302a62e3a037c391071e0e2c5e98385193a0f5c1b4806f166603240fa870d034e068c0d2805b194206b4007815307e62e4a0d6c38b071e32c41b4838b071e0e1464e839117a607b40378b33019207d438681a7034a016c650829d0ba61ddc0d685ed0bd60d946178ca3194e481c19984cb100a496c6568857259615742b18af3194a2e3c65586e30c760f120d6c36907160e3c1c28c9d07222f4c0378b33019207d438681a70346069402d8ca100a2174c654872d0416166c2ce81ad087a329c3d283f30be21d7c3ae8ca50316146487a420b871e0e141c58c9d073a082a14ec1f50ba60ad461785ed0be232a46588ca7073a0a7215ac1f50ba60e6c0478ca303fa17ac6538cb119520a7639681ad041722a44938770835b166c27883f31949069e64e81f50ba61fcc48e81ad034e30bc1cd808f037f362c65141a78ba6069a0d6c7f324b6247464e8bd30e1a174c3888c2f034f17b4654820b196103261c5838f00de2ccc1c88bd3070a32741b483d9079a18242ad85810aea160c2648cad194e2e3c19a81a7010a03248fd814700b61f9c65092cb15e632ac34084312531069e06581a30fee1f940a18691020e079c61740cb82aa35f2064c38b071e160c5c78581195a0cd43bd8575194e0e445e984c90ab618240f68385193a0f5c1b483d9079a02140d380c9019606fc0d1815502b230bc0f18107035a177c65841bf8fee0ca491a87e50796216434883990bba30bc64b80b51945069e2c18b8f002231e40078581195a0cd42ba8ca70992156c0d387f30fee1fe441887e52596050c0b7810d1956326c31f87c904de325c10e8399056a0a72037c391071e0e2c5e981ed070a32741b483d9079a159c5c7806f0c12156c2c08575099232b4653877b066a06fc00780e901ce01440d387f706521ff43f28691185e02a40558c9719460e6457a85dd079632ac30382b3098a31e4650863f0d0238920dfc3350ef60bcc8fd815502b201446be8c2f01d202a40f18027192e041c63c8399056606fa037c38b071e159c5c7839117a60e141b483d903ea1dd43e580e9010a003c0138c7906621cd40378b928e6b32745e9870d05e6068c2b187f3194e496c39a470d82b2057c61785ed195101be1c7838b07b21dd4074802718f2003c3e581f50ace2e3c1c2839107ae0f34386852307e633e4650871f195a1dec2b7806f098a12fc651406f98f20cc404285d317a607b442b860724b64b6c39a8145194e041c086810b193601bc617470d866207d42e9838f07160f640c683f319f21b1c3af86e319424a646568cab0ef618bc2b784cf182a1c323bac1f507160e3c2b38b8f07222f4c1b480511002003c01380d718f20cc44048ca50eea0114415c3f301011dd61c7838b06d20e445e98809194a0e1464e83cd1afa06943f987f7123a496c3f28775185e17c40ef8ca7020e158c0a247758ba60e3c1c2838b193a0e6c0e5810b0eea329a400c56707b2039c0fa8043010a01442e9838b071e2e3c1c88bd3070a32741b4808107e632945c98569034e1fcc3fb925b113e1cd4653851b09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c95888e6901323ec6f48b1c900316542cb91668ffb184493847f9807e4f2a3fbc03701863b1c3c447f38a1e1f2620992e30bd60a7c0fa435586d60b6442e884906a91f0e15c837307951dd62c1857f07f50bce01282f28edf17ac26c81f48ed73c2c8608417218d0496367827701f2049239ac5ef05811c3e212854b08211c362be939a8e17164c27b804107e22dea384c40f10aa104237bd1b90d6e20e428a87ab26760fea35bd1b91fde4c82355c49119f11aa61e683d90559199e28c84f7112248348f786668d4b086c10b82e304624c846a68e7e8d2300f40da853124d119962d7848708fe013428f81f50c5a17c42f992c88c5b06440c483830361181e0568c168bff1d4c8ee85eb09122dfc41283fd0bfb15ec0fa43bf897a238c1df869e8bf719542cb878e8bef19743ab8e5f0d6e38922e5c40f0826108c2cfc55303e91676270843a8b1f105c6258cee8b171c742b3c4851295158645289228a3704fc18a8700899b04dc00d44c99d12086a232cd7b03e9107e8fe801e883b0624630818e87c719548c143c987b20f7c17e43c78b6611a21bbc6d511762312199c54b0a9e4232194c3f100724892179c2c9237d0b0e16a833902390ad614993f105190a7632e869a8493131c1e3420b8aea102c2c741bf903e00543188248836f179c04c9344834f17641d187711ac21c3a0d2c3a10bca073a0cfc013064e15b40a2414185da0b7c7f780fa819f1a2496f868c8197010401c8f7c81933fe482790a521be433c68f90b4818b15d40fa40b1870a0472052c4d50ada004c19680f3261101be371871e80d70e3c1c5838507220f5c1b48c9d17a607b403584c30c2201bc65285cb0162031459984eb09d2137c6558c9f19461df40528b93029e054c0a0800f004622dc63c886f0c62107a052c38f071601ac0628b3300de329427284eb19561df426f83cd06d20f5c1c28c9d07222f4c05885cb0c16130c0f680c90c0e22ac3fe889f03461c2c28d815502b2032c65484ef185e02942db85b90e6e11ba064c38f071601ac0628b3309be0692062c06f00d60e2c1c78391070a32741eb8369079a033c06280c9193e136c0d240c9879a0da41eb839107160e3c1c28c9d00d601bc06780c517a602c465285cb0986069c06581a30fee1fe444f8887036e32ac0cf8ca309b20324650805b0f16146c23d86650b1600fc665419f87160e3c0cf41b786d20e441c7838b00de0e1403580cf079a32741eb80c509ba06920d3c3cd06d20f5c1c8838b071e0e1464e806b00de033c0628bd3010a03240d2cca3033f178c65840c989b213746508cab00b6067c2cf40c597a602c465285cb0c2203140a98b8f01921df46ba8cab0026139c64f40c98c22130c0f688f50c0e016c3fe8ca1034613840658c9f010a032481240c597a632942e584c303da003c0d28cab0efa22dc30392cb0ffa2bcc06281a2819f2f4c0678cab034b139c27183f6819f2e4c1eb861102a6003c0a783cd06d232740588ca50b96130c0f6877d019e016c65084e109b2327c651814110ae22dc92d886f1a7a30bc0908ca7080210620a0c5dd0bca329c0908c2e819f0b0c3be8ca50b96182c26181ed019e035430387c3246a06940aa815902be032c6178ca90242046465392a50bba129465140b1994a172c30885f70aca15a42ae8c9f171e329c2708ca119620e740a085fd02b202c46174141a45a1fca037c38f071601ac0378e231955049e27383f8819f1ff463281a5019e031604280ca80df0e2c1c78cb1071e0e141c58c9d07222f4c0378ca902be17140358611073a1cb42ec80c5195a1b8c3b88921115e166c2778526818b17641c7838507163274396839d07222f4c2e2877d00d6130c0f683d7018a30bc3b88927117e30542b08b8f0162329a037c06b0c220e441c7838b17a60e1464e806f195a049c390875b19620e740d38ca10b9e050465384fb0a4d069e26184e509c213645998c9f19460b0c31685e30d51049e1c7838b00de32b4035860b0986049c27284e109b22ccc64f8ca3058615ac31681a70ec2198c24086ab0b6a237c27784fb1146329c20085dd0a65069e035860b034e148c2da41a7871e0e2c0938a0f08c21b72093c38f071601bc035860b141e0e445e98ca10b9e049c0d384fb271a16d20d3c38f071632b46538cb1028315843be806b09860e441c7838b17a607b41c28c9d073a04ee2ef92ac824f0e3c351813b0ec101be351806b07160e3c50786e300de1d84093813b8cae1a32093c60b090219ec2da85010c5101be1c7838b141e04ea035c38b071e283c1c88bd3070a32741eb806f0bea17fc2e585cf194a3284658839d00d632b42be86e30e3e18ac0a08cab247224946e286a50cc6049a0a0c681024f1e643b0406b871e0e141c58c9d19620e741c88bd300de171465485cb194a173c65085f507b201ac61785ed03ea15ec2bf8b8f028232ac3408e25024e18ac39088d9018d050619a8c9f193a0e740db922d11ed049e34083670ec101be1c7838b19620e3c1c581271956069c0378c9f03ea05042be8cad0c5a06fa0a0c1a703ea156c1c7838b00de327c0938cab09a60bcc1c88bd3070a32741b483d9079a0504656862d0416198c14e85df194e15e45c780c707c61a9214ec66303da22fc47486a48283156c0f685770b0a329c5c78b930bbe22ac30388f50fca) (q (ReplayFast.packedGroup 6 0xec6ea8e2d1cea16bc0f440a187da14149e38e851cea194c310409d8b4a2e5203cc0211cf601e470c80ed01fe14a428786c51d2202846d8921507f60ff473a841508ea1954430809d1ba902860108e7b00f2386407680ff0a52143c3628e9106223a2c734850d07da07bc0f880a1082a006c3d587b10f521e245dd885f006a00ec7428ba5155239d2050c0211cf607bc0f683f508ea37d405081411cea0d4c2d78e2c81ff378c0f781f1113d02860f681f10076380a04ed1d10c4e000a03cc3ed03de07ac1fd841500f236c490a83fd1cea11d42488e850ca602743f08112813b008473d85290d86143c28580ef0b1238b45fa804117a901e60108e7b03de07c40f5801b0f5e1eac3ee8789022600e401d85291c5a39d407785af0a1900860f780791c3200840f580a11cde044c3ee886518e210543ed88931a96472a03cc021014239bc7348079040639146fa81ef03da0ba445480fb0a2a1f3c67b83fa80f302847378021013a03ac69d8df51c5a22d473a84871b6200e403c409d801a00d46fa8079814239bc01083f1173a489420a87d30651019e32a86968043028473785311c32008467982311bea019c47b8e4480cf00840508e6f0a6238646798df504620c740f781f107c209447408d7f1cd2105c00c811b0f5a1ebc17182ed0fda1f4c10d8e8b06524e7c35d8e790a2a04a41fe81c115ed00866fa81ef1cb200846bf80671c8a08dc0f880190f5e1f4c47a925c8043019c7228021014239bc2988e190a520fc40f781ed00c237d447a80fb0fa61f543e69225107a224401a8e6905be0fec28a84f702ca38b4075892d0019019e0108e59014239bc2988e190a5207bc0f681f107f60fe428a80791bea02743018067043203fc2008b1100462d9a07fc0610c0607bc0f681f103d603fc5778b03162a046426c848e81ff018430181ef03da008c03b84e502662dac05587fe80cf09cc23a81ef03da07c4171821301fe00bc3e880770f6e019c6d8409d8a5201840508e6f0a6238646fa8515040607bc0f6874f042e086c300823105c603fc3e787cd117e1ef44488401013a38b42798da91d2102760f881eb01d62c740068dd5006a027203cc02107f60fe423a80a11cde39642988e190a5207bc0f88d7f02d201e410b821b05c6398c099867f071237d48a592ab02364f1c246807503aa100458e84c115f519fe0f781ed03e22bbc5b384e505a6100407380ab16d501e66bf83fb07f2028473785311c3214a41f881ef03da07c40f581c100f22bbc5818b11082e10047408b1510e217cc2bf81f480f309cc23a8c7700f22c746d88cc91ba905a610180a11cde14c470c83f103da07c4183831b062a39a4750827304fe36c466480671baa1edc67a91db007238b2010ce59082a0084183806102d235fa010c0a11cde39642988e190a520fc401084351d022364118823910ba39143e987d50406086441e82e3244a00d40068e6901d60b7c71683530cfe3a4246cc4151bea028473785311c3223dc72288bf03de07b40f8925d01fa0b8c28a821904360ff473c80270c062bba45fc203014239bc1f887cf0fa6471c8e08ba5117e36c446c922491ef07bc0f688f5041e4a3c07d48f585d239a246cc035007200340758e2c917f02847378223053212548f08dd5093239d41a3c047068d21766fa8e8103de07b411882391c8a086417180fa804335fc20a8e5903de07c40b480210f5a006a0b4c1f119ce391442e823102d121760f781f1117e0892010c7ed082a39640108d7f046208dc722816984320b8c6fa811b83de07c492e801b0f561f3a010cd7f082a028473783f103de07c401087ab0f52217c5d2849502d2391408d8e7510ba00d43c4411b814239bc2988e190a5207b40f584991baa2c7471680410235217640683f111163a1494f8db11572193c4634169814239bc20a81ef1afe07c401087a910be2e9424a80a11cde14c410187b10f560fc409486230d823a445dd8e851a8236c43c48035007200ec006888b24e904a629480a11cde14c470c8e690f5e1f4c0f781ed03d61c046fa87e901fa497409884f105b203ac0b48e2c814307bc0f581291c32217421384231afe23643d687af24821f7408981110a520c1c0508e59061e39a2303cd770e0102860f781f103d6104c116822f092a0a6430380a11baa02d49ab8af090bb0fec0948e191bde2172471c4b916d1217628a81ef03d63824089445590aa103a094c129084e0f02194cd4b273d04a67348df503de07b40f88d7f02521ebc3e9925d273e0b8c17485151c8a08641fd83fd043639e4301885c825311546fa81ef03e2236400c8231065204a43e98e5924ba08dc1719148865311540758e2d046204a472c823d06523a0448f8db0825304a420848d983de07c420a842500423a04118823d0486238c72c445588aa155c6ac81311d020c1c0308d7f0822105446c831d1cb1238e48c8e4491b307bc0f8823d1b8222fe74d8020916b010445a4455917e048422a48bfa5aa104420992e3084607d42f98c92916b07b40f585931d3e241a22ac557026a018419d845502a522ce1fd88af884207d2454c1ef03da37e407e48a38caa126434b460789be181a44fcbe5003521be3c487db022521760e08aee909b19743ab86a105964b4218cc3190f75212679986531e710a9615291bc903f17a42dd40838106) (ReplayFast.packedGroup 6 0x1dfe1018c4e84c7161409f871f06ba04742d5826303ea191c21b87e886f704fc3138625040614944eb8a1f155e2e141bd877f0d8e134462789c884c7161409f871f04c61fa2506c205053a1d5c15685eb124312ac0fa4283a7760e040be8b0705062cd23bfcab3155e0ea44118921124e4b3c403877f039626cc0aa89e187060d724e4c9d7156627e45278a1f03d62e141d4832b10bf0ae442f478b969e057c0ac89de814f07b40538ac5153e2aec557878b15d927061d6873e90c33b6c0ca8f10821f06cc2948a67021e25f20dbc9c5134e06dc4da476d8bce4d0c3b647bb8bd207d235ec8610f76400a250c0391ec90d0e35e86590eb21bac250834313811dce2c283b7026a17b40fa45618ac21dca4e0c73f06fe2e9c17d4143818e15bc97f8142924b0bac13a891f9986322a48dcd9304a1241e21983fb0afe00b2480c6610b5a11aa47cc485253a2dfa47bc735082123d638b841091b31b0c28948bf8b2a499c279403399f2378421a874f275e098403b80330682388205ec041017922de02382031892003245ac417250209421e2c60b0cbe0f120a5c345029522a61308435030907ee1f681fa80f3109403c489f87da4752443c0b918e602ea42ec6c31901213e0038840904309d423b8cfe8f870ed471847bb846e090c808475fa2560bb488946df9246229429b46778c1248da2b4c46b08de14d602685b884ef15a448d8276879708f478a40618cee080c03082fd87160bf21e2c4b31cbd0e565de8209139228cc51081b7874a06da030c67700c23ae431383950e0a04dc102813f0016189403781f5078a0b2c44f81bc878b221c94c43a7840a080c5e18860872b04fc2bb806f03ea17bc4438870848f03cc07a8a5280c319dc1238585078a0edc0fa855500c1091e33b8203040a04fc066868312f225cc4b88209048e0b2c16b802b072a1be4030871f112e16040b34395805625c409f8627040a080c3dd87050f8a1c5478981f502ce154421d42478cee25e41018205027e03344b8832b0d06189c12383950f761c144be871503ea17bc2f88cc1130d0e564cf86f9072a177c4c742478cee091c09f862715261eec38a81f4848f4a64340813f0df2018442e40cd85aa09a2030c6270e0a1a0c09f87150dc607d42e98395020e0c6c3af82d7059601844a28a5514a6297c4bc8a350aba1b7c1d389cd138206dc4018a51114a17ac29a84f114ad01863af82cb05aa0b5c157810703ea174c3418009040601845198a0b148e25944cf837304120cac0f886df016e27ac1d289c1011a496c6e8885080c31ddc3af82d505ae0f64157810703ea174c183868300c22ef45068a3f13de28f44a1897706e6157419581f10dbe054c4e5800f005e0ea420a83cb17de1f0c4278821039e14dc123808f169901863bb875f05ae0f64157810703ea174c34183a711521b7c0a9800f00c2033419587c3116a0dcc93648b5939227044a047c386561ddc92d88071212249c3e1877116022852066c2d505ae0f6415789ed116a24f44e38805011a4b2c066805100b206c44d1475fa5321d7c08e48b585ae0b5449e89c1138d22a600581f50c4a227e715812e910f1a041fe4395827e081410183b7108606f44bc899f12e60e541d883b304d21ddc1b9897712da25c415881eb24720cac93548718c4a397a3c5c4c70eee178c3c545698ad22ca2159c2b300223a72430cef717da3bb242fc7771c1515962b2856d17111e2e2e38565116e221c3c54811846e08e479b46778f3219dc35d88110d021d941eb885d8e3e15f42c083f48fff401c82082eb204d1dce1d187728ac3158429a46778ffe204433b862890234a641ec87628fff485c31483d90cee1d9a372c2d91ef104ee3bb813a8cf719ec3b342fd86861b9417e478186ca17a43c047e18aea13843e8c54703e91ef630586110ab11cde39b8e528f6f151c3ab87ad89c607d233fc1fd07f1180e01d8b648c0311fc0fa44a18d7a4daa247c6bd0cb24ee2194c5230f2509461f68620838312843a1416182c2012c1b384a5111505a62a281f482cb00e460141418a1218a2094cc3d00f9046e1fe811987f6138424941059d8203bc33292ec81ff150c2aa81f48143129423740798822103c438873480c7018c1f680791b6202846ea803707fa11d40f681f11c05028603c8db100c60fb40f681f107fa11d4050800b01fe380a050c3fd08ea008473d80030c4e1b1495f80ff25f23a4471685fb1ce901e603180790142008473d83fb242a10bc2198e7503ea00fc0208b611baa4afc71640a180c6041405092151ce9041603183ed27fe0fea050c0a11c8a01e40318de11d02125424c8dd523c20aa414c8e5904722d42050c07900c60fb40108e7b04060fec1fe9215082a11d42488e751d0a194c4308dd5257e474471680ed00823864734920f092a478415488191cb1018e0318e45040637d428a83ed273e04143ea8079004239ec01a80ff001a36c407780a11c5a0fcc01e8cbd1ba904168a3878481ff008473d8035007200340778e2c80c7008473d85231d1637d428a807903de07b40f882f1020a1f443e987d50f6e204403880ff1d0233e421a8475014236c464180631d0a00ec5bf8e7481ff08c40308239045a396203ccd7f07da008473d81ef03da07c403c85151bea03f43e787d30faa1eac912801b082a02846d880370072))) (q (ReplayFast.packedGroup 6 0x80c1e6930080bb017402f8a1e929f18949be41718c4e18940b981710e8d250e26d802d0c4a1a34004807f040a080c135894102ce253c4a149658c4a209434c494f9e3a3b6c3d18f509283136c26f802f128225c2317c62f15ba18c454e462f8c5e18cc54d4143866a050a4a1c20504063d2c6038f28928313646298c389163269450780f312e519b6501866d13d9017e02e805f1349017602e80591161017649b805d136524264a382d912912306313862502e62302458c05f129d0dee1bd88b080bf2c2402f894091c3250400989728047081410182d30046099a28dc6270a3523060b88744916328ac3348a3090af0b141668d0309b634fa1aac39706a92136102862509be186c34e483b86164c6a401c49d0b82356a3ffc4ab0012189405d84eb0d39038625580090546038405d477f8efe272c04889388eff026404789428ebf13a4637463d827e0814101863d01991ce627584e7005d1b7e00480b709be02fa35ac0090c4a20949ec466f8c4a136426e86888c370b2415645f9840a30ac30d85f8821f043c533896c8c3708dc61245f9840a080c615905b047a41922fac64909ce19122f1c2050406178c11e82431f61178e10282031f6e08dc7dd45d5a74a21422e3c5c705d20bac81a45c7a23a40122dfc2030ffe1d7c10182e90ffd16de21793da8b57160c1fd459b807e453a1ddc4eb0d31098e1f890b724ad06de15e8dae824b0ba480d40a78a2a3782037c6270e0a4a0c09f80a7024a01bc4ee81b713b6098c2f5839d8e2e0fea131c55d13d6177c31386250e421d1c4ef838507560d742df84f1108605542cd8107265a22c20dbc125014e4a0c00586e30afa06dc46c8526836f15f42f5839c80df04940539283027e189c382800b0e42098c1d88843020e04bc2c285ab077606dc2f5876f03ea128c0378ac9254a0554337406f801604bc2c2813f0c3601ba0dbc6270e0a4a0c09f80a7024a098c00583b1108604bc2c285ab0776041c31287210e8e23641c2835d02aa19bc0db45ab8762210c08386270c4a1c8426181f50bd61d1c1c2835d05ea11240aa866f15ca135c4b243bb8c4e1c14941813f04c60ec4421810703d6029c312872107761d1c1c2835d089205543378acf15b62b942ae85bf0efa17521ddc00b0c4e145428792830e0a04fc13183b1108604bc2c28107170a07ac09280a70e421ce42f5876f03ea137425185b702aa19bc3bf8acf15162b942e3855d07361df45714263824a4a0c053813f0c4e1c14005862504c60f341c288430e8e04bc2f58585073b1c5c1ce4263824a029c1319282873b1dbc1fc43958e2e3ad2131c29d09ba018438986ad0ed106de56486e30a4d049694180a7027e189c3828625024a1d1c1c286a108921d5a092c6270e0a189409283b10d410496053873904064a0c17e813f0c4e1c1410287211086041c0928263170a06dc426800904062afc52f89c514160e443ab86830892291c05f839501323eca0dbc263014e4a0c31387050e4206dc4e28391077506de5c286270e0a04fc42181070cde0ea44708155124e201c0e78085032e239c0db426384064a0c05382fd027e189c382800b00121c8409189dd13d626844e6839d0bbe0e443b8811d123a098c4e383bb85861d5a131c2af0eee0e7448481f115f20eec49c82d713c504963138705250604fc42180a70e721c840838125001604bc94186270e0a081400487e9004a1ad2092c125159e27ac5458abf154617841cd81590802157c0e58537114a200a092c2630bc6049453785ab13a9178e4ee8a7b0b5705643374125801600242af8125024627641ce84010dbe1dc2092c55f0cde23840ac892314ea22946ce40a7a50604fc313870500161894390873f0e7a0eac4218107025e1614053876f024a05f42d582630bea178c54f8acd13ce2aec2af84010dbe23822fac9a11372098c5d189b111c2157c36f417d82fa2782131c5f504c5178e09286250c4e1cf4941800b0e0a04fc39f83ab108604bc2c280a70ede1c842e885ab1076098e2fc85df0bc6098c54b483ba5061894313873f0e7a1c141d5800b027e210c0978585014e1dbc2d585d103da04943bb8107040a1c8441d884d875223844938807039e0214426483b93ba276441d89d48b571dbc09f862704e216ac1ae837f10ae1c7c1f986f090af18ec3ab41258c4a189c39e928300161c1409f873f0756210c0978585014e1dbc0838acf13d62bb455f85e103d61de442b835d27760f641b4837f070628cc52f89c50ba220ec5518b0b14160cac10488c1024a0fcc56448c18cc619ac572863b1c4920ee2af8401098e20ea42bc7790ede2afc2d5817d04e207d44e28aa3098617442af840110774d3c42b477f93ae2acc337cb8507522e1a1bdc66d0cde2b82131cab513b22afc2af88c0814f1894941813f0c4e1cfc38283ab0016210c0978585014e31ec131861b0e3d0a0e3598a0c84c71894313873f0e0a0eac941813f1086148c63d40a78e424a0c31286270e7e1c141d5813f1086041c39e828310760dec347800b025e16141028009014e3854131835d07b2283494c84dd09d61ad605c884c84c716ac0fa85b107f1029e09f86250c4e1cfc39e82830b0a1c7c293877f04c60f6450686b30c7607d454a8a1b153e29342f58383136203e402f866f0d9e029a131c585027e1c7c08e86b504c5) (q (ReplayFast.packedGroup 6 0x1ba41fd4017802e0164070caff01ab189c312873e80b301642e3855900de080c06a80e10306091c05283431ec2407c13a9002814b00b41028203033e190c052826b0695067e1028203027e15dc0cf418381c203542e3802d00de17c410282030ae607d40c183f909162a6c09f819fa7de1c7a0c1c06f0be215cc0fa80e100b209cc00b85c70c4e18940c18a9b0dc61cf435a873a81c3171c03785f101c215cc50c81f481c3171c1fd40d5802e171c03785f100120f440f280d5059602ec26e82c081ab005c1ec806f0be20f440f2805904e6171c06a8a9b0aee03840fa41998dc60fea06ac06f0c4a060c34589b707f502960168205040628cc32486bd10f9016600b85c700de17c410180590522029406a83d105a207945158a2f01a307d426c866f148e253c0cf405980b2005c2e3802d14362694470819901a227b450d820300d23bc407a8a230dce1924516863310c106664588ef0830701bc31287590686499434585730f590356313862504060a4415a8b2d0eba1cfa02cc0170b8e00b40f7855900de17c4313820504061c844be89831266259c02c89730522198c052897906460dd406a82b5165a0f5c3ae897f04ce266c1cb89710ef219f415f8eba81ab0abc16682c505a225c43e281bf13290296101838702ae0a3202cc983126613544b3802d03de016405280d112e2059c19280d481a30814101833f02ae099a052c93312ce016415d898309aa00b40f78979034e059c4b880a5251a0f3c1eb813f03ca399c4cb808512fe1dec06892cb033102961ec8e670dca25fa00bc5c7005a156403785f1040a080c0aa80a5027e15dc0fa8143002e25f4499896712f20c8c1ba818304e60aec02c81a702ce25c431e826704d60b1c4ca83d90c5625dc3be839f11de2394123866b0dc628fa0c1c0170b8e02940a1806f0aee080c4b982910de61d640cf40178b8e02940a1806f0aee00b42ac80170de6067c37182470305067e09f802d0e3e067c3418b3d0c8d067e01682031436283c47088968307081410187590e260a4413583a713d9050e10182fd0de5005e2f8857703ea130c09f802d03de005c5268a4913522514169832700b203566b880d4802f04fc0aa802d002e050c4d880591299050e2f8857703ea09cc02e84d909c60dcc19684c303de192c2b68143002601647978193136a26f418590dd1389050e1b98155126e25644a880f30efa4054484818312aa17142eb927b0345005e1b9832d005a0814101819f0c96069c00b8013127a24dc13380f3055e050a0d3c2031e5e3b4c1748ed0833f0dcc196820514c626c44a680f30576050e6d190151ebe0c2c47740a582aa171c01685590c4e08141018721033e14941bc8a3304d60b541eb833f0c560ad41be80a5153a260c53189b1129a293402c80f3202a050c7af40a58ab2171c3908155033e14941bc802d14660cfc102820304d618ac31382d507ae0ad41be81a7132e256c4df8aa914b60aec05241a78ab2171c016872102aa067c292837914660c8419f8205040609ac315862705aa0f5c15a837d0c9607bc3bd856b0b9a1e7c499897905760d544bf81831322069c4cf479f802624dc4a280f3202a064c0a1c30f0285192e4be89471356292407988268b9b064c797856b0ef607bc2e6893312ce135406a45cd861e492a1bec02d040a080c5098a2d143622c4507897311c23bb47778ef305d60c3c3cf4379805a07bc1018a0513e627dc4b8893d13461dec19a801309aa03544f6837d0521035610283790576016406a8ed510763b621bec6630d061a1450389f90b9a0df433e805b0c9514960cf85c7005a189c31282030462059c32489a1152e2aa431989b1129a016c02c85251656286a554c20312b626fc02d805915562cac5164a978b8e00b4118864902ce3cda0cfc5c7005a15643218a9b0cc62a5c102802d0406190c13589f313ee25c449e8b451406004c6448f2b1e7e23a418792fb033d2a6e102802d0406190c1358291153627dc4b889ed127a2d144d1801300b23b6a54dc643005a2a5e0b38a958c5e3cda4d0c20504062682523c205005a080c321826b00de189c3128689129e1a343ae82b5079221f435e8247136f28fc25d496d833a1a72123c9b7048e26a22e3c06f0be216c22acc06f0be215642d8c5750b6207d22acc06f0c2604ac10283b3063e17c44b683d71c6a28bc0fa85c70ab23b042918a3fa7b61da22e3c4a9081d01be4d9806f03ea3ae494141c58b8e46240e2910e947b080c034898f132e25e44c1899b130e1b2c20085c7231128ce1028203251a09ac16a864285a7003c00b801313e22514169928c9463105c4fb49fd8c4a27f434d41ef83e207bc4994a2b80120b3c16280ba93fb189c312868305a20a0439f49e7801218941518dfc848f26dc123897893c30ed44e443af9d7207d2037c9e100de189c10286250bda279c39e83af070a479c1ae498b82ce24f461f897084ef25c44f889fd04ee281a4a9c98b13fa00444a9487d8c9200c4101897113e227dc5a2893d002621f2508c6270eb21bb2506c6270df927ae25b8e128cd726544b9866b133519b633689f893cf189c31285ed0e8d26de5aa89b71315278609f928293b70814101889702721af24e4c6250d4126e6312869c9367388c4b249a19daa36fc769496d87ae0f3c31386250e7e1cf40c1835c80bf) (ReplayFast.packedGroup 6 0x5e0b8811f002e049c08f8077010a01bc31281f501aa0a0403ac205055d005e08f81af00ee021403a817d002e01bc10284e30f7607d40cf80d5091e21c40d387fb055e03420d3cde1086a1b8c324411f835e1d5a03bc06f034e05f400b806f040a002431280770eae138c0fa87bb01aa0a3c14084b1091e0eb408f82cb03060ab203bc01700de0024312807703060ad45c881f107f10ad6004801700ee02fc155818313ce01bc39084eb03ea174c2f480d5056a0d7408e8155027e0d6203bc06f040a189403b81f501aa2e4414082af875a2d2203bc17d00ee499431286990c4a002423784eb00fe0aba168c2fb0ddd0abe1018fb31f823f1c3d18f588507189434e84eb01a10a062f786a0839b09d47e34075802e01bc10280090c4a080c03a85ef03ea0b4426e869b058e46dc13481fd0a3a05f203ac17d002e01bc00486250e421a8434c82c70c7a0a040fa85d30bd2035415a828f091e0aec1d6835d023a397c042818302aa09940e6930700ea0d52140c6250d321a84102800904060b4463491b7019905f60be8171055e005c037862505061a842f7832282fb05c4157801702fa0a0c147832282fb0abc163817d255605c41578283050204fc19c82c482fb0f340be434b869629743648a5a8647002431281f505a20c8c15dc20505750b4625583bb03050aee1d68b74851f01bc31285ef056a0aec14742838c4a189c3a380d5055e081410181f505a20f341ec83d7050609a2157c20300d20aba1acc1cd06ab275c5598d3910450abe03b801700de08143128721055e07f41aa860b0ba617a40cf80d5056a2e443508769075a0b2c22f8681023a0d7415680610642055404281cd06b2293a0e6c37306d607344028807111e249c3b88abf093a2b6a1b9c9d913be170424e843f093e22321b5c1eb077a0ea41d08abf15d62b6c53684c510060cec2b7899e86b3275c50f8ab313f207ac1b983a910bd0d5603785b1055d0d2e3678a5c868700bc39c80df10990c8e34d82d389ba1a82168c0770c4e189439f87690d5e1a6426c868c858b189c37f428f802e01bc00580090bd20a3a15dc3ad0d410ad60cf838501a905f61c8817c81c3137c26c84dd01c10abe037800b07f615cc29383f909f60d643db428f97c60352146c5e7039d07c62ba84e903e9035603786270c4a17a43a340b7954e07d203bc06f0c4a035403b81fd0aea13a40fa819f0d061a6203bc0b701aa01dc1fc40d580de2a9c06a41e581a23b920a1c62f16890356139806f0a52080c06a87490d060e3c0a1829d05320b14147845f0eb212540fe8b6d0c8e190c118870703e2064c307914d03ca458a0f8c1f10c1e064a0f8c2032201079617586d3179506be03781a783fa17bc5b9414381aa1a0c00b8205001218940a18183033a1a6a0c1c0b9097e24820a1c0d50d06189c31283cf00be1a6c3ac83b10e3e1bfa06ac0b70012080c0cf81f501aa138c62e807d071a1abc14740d5833e07d405b8017040a002431280d500be050c26c80b912d905f631386250e7a05f439f41438012080c05b819f01aa01f41c6828f058a0a7206ac62507ca1a2205bc0170c4e0814004862504060a4405b86850d0e067c0c180d503ea19bc05c869d1382067206ac183016e080c148868702861a1403785730aee01640378579005a15dc06a41a38a7e07d20cfc06f0c4e18942f4873c8307080c14880b70d0e189c31282cf165a1cfa06aca1101a9050e03786270c4a0d9439e40d5840a080c321826b10fa262c54a40b7816e1a0c1688b2d01a902de1018291002e01bc313800b00121894344838f056a0f4405b85e90e8e0d74686818881a31dfc4ec8951011a28ea05bc20305221894344838f028601bc05b81f50aee15e42ba81b1148d02de1018291129e189c3128689071e0ad41e482cd055e0f4400b80cf0012050c05b866304e6130c3088183277606bc0cf81a3034e06fc0f280d1127225644a281eb07361df415d40d1802e1dfc331806f03e203441cd808d134e28d45218a3b06ea0cac0fe88e50c6228e2068c01700de1c844f189cd13b21df40fe80d106aa42f44e741e5851a07c40f289e3139627343be839905770cac1b588750d4d0a3649c8159126d07960ac8b0c837f27444a4808d146d069e77288570bc5068e4e3893d13de27e450189f113ea268c046836b02b2173c02d852e833f10bc017418384060a4431386250d120e3c15a83df019e27f20b8caa700dd055e102861a802f01bc2f880170c2215d4160414384060e3c0bd4017802e01bc2f8875f03e9029627483f8802f01bc2e3801702424dfc0378579005e053200bc01702e20292070c02d040a080c32184ed04d625043178942814b005c47380170b8e230403786270c4a06ac61d87450f020fe200bc5c7005a156403785f10c4e0024101801700a201f403d80e10306055c37880a505a21a14271828f1c4a07d41eb8577167a1922052c247014a0abc166814282af055c037418381c2002400b807b00fa01442e3855900de17c41018683071e1a1c14782af059a050c0abc48d0975050e323802d040a080c12386bd12e227cc50189f7127a159419384d30f7d0386004801700f601f42e3820301c21d2417e868702ae2582070c06f0be2080c070814300b215cc1f2815718b1016631382030dd601a200bc20300b201a402c85c7002e)))) (q (q (ReplayFast.packedGroup 6 0x82e21780df005904f6370854f26fd024613a82f10ce9023e370855100b60fbc1f6854b0a8e153c29d8333234a46847ea813d0a4610648d181f50ec21d2c21783f9091e139455e8963011e024423d89e8827b04f408dc05b023504f6370855100b60fbc1f6854b0a8e153c29d8333234a46847ea879f23461d2c09e841903ea1d8456383f7085a082c0d384d1157a258c364809108f71f0c522441987da0fbc7a291a1234a468c3a593610ec21dfc816413d87de0fb402d86e10a9646842a891a50a8e14ec3cf91a30e960ccc2a78051001e1e8c27d81f50ec240b49bf84c3091a10bc56c899d15622a8409e85c1083221b423d47a38cfe0fea3cfc5231b7609c41fd4799891a0fe23c0c203040a09aa3bfc13913391dee3ef93648dc30fbc1f683f1233e374c0d1455187e20fbc2a885d722cd1b666e981f48d931b64047895d0d92258a36cc9e50d9227a22a8c4650b31068e2a881a28d9b0fb48ad467f885e07d22ebc6c5002e48fa1f4c01707d1171e30089010db20fe22ccc0171c0215c61f683ef22b5131600b8d8e8917005c9d940e9910e03a475e83d11c6d08062c482008383005c414405b80b62a9c0e0848b0aa207d20e0c05b154e0fe4210816900b60704205c3ef07e2459a0e0c65b03e612140e0824108d6102c5bf405b80b6126e1f685c6822717a42f7846a8143012c050405b80b612141fe84fb0ef607f45bf405b80b6044c24585b707fa0fb41f7936108f3041c1994113954e1f4202dc3ed07de40b41f783ed0a8e016c55381f50b6e3d1409c833281fb02bc0ca89ae80b70fb41f7902d154e016c24587d080b70ff44c2805b0e0e0fbc1f68ea51d5219fc262866307de0fc41f685290a2a13fc27d84fd132617042eb84791102220c44c88ad10b2126c2cc808502aa044c07e89690f9e06ac2b8815f882a1412089c15502b6057c4b786e11301016e1f783ed0cc626643bf91a30d9a145427d89930f0226143cc805b1312044c3ec87cd19d6461202dc3ed07de2a9c0fe85ef0a0a07d47c584df00b624d23ccc98509f6264c28a866301fa1f3c3ed81130cff19fc4c441138b820fbc1f883ed0a52175c262847911022264456849b0b320ccc0da81128f0326643bf86cd09160fcc2a382c08d9b0fbc1f691a3131a1b24366899d12f60ff42488d351f1634347608969032a436a3bfc6bf0a461bac1fe83ed07de2a9c248848b1f1634343dd89690652065498c477d8d7e32023bdc65b090a11aa2a0c54103e91dc636281f5057a1524289476d8ca62d923b1c35320451d7e01b8ed689f313e490d93648c3f18fc30f439380d20e4a3aec2751efd1d668bb874b22e91d168b985358ca245da12bc257199e1d52257c5a103e91196257848516321192240c48103e912be257840f0e8a0f141804465895e197c235846508de2fcc2f485348eaf38947ed83d918d511963a284af0cbe11942358485095e103c32f846508d6138472f4465895e103c5f985750cbe169c2324755847a18da0e6cf59039a3eca3a3c40f0826154c1384745895e2e3239ec007023a310422e473b849a093c08e4739849a093c22e86f385f20472374cd5f084a307a08ace7f027210546f7811482c3121447c83fd02c2149a373c64f0dfa2fe446242458afe04c2063c56f24fa1f940638245028d1b966388d4d23951b8e32a88ce87bf0f7c6058d4289ab0fbc26a46d38a52181a367c03f09320ef235ac6551ef91a9e00b87988d134a5c6b943f7891a0fda0f1c5f10242078a343c5790f7502c61d680b08277157c09d4683867e29620e5c5e5039519f602480be84cf0ce413343e788660fea08bc65707cd025e244894a812b2f64269409387da024c4b581171a161f7404b922481270fb404988690812026404a8c3081271e6c3f18093237519de90a93c7157215ec25ac4b503e919ae290853b0a15199e4ab81148ccb108c5fe464b836a00f409c886e8c630fc45bd92948c5f194c1a9874b0b2e33a2035c06b0ec5186e243894a8bf712cc0fa45e39a56007a2ecc7d52641173e0388cdf1b0d17361a291b48a3b00e428e45c787e245722acc2390ab116c61748fd91bb115662ac8dd88adb125406a456b9c0a37622b2ccd72529158628c89028ab320bc409453f80822d92297c5932529149671381028a3b09d48e944ed97ea34b226ac03f0f29134e17583de8997005c9b644b18be6078224fc007026112761d9926e891f136422ac4550e6911de2ec877088cf1e942dd445f9eda3de41a98f8688ab17bc6da44458e522d1c3aa441f96ee09f2202c4e70c760182133c2c70452099a1f2d2d5084e11521efc243041d0f1e36083c6877b0fb49fe40e189b603821ddc3a90ed90ed62ef8560874f0fc433343a1808217ea1cfc657080905b61f8816c871f195449f437d87da47ca1a5c51506950ace26582b286f30104707437581de19921b9c5eb08cd0dae2c092d6851b0ea4146435d8cee1dba1acc6bb1c290d560758a8e864717ac66842b58af609c2010c0211cf5018e0318e6e855f0fbc222428f87da2f1a140c7130d761bac1c5933e835f03ac09741a789d2009c9bc419f823a09fc12d821682fb105c11e841f1a8505c6869830f2175049e38286ff0f7a17c408fc57703e9035600382a9017d03461f8865108ee00ec5d840778bd6116c2da80ef19a101be1da83b10259) (q (ReplayFast.packedGroup 6 0x1f2423182030a4201a42e893dc87a7005c101848107b613f422f829127ad0bf607a8533002e02bc10280090c4a11c41e9862d14fe15448998209802a005c313820315b61bf4382872b0e4a0c1c56b887305fa289c52b820905b918b607a85090a6618bc85f43d381ea002431f83d30c5918fe312800901ea11cc2948509092a14cc85f862f24324542317c59522a118b607a85090a66005c05790cf08c6461c2ca8a7e8a13189c00580090c4a14222ccc4b908c515c600b8c6681f3005c0578a87153e100423140f794ea2afc3928aba81eb453c2b88f2f0a66005c2cc85bd0c7e154407a80f706b218ba07bc205040609ac60e8a0081eb14cc31f862f202a03d452b80f701f226ec95583d907ae0e349468a270412280207cc017015e08140798991196e04846c8878b068a42cc11b8a0081ef295c3138ac10dde1bc407b80f90fd2239c4b340f5802e02bc53f8533040618b45608adb0e4a2b5c47382fd13762d4c07a89908c5b005c10a93e115ad16662b885330c4e002c10180030a3e148c034862d0aa2166480a462d840601a400b800b0b7617b42f480b3029a17444e68a5512f2042c83945d1a36615422b8c533002e02bc2a88571229e174431f862d14fd18fe2c8859721a118b62a88571229e174429986550c5a42fc98b9151191e0814899801725aa0a3c231462f8a66080c03491b314ae18b62c8859721891746299800b04060ca480a80690b3316648d98a570e5a297a2ccc533002e02bc53f8a4b0b2e0bc486b4571802e002c2de85bb0bd22d7c18885990ae2453a2ccc20300d2005c0578463038a292a2b8c5330caa081485f9133262e0a3a2a8c20321fd15260f0812e8a67005c8ac450d8d861426288823f11b1141e102877c89fb45549ac90c889d700fc5ee44b5802a4752252c4750a2a115c92180a289370bac317448f8512045a212c1d503e9106637e8d630e09102e1d8869e8253011c09443f781de4b1464243f18cbe11ac1f7c4a30bf50fb60a081f789ce2dfa0f6c35305bd050632d836e81fb129425a40bb87f20ff449d83e10af610ea047c4eb0175005600a808f028207dc1fe80fd0cbe00540f6849b0b32147c1cf836f0d5e47b21b2c0470e3907b61f883ed03d903f61f883ed01fa07b6291915c81fb166432f801507e20fb40f691a723564624642851f21c605a481a8353008e3e3c0d580fc83db197c00a83ed0936321428f81690ec2011c0d58463015e2a244d781ed09fa1d2c87081951f1907de0a0808f002a197c24d833303ee10bc25785fb08d50d8625781f508e2044c00385128667147c67141698cbe11bc23884a3095d05062b8808f811e07dc2108015028205a497781f483ef00541fc41418a3e108c1fa40b3816604d2047c4650815005604781410ae2152c00a814108260ccc2f581f708210cce36184d90a160fcc47b42bd83fa0fea00ac015011e1d4415e4015802a1364199808f028212fc38d862d06c2143c9498627257e023a1b0c015011e002c284923f00ed0af600a84d9097e07d200ac015011f0504205405b857a1faa00ac05b002a104a02dc3ef02821b3200ac3610a7a15240fa83610a9a1524212808f0aa2016c0a083ef07da1384272802f1e8a0054194884f186e16ea1b0c14107de0fb41b0836521190d861b08365971a1d0c199436188320fdc1b084e11b8e123a1b0c42506ca0d82247c05b02820fbc1f691a10aa246948d1874b0ec224bc95f4419811e154402d814107e6148c20c8e1706c10fde212855100b605041b2836107ee119c247436586ca123e3618510884b15440a083ef07da141c27f80ed07f603bc27085750666109421a918521b63d148d2902d211a05341a981391326260461d896902b64aa44b7401587da0fbc2a891a5011e46848d187610e96258c550801514110c0628f84ae8283123c1808413028111ee4398aad0ecd07b681990370e9640d20a0c48f0602126c964848703562e2c24283f107da0504364850d015e1d8428f83f30c02174c2318a7714fa26bc5448a7103da1de42e8855f098e22ac452853288c711ec8a6414189361184231800b02810e1e71e838688c7118c24384850c7d0e1e1c382928a1b143428580070c4611ca180c4b306011b2629186bf0a151ade71282d70ead18fe1f6800d04062f04148892a86030c041f883ed091e116c300915d0a3e18b6361850a89fb3e440ca90e4895b0c3c35b4301895a123c180841089a3086c04f9322891f023c02d83ed090e11fc1b08333084a123c13982171781123e23f836106ca15d430085f1091e130c19984250aa202bc1f690c1229a4ad450b8a8113a631dc0ad89ae8987121c02680ef0c59123e23f83610666109424d433386660d842ba860100b60f1223dd2b521810e4e74b829107250cce1b0857506650d8639a840f07f615cc0fa83f107da151c8ae408f811e17bc1b0847983fa0b021b0c825011f2a9c02d808f06c211e4300847f0f76197c959800917220b5494c86290c7e13f41fd4361811e11e432f846b09f60d820b4c53902d111e604784650935082e1668cb2823707f49e3408f8dc214ec370808f02360ff424687d08237023c08d413d87ba1d0c0fa408f841604f404786e10aa2016c291847902d20f743a1447987de0fb420c908c84171b841f783ed08f104f6553808f027a082c199c7d10dc1) (ReplayFast.packedGroup 6 0x3de251815a811b005c05780990ae2023453f810901ee3eac2a881bf01f2137c156408d802a042404c857101ee125407a80170c4e002c101819302a20ab426f808d109614a486190a1219a072c32a8c631a660b2c3a084631b560942046c0990ae23eac2a889df148202344aa41518132005c2cc809901f2056420a815082b3026424a8017174a218c86190cd0aa221e432a8c6308b105460c98017013203e42f7857104060fe485090cd0aa2082209dc5511481042607b8099092a005c005820505321aa48db810902a21ff4231819302760ab42f7892d060e18640cb82f5169a105401780b28277005c04c857109b20564552813b2199056623a81c70131054625c84a7055904ee07a80170c4e002c101872d0e5242842a88aed0a2208540e58a5e8213081404c8695002e1aa42b880af001600243128203024629fc5458a8303d6176c1d4815108ea170426781090276252420f827d0e4623a454388890ece11f402880ce82a3005c057809914e6136415680f90bf904ee54584df05e60ab453785ef027629ea084c0170cc619a43b38a8681ef03d404c8017015e0424141857102a214cc53f8353104a0ab42f9878b13764abc07b8158855b07d426085790b061042141c099021204840adc7750bf5048600b80090c4a182c2dc92d88213026400b862700164c2c07c81f50212128c2dd41098132189c005930b01f207d426c8017015e0024312820325b21444090878b02a204240ac8215255e0d04970866f135a26944e184fc82b3292c4e6816314ad054607a8017015e080c99b910d2206165c53f410981ea005c05782e902120d4c53f85972031042600b902281f3189c0058e72813303d400b8203021203e40a88099266e0d4c0ad83b513b205644da92af14a203de17490228133054404c80f9002e03dc2de8551156d03de00b90cd0406428407a80af16c2072c528821501ed072e1748ff482a3042400b815108c603e407a81cb1f56126486141cb802e0d4c8b784991f95054604c80f916be104c2f8855307b5026600a80f90212026409b80f5002e080c0e58151266e0d4c0c9916f1f96318c24c92b5081e103420a81f5085210ac40885e317c105460e5801701f216ec04c862700160ab4985812103ea03e40848099002e3eac861849908c6103c960842b050646dc0a842ad839603e40848017218a15447d590c318c612642318c8f0825072e00b80f90b76056c55b8109219a1cb455f415b956e03e4084809902c6154409089d8829f138c34c41098c4a1a843128009029e11cc23780990d32042427186868213189c084414f8c4e053c31789c902130424382414f8132158c2bc8017015e29fc53a800b00120ab409185e5151627241d491b72472249c403814f020e081435483a9002e02bc0e5815b0c69158e00b80af0016189c28985d0855b005c05783b514fe02642a881218c4e002c31681210a2502663128099055a1a821dac0170bda16ea156c00b040a18940378b8283bf1a84084c2050c4a1aa48db84490d31026607c8017015e002c00481df09de18b4156879714ea048c0848a7f0c5e29ec545810b0ac60ed451b80991f450ed630c83b514c104260058009002e02bc316812314ea042451b80991f963eac2cb8fc0821316240058009002e02bc3168123040a1aa430c8a61021218fc00590511f3e126447e904e8c7f1e2c31ad2ab135913ee00b9077209a165c84042ad83be18b407c80f5002e002c15685890596272430c8193061e29944e78163218613ec7d54619840a18fa27dc8fd0932118a165c0f5002e41341a99080855b077c31680f909f63e8c30c862f156e277c156809914810ab63128699236e081435480f5002e02bc10182cb08920ab48d48c0c8c5f005c40f46199f46077c27780f9002e0814312841308c6272435491b70d32112430c849920ed18660058009156a186455f89870ac60ed227dc1df0c5a03e407a8017040a189431785bb0c1617a431a84fb08b518fe0de92d08c5f077c31682050c4a26444ef810909f629a2316c627001630b4691851283bf03e41ed89e103bd0f6e00b85bd015e0f6c2e845fd802e02bc2de85d194fe154600b853316264332299c801002e2c6a1edc0170b7a03d41ed835322de45dc8408fcb0b2606d44ef43db8326005c2de80f5040a4314866904d21863eac2c8830f156e277c5348099037a2c8207cc0f907b513ee0de92d10d410f6e00b80090c4a316c313820513921aa48db83db0d31116e533830f021e2e621edc4490e0903e6312800908e611bc2d086010c4e002c07c850f0afa1bf217ecb7914c903e6312800908e616845b78b7081eb005c17e83db002e0bf407a86270016283407c85eb094616e415ad30f03e903e600b80af01f203d4004862508de080c24384850522285487f915504ea3de207cc62708b613ec2a886fd001203d4312846f056a182c2998017192a0b2c2e880f900c21a04389876081f3104c00b80af01f203da2e8c63b090a1ae207cc01708c6174439280f9159917465678401154515464e484fb88b6005c17e83230bd6002c31385b90a1e0f4c1fc445b85fa005c1edc627001617a42dc84fb00050f4e26d85fc856b005c17e85b90016189c28787c908c6154407a820308b60ad42e8848107b60f4c27e845f052209d45d745d1802e0bf400586270a1e))) (q (ReplayFast.packedGroup 6 0x27cc08482cb0e8e118c62f8ce70a52037c012812e8213023c14c8193018e005c31381071086088497a813f103a118c8f286fc8133064c063801301ea07742f882cb01320c3c4f940e1811e0aac00940b793f20024312846f13f602a4304808f0532064c06380f5002e03841a9916f087e010405b40e1811e0a640c980c7002e430c21f8443016f2d4450084630c5e2b7a054c10f0152034c0c9823901ea023c14c88dd102e47bc6ec80c7002e1d8c00a80a901a6043c0c98239011e0a6442980e1002e43340c980a901a6043c11c80b7018e0024312872f0caa280486185b908de2dbc13840e1832602a4069810f047202dc04780130556031c00b840f13ee118c3b58bd706860b02008c02b01be262c06380170af62dbc4a981210b7213c450089910022255206fc0c701ea005c08440b78152023c00982ab0546064c06380f500160814101826906720d1405b8da50262053a05bc0b7040a023c00982a30152080c134834506721e0411882ab0532064c06380170016002430a80df08c602e401682231b4a10548f2881c815302a463481f4815302a404780e1027618f431386fd0dfe150c33c413b8e32190a070c6270406160421c857504ce1c02054c627015204fc2fa864902de07d2054c08f00260aac15180c7002e00243128203023a04ec05481bd03ea1acc69f84e11836033c14884fd01c219b20dec1bd0e3219220dec6270b0205be2ba86fc8277023c00982ab0016081400480b902de07d409d831f0a861c6409785830c9105be2748d3e82771c6409d414f88b60b2a09dc64903e224b2070c193018e03d400b810f047208dc06986450c8e16040fa84370211034e06380f5002e431c1a9917c811f1894047869d01a603840098017097e12dc2dc813a81a7031c0708121092a053c0098085002e0e6415b84bd097e12dc23185b9021e0a6c2a888351062359c90c858d100e237c29681cf13be02ac4aa84d7151a09f4069816f04ea163a087c0c701ea005c101810e81c3004c00b8627001603e40df801701c2004a0a7c013002e06f40a781c701c303f42848b6f01c1071e00b81bd029e03e40098627001606fe2b8884b0a2215cc490414f811e053c0dec08f1371053e0098017097e12dc2dc855115a5023e312808f0d41043e99b90a080b30e2c02c408f8026023c0a781f5021e28342ba873482b712f4231414f802600240a784bf017d053e3128e2a811f002426e808e821f18f400980090ffe043c05f84bf0e2e048e75a81f4821f004c3ff80c701ea005c3128e2b03ea16142c080310d4202ac4c5810997c23c2a063c017015e031c53080130c4e002c004862515161c1437f877702120e8c09f8a3705460aac08e8369021e02a40f180b512921e5c53a8699247618f44fa81ef064e24a415f8c74821f005c0578a8b021228dc06386270dfe1c142bb8a610746004c04280f50016002409181830bce02b491c8a75124e201c0c9830f0349031e009808501ea005c057800b040a00240a783b90786043c542815b0c262a2c09181090bce28dc91c82ab1246249c93e8807051a041c18f867906760cdc4fa87971496031c176874c821f005c057810f1515056e3138bc4829f005c057814f151505662ee84010492229c29b414f8026021407a8017015e189c005820500121ddc0848a370556043c54286fd0c26048c0f585e7075248e44918927123a49f4403828d020e0c7c190833b066e21443cb8a4b05ce1d32087c013002e02bc0848a3705560c1c042800b001204fc37c884314f6041c2ef810f03ba048c1d49344821f004c00b862700160024312810f0a26143c2dd857d01fa11bc0a784ae821f004c6118017015e29ec08482050b7229fc0f486051a9e46ec40d91e3021e07d4255896514ea139c2008a6e821f03d400b80af0afa1c5453c84f10b7e0b6a084c0130c4a0a643ff86a1097e07d41ca8013097e189c23c86fc8133081431383b3011b1bf409f831e8027023404c801309460c0a046c013013212cc00980990016189c046850f07a6005c28480e186460fe2046c0150212002c04681e10132125400b80af0b7203840878463024214c456589dd02c6102486691c70e5e231a090c0f5002e43141a99176821f002c004815b0f2d038610280e10132023400581e1002604840fa810f037a18643128009002e16e423880af0596121c17781bf1f45043e313870d073a1c02085ca67021e263a084cbf30025038604680990016071c00980e10a9e0482070c303013101be2e482248027023404c800b0212042c3058ec9002601bc09740138132023408584db09be04240c9860b1d9203d430c801302b214a422d406f80160814037812d033a1be407041598132042408584a709b6137c14c808d092a03d400b80af0c32004c1878a6116ae118a085c09906060264084808d0c4e002c08585f3025e054630c87048217056404c4109811a02640058109021605440e3c4b1025d05462f785410981042e084809908aa005c04c808d021205442b886270016212c2a889911596042c0ac85f313bd056e53d810b0245056631384c1034623d437e4151813215c400b80af059613ec53f4013805a005c057800b00120b2c780879714de004c4a441098132137407bc6250d35023604c8625011a17cc76480f7055a137434d40f781ee0262046c099011a) (q (ReplayFast.packedGroup 6 0x4e44c7406d81be064c7518f3a80b3189c71a86fc805b0b1418380f900c201740088627001218940ea81d1025607d42098315005a1bac2c38059082a02dc0369021048e05cc23981932042017406680df05d23a8c5288eeb1e8e12647a640df8406442a066d189231a1b3c7e8406d805a0184162831500b202dc00880f903aa07d409585870c4e1bac1d981d100ba08143128203001e10e48bd80df0d3a0334015806d05ae047494c81a90cc6091c58f82770472402206fc157032e00aa016c0f9002207540fa82030af62c141628315002203e40ea81f50ab60174095841303a20ecc0308627040a080c3768a3d01be1aa40ab8449032e00b44c58143112e042a06fc05d058a03e4095841300c2189c3768a3d002207540fa855b03a2041c31282030d3a037c01880f50ff60cc40b38145112e1f9c5288a35128a4b2c15940df80ba0b1407c812b0826018431386ed147a0c5400881d503ea156c0e8810707660554102820301be0b0c16a80cd001e00b431580e500a206a408581c5065a2e8c0a280f31bca0682085c05d27ba294452d8a4d066a131c623407384060e34039817a81f3004400b800b001203e40c88a1d021301744e440f9865e283207bc3cd036103d6101806900ba104c4f88bd7038903162f480c4818f00440058009279d02c69c4916480b3080c02c4061818e03d405880610c4e03e407b86fd0be212ea07cc627108604ac37e40f7802e189c1eb83370dde1d9207ac0b101f2018400880170c4e002c004818707221d9407a81f5141a12ec37782c5066e150c42140f5816203d4030862701ed03e600b8b3a81eb004400b800b001206240c8839106bd02c603080f5016207d400886270016002416283ab032203de2f486fc816303d400b83cd0eca1d9c1e883cf00ba004400580090c1203dc29080f923ba16d40c880b1139103e607a801101ee0f34313800b001206c40c383ab0e1903de00b83cd0eca0f3c030862704060b4207ac3b3018f0b14030c061080a026602e8c9480c30664030408f80ba0044004808d83b202e2030c011002e002c004876507220e140c3818f00bf17b41d7405d8022005c1028625011a031c047809901ea03dc02e882503ea15dc02f83550eca1d843548ad100c21a6a02fc715018d017607a80f7011e031c02e805f0cde048a02fc0f501ee023c04c80c7011a0044102862504060a4402f80f903ea15dc1aa819d0e323f6c34d40f981ea002426c8ae880bb03e4337805c81f303d407b808f0246031a02ec0f50022137426c84df2562017207ac08f10aa023c0638011011a02640d781d502e6002431280f525b2048a07ac08f0132023400881af03aa0d5420884c109ba2592047c0c703fa023c38b409990aa031c2c28d6b03ea023e04c80f5070603da02ec05d011e3e0a07bc08d0022002c00481d50bd6062207ac08d0022005c00581d5013204d41d5835e816f0d2c05b8a5281bf0ce451940c7818e037a070c3d107b20d7a069c01706fe0d7a063c62703fa1bf205bc34b14ba1b2c561408d8c4e02340fe80b7004e026438b86fc816f02340fe892c816b0054429408d81a602dc05a8855011a037c09f80c710860ec436f40df90aa2832046c8550c4e02dc10280b5011a0042069c0b7004e081405a88550022189c00580d3258e02360eb808c81a7005c1ae83f8818f189c00580f9056902d642a862702a202d405bc855125902d607b84dd10aa189c013809903ea3ad437e40a9804e1c1204cc011001600242f585f30321023e312868d06f60d8a02cc05905f5009e00983ab1085004e00b83cf07ae0d7a008c01701ea004c0638193011e0a64013849501320b2c18780110a522d5c23184a903450046054819301ea031c04c82cb061e004c0478027015a02d424a8299002e189c005841108c62d5c298812101f2212c28780fd0afe004433c810a8153064c07a80c701320b2c187808f0026009c24a8299002e10545a6815a8133023c0098027016a125414c8193018e005c0058099082a07f409a812f060e160c5a683dd08c50266009808f004e02b424a810f0532064c06380171702118c04c85290c1e08c411b802f01bd026604c8013011e009c05a8627001604bc37e858516e5026600984bf004f02a405b8555011e002400980a9016e077405c82c901320ec40638017004e103c231810f032602bc005812f0676008c08e8bd7047208dc06980df26ea0d6406b876103560e4a05bc08f01320ec40638017004e103c231810f0326210c33c813f067600c432480df01a608dc51840998326031c00b8027081e118c05485d3011e0a64009808501ea0264165830f05fa14a42f4897514da29a41cd872d02c61c44403892708ed02660548013001607742aa8134804f043c0c98027047208dc069843501bd009e054808f002600241018099004e19e413381dd122d009e04c808f058e02dc20a80a9021e0a640c980c70026021407a8a9305960c3c110897d102e22e40708321027e0cfc5358a490ade0ba408480df028e099401387e701a6251c9658af30c6d042604c800f16ba3252070c099011e0b1c1028203188a4a3205bc345161502660548193018e004c04280f513f602644e3839b016e0c3c0d28807124e48ec50540b78012004c05480990172030407080b7082a1824087808f0532064c06380170016) (ReplayFast.packedGroup 6 0xade2db80030a3e07d42a38418828737842528cf8825742840a190c30d4e0adc08a90bf21960bac0c0812b23de326215bc1bd056d0b5e08f8eaa856f3fd4087818723c6034c18382c3217d04ae866812b1e1506de32784b482874314850814305aa430c3618123016e432c0db8ff518f6153c17882b685ab1b0c05b852305024e2c33d83fc85a347f473f4143a1861b04097810f214243141688143036f061c82691e321962f3c85f41438d8204bc0878c7b0a9e03b428a851f036e10b4382830703023fd48f788bb02860ba404c42d18d821c4c2918281267e0bec19b86fe859700fc45142c9a41635e499a42c5a4160642161c2e923710afe08f881c856f145415b42bb84ea073a00ac0150dc50ade00a86e6856b005434442b3802a178a004c00925d50ab600a864a854700542ac429f802a2fea146c0150ad50a0e00a851c84fb00546704277801221720b2c01502c909c600a8c3284d300543fb426780124e32132c01517d5095e0048e56849300545dd4247802a1bea110c0151aa9019600a8064842b00241b54209802a309a102c00925f9080e00a844c83fb005469941f1802a48c20f7c00925f107ae004925883cb00548ef41e3801238020f0c0151031077e00a8d9a83b7005497b41d9802a4bc20ebc0151685073e00a91d28393005460c41c7802a22820dfc00906a106f60048c428363005466241af802a49420d6c0090f4106a600492be834b005441741a3802a4ba20d0c0091b3106760048cf4833300543c44197802a1e120c9c01523b5064600a9224831300544674187802a47ca0c0c015118905f600a88c882f700543104179802a231a002c015000905ce00a8cc882df00543c64167802a202a0b1c0090db9056e004817882b300246f34157802a23b20a8c00923a10036004800c829f00545a5414d85c634a2095c12b1bc1051e86990d71a123fda0a2d05520b234247f041238276048a0a1d0d71fee0bc403886d504624e8a09fc23d017104ee0048c80826b0184862406d802a2272030c06100d904be0049254825714545dc41278a52494a091c6550ca643ca085c0090215048601d93ca823f00543ca41158caa4332087c6532191042e7d691d11edd04262a6874101da1fca07cc239017103d611b80b881e704b44af813081c30a1469b821a81bf195c6a040dda6aa2242069c71325150336298830f19b1023e298808e818f00549df864f103102e600a82dc816f002431440878bda021a054c0151735027600a82370ad5026600a890e811f04e40be4075a38e4704203925f044901ce00a837680db1b246dd86650ede104a030c5450a72148c459405f8a52246a02ec0091229016624a8256805b005432991f2804f10cc33f40258a76008e2a387a2802f08f4294854f0a96412c852830f082e0602009cce5162d0046112881d0f621f7c08a400b8d8a124c2918468801326cc008800b005a002400b8013004604d40a484248047004c004802d0c4e0edc380401380ba189400981de802f00240168627002e0d2437e4017801200b428d8153002e16ac01640178012146c6c8802c8013002c008802d0af207d42f880090bd2064402e8625002e28743504013805a0174008801700160024009857903ea17c42f4867d143a0642009c02d0022002c009858303ea0764047802501660532009c02d00c200440098a0d027e16140fa85d3018e0764047802300ba004433e8073010a189c102870507620bd418f83690712041c03a8779013a02a402f89d5154629bc39283ba802728340368013010a00b4030805d0022055400b858503ea174c05c81d90c7a19f41d68a1d14b20d7c1b4838100b2009c08380750ef20274054805f149a275455189f70132286a054c05d0022055455f89d914a227ec04c8a20813b00440aa89dd159e295451289ff013307ac0e483a906560ae46b2407580ba2aec54f8acd00bf157c0ac4059805a002c3b9402d840a080c016813f00be016431e806d04d201d405c81ac80eb017c016805900ba18f431282bb0d3901b600b80e080b300b404e812300be00b409f805d0022005c313805900ea19f450e806d035e02a203ac02d027e016404e803100be017404c80750ff6262c0f2409d805a16040fa809d016e18ec06680b980ba0044004862503b232e405c40cd805a017c04e80b70c76017400b82050c4a03341af86a90d39033602f805d019902de2c081f500ba1f0204ec02d0b02017c09f806100ba00ac21a871f013a02dc066c3ad139102de00b862700120d7c06983d907060e04378882b0f950276016813f0b0207d421a80590e3e017c030805d0022189c312867d01ae037452c8b2d0de2397c1f9868e80bf002c008800900be0644016813f013a01640fa409d9d7200b202fc02d00be00b4036813f0022189c0d7809d10861c1204ec02d00da04241d8892c80db17a408f405980da017432080110c4e0162036c0110016027202cc1d503b6210c093402d80c201740088627040a080c07c82c5060e0ecc016831f07ae0ce419b86ed00b207640fa855b00da02dc2b9857b053e192401880f5147a1af42fc813913b6296c5268633021501b631386ed00ba408403685730af60a7c324803101ea28f42fc813913b64f747a3406d8022189c005824702e606c42888d5d154e01b402e8413211246248c98f410a62))))) (q (q (q (ReplayFast.packedGroup 6 0x12c07e934a8a37485428a84f289bf0d4c26f4511861e31c429883ae8a1f03bc2d783288a13146449844fb800e058438e44f1890a36ea273c6512211016620b805889bf16540b2405980b22e92240cebd1a8911be240846e89bb2bf497a86d889973e74262902289730a2c811437b8146164428a837a86ff00ec7b0426b8caa3cf20b8c5910025053601d8ed6824b01848828061029a05c489c806107ca3cd411b8125267a406c174828b1b920c1c1bf9078824b04940364171843a10f40b8414d80c2441421e8017097201841f28041087a44e479a82fd0d4e08dc8ba85bd22ee02bc9af80050322165c1a9890d23c61ccc63f81ed0e92053413544b9897210f400b80610082406c1a2c2e9034905c60309139068a3f0c265866302e1132e030937122e50d160309105007e0d1401f8061056e45d4265935f09691366095901a89af00fc01d8f5a89a7303c479406580ca323413243b7897a0eda267c00701ae0a2472892af00f5131e32991548987018480d44c180c245da25cc061220912c608f881319dd09c601d8f76832b065413844ab82fa1fb40b544a98d6a3e1a253c03b0ed90fde1fb914e87e70fcc8b444118822440a252c3e322d9096612c821688fb068c0c44479807212d223bc65103c1119e01b8f6c88b700dc7bb4459a0320bb48b64455806e12d2229d2d3207111462329102889b11948b74449823e204c41e921317fd111601e835303c910fe17481ec8873478c0c3443785d200f41a982d6885f19348b6442b807a3f020b7cced02dd10862108798885302e46468098836306c4118821905c607f2212c2191d9e086a20fc6730969106632986552261104e36180b688231954886440f8ca619548cd440d807600fc7ac440988ea0e82202c5830a910fde1f584b487e719548be43eb8caa45621eec65522810f6e28f85c686c3147c1b043d98b86111214bc6bb052d05062428140828b03b40a243d38b5e130a1e8c04126f50f3e2d783f686f319541bc42c7858e1a0a18cc3cf06310f0e99a8190877704ac7ca43b985d22c8a1dbc65d0d410ed632983a2875f21948e387dd0ccd04c62a78c7b02620eb628a8d16875304e400c43a39196355c3c7439d80763e0205ec0bd1aae1c2a1cdc0d718d90e6603c902e872b010444f4305886a0c121c9c04121f10e467ce8098871b4f2c41e43858406321a1c1c03b1ec90e06024800c86ff155c58e437b9bda115a1bbc2eb123d0b461688c7086d700fc8b34369806e3df21b1c53111a10b4e36282d284f70db413d882d06ad0d7e1af914e86ab197436092dd06a90d7e01f876d22a90d7645d818085a704ec62641458d8a16dc001851f02890a7632e82d305390d56360865d0ed21cfa1a8c6c106910abe36785930696114c157851519750d2e2c992888693193c05b43458eda45ca15ec2e90a49002e36285ad0cc2001c368847300160af4285434388624f1a1a0d1d7032d024e298830f012507e60fc93c6867f08dc90f433d809a0cee075800c867311948604337882e1d5219ac46522010cc601c803d1ead0cb611888131bb2406a073c3eb108a039a195c48504da222c2c4849519f90c9e0d981328647252c25b85f68643169c1f84201840213da005c47f090a16b40054303807200f47ac40a1890e028433b42fd85d601b2097c6c1025d0bee30d82f5890e2ae45d981f907f10b1616284f685e7077c7df42bf857e0892177c41517a211420a3c0ed02a105160768770822b1624364410f89223082030c70f00c1005e00b90c32142045485086c1025e043a08ac115028d043e85f810f02890b9e121828c802700fc0098cca856f0bac0d2c1a51801049e033817b092a4834093841282e3307c54c861f19b9051e85f814582563fd209ac189102a061c8f18c0482570ba40544123807e12d2085c2eb0213135460040c98ff20942012c2e9039d005e85880170256430c01286a7214204540648239030247bc85f828d179a3ffa064d0ed21de19542c881bb1ff5017e01a84b4804b04ac86390a10d7602dc3278239217e0a347fa4023917a05e200bd0c5021204ac86186c30046042c0918017004a431c06490c30d86048c1734025a14642b485781811176051485686c3056e2d04012851516721b5a012c0250a1d005e86186c30246005c0b8814721861b0c091805f0269051e0c091ef028d0b7616e84d282e33c44869809d1ff5005e36190a921464294784823d002e105c0bc80b9117a0c1c303410b80461b0c09590c32142042c07680b70c9e05c4173c135217d05c687690d3207e42740b881da82171b0c09790c70192042c32990d521e23b3482b410b826a051c40991ef032e135401d810a826b08e409a42dd902a06220a2d0631fe60c3c0ed4135830202e48f7830f02890326361805f98f6153c28f841880470424095852318f6032401182dd04ee148c63d86c3016e193c427800d1b76371c217841500be1b2423380770d6e1a7c38281350df90b7616e82db8d8618242dd866a804704ac29186c3016e0b6c16e8dbb07f61384011805a85bb148c1fd859d1b750b6e361866b0e2a1cda09ac33d27a1042609590c302120b6c87490d1026a43ac76682eb20a6155c96a8f0f00da00fc9958fae85b704ac030c0610a961b0c33284188213429c85186c30212018482590ad016e0c3c32781db1fe5) (q (ReplayFast.packedGroup 6 0xf3c04a8fc905d62d647e582dd0e963f1406782911eb207340e7806b0cea32bc02a83c901c62cfa04ac047009a0aec1e7809522e6004c0238247057601341e7809522ea0bac29a875905ba45c406782911efe1d74061806b167e32bc1e480e2812b004c023804d048e0aec1e782e705d60ddc8c081a51f06033c8bc901f0486025416e872f0ac9069601b81a486ef0b9c0098047048e0aec1bb80cf090e0e9c32882dd047e40721d3d0230cbe2fc41d3437785d601fc15d8f87047e3d82173c013008e013415d83cf22fe091c15d83771f0a033c8c1917b204219441734377806e09d47ce81ce857701342d9826d078d091e77282471e6a013415d83651de23cec79c823f1e790aee15d875f09690aee79e86510576001401b83cf1db90aee434889b06563ce2123c04d0b664bb413684871e763b9479c8ed705d601fe01b82ba808f01fc02390be83d700dc7b7404780fe3ef403f8047002607ac8a88125a29e354c43f81250bae45620f5d14f0696193c0f583ea808f011c32f92cc808f01fc1bb915122ae004c6b68437008e175c7bc9015048e07248aa81f38a2a07ca21bc5d722b20f3c1249154879f222c0a086b10d5a1a5468a4377a2ae1a9c8ac8b370a95091e4098c8320561944128407f879e3eac1e7807f1f82318c0c891e3056e3f242628f95087e3f2a073c189107e10fc7ca407f84ce0f3c2288fc905d610dc7e58353048e0ddc01a830304e6121c03f93c709d2039a21bc66106c210da228cfc31f920bac2288fcb06a62df41238515242a0c0a228c2eb0cc2070c21bcfc705060bd47ac43cf879e004c2288017038e21fc01e84c5086e04941a29022886f45bc21b9018879f004c22883cf002d12c635f84558cbe02da228c01304ce1144865865f056e0bd4233445184ce0f3e6b6883d10263e745ff42af807a40ec82081718932354c43f82ae824b126434940258b2e05aa009c02522020094030812522261a9c88b84652222164432a80131f69049601283cf024a114432a817088a31a9c012910c879f0094228418d8b5e0632012c4dd004a45321a1c65f05e9009626e80251f7d03ce0dc831d01e509f648987b91041020e0d38082804b1a9c26e80252702048c8ad423f85d2134c284418d8d7e08fc3c940a98a464852012c02509ba1a9c80b85ff22ca0ba49c480a88237121c2d783cf02361bd2067c3431752063490a402589ba3dec26e827d0cbe009424286ad019e1a6a012c037004909f626e845522ba09f479884dd1ef61a9c258804d109e118c8b1892522c2157e24285b711f2156e25783f089633dec01b871d004b2f04012901684fb3dec01b915f096209f48b082eb09e2458a22ac6a709ba45942ad84551ef5156e3288f7b22c21c74242804d07fa43042318515117e405a1a0c037068112c601b82750961149e47185ca8863141424884310807149c1fe434181860d02145c48525d907e60038ab9090e07e4238414f806e3dfa00ac0150bae0bba00ac2ef002a01848a6855b087a0bbc14580ef002e0054020814e851700541778061229a00542ad81510806053e21e856f113d005666e823110ee0c1c00a855b087a0bbc2af8017029e141c14593730721053e339828b0ec6053a00ac55b087a21dc183855f002e4cdc170883f002a44322afc1a905dd156e0bf887719ba0c1c118855f220515363a881f482ff05fc9d544d9833a41ca1efd16907be3cca25cc37f20311276298817b1206219c2b6440380763de21c6c51920310bbe35382ee8097169c02542ef85de4544177838d093a4d7c26c438da20a0bbe374856310ee3374183823105de304c8a642ef8ac612741c682ef10ee0e340aa935085df33741188877060e005c17784b922b10bbe43b830719ba08c42af86550b22156c298854d24a606cc449889501aa471c43c849505de100a2adc0eb19ba08c443b83070ab50e8e2c883a28adb14549c883fa8ac744041c6849d221a158c43b8307002e03ac881905d0b2215340d9856d1acd12761c6817f855221dc0f484b70cbe32fc0bf8e2b093915be1f5914e873b0e748b4456b8272236c0c8438d8dd20e348ae838d22ca4eac8ad8591202e44048a68381002e118c21f883d0fe205ac0a88f7a871b4eac1c080170ad644148b3901b22ee4544020838d087d15ae1c093ab002e158c43b8cdd25ca0c1c118855b0a6215ac2ca8b9f262e2c5a2b5cbf722dd158e88690ff10ee4b941838bab20b9157e80c828b229d156e839828b1fc913e629884f88ab3061c8f18353175a0b822aac0050aa700e47c34551a03e09d47b0454f85f21bc22a6c5311741152e0ec8b248a4303b4290454980c244022a2c4df1ee10a069c582810ecd150e1fd8ec3260a22ba0b8c1711f65120624088fa8a83148c6dd8d4919f514ee1a982211d551336266812c8a7303b40f7442d8d8603bc001851f085a23642d281f50a6f12349e9442d8a8e10b43fa450d81de16bc2864533806e098a198c4b5061b0cc41868f6a816718242f785f3016514965738b1c8a3b449489889131ee913fe27f817a800316440008d571195144e01b851c89ff00dc9e544e589fe1c0211fc23f0a2512ee272876f1a8910b621684ba8a43153c46c41658a62158208ac165022a2e7228ec0c31a5e06621edc6031ee10d86242865b0d8a168c1b0860b07b5045629481148097) (ReplayFast.packedGroup 6 0x11c2af805d0116004c1a185d700d60242045c05d0026022c32b80cf03d60424100d3150add07ae009808b019e195c02e8b7f090a10541fe851522a2048e00283bd11360802045c05d0026022c262806b0246005c98b81088247131403583430121022e02e80130116005c98b80e30246462c09ac76d2321048e1a5914e81c71a9c2b7408b80ba45441a1808b216e204c071410b8d4e01aa084c0c902f642dc8c5409182f612d46b681ea80bb024402e8013021210f408593c9081a175c62a889e8217042421e809100ba004c00b810b098a141c5df8394821701740488109087a048a084c04700ba024408484b11f81042608485b7040a048a084c1350bae2d62048c05d0026042c04885070bae00fc9e58813107a30141f180c88123042417480908217004c02e8047021616dc2838205047e4f241b493cb085d08fe00b8d6d085d081647c84850ab5042e02e8013021609d400b93c906d24f2c12a410b8686042c0e6c0ef0409042e258808b0bae4f2c0028813107a2ffc6028189164e19448c1405d80ba042c1dd405d80ba042c0e681c3088d073640783ba826b04d47e4410b80ba004c0e6843d01924d7c262810b22e9073626a8813007e20f45ff83450932019c2654091807e492425a405d80ba02447e08047067a01a41a181cd048e08c410688150d4e2d640c4405d812208fc7e0805d03f2193c1dd423f81223f047d5830300264f2c1338813107a30147e4412b86063eaa048c013012208fc14581a102aa0d0c0958505092210541fe85151ffa49d2095d019025609ee3538672847f0244009827b06ca033c9e58813107a08fc25a8c0526be13148d6423f819e065c3e6800511364f2c41e881309220ff428a8365002e0af4602823e84f7024413d801285170d0c8b3427b8686005c13acd6d007a0956409883d180a09d2048c0130122095403483692796204c41e8c05068a09ea13ec1bd22d909ee0de903a84ab0244009804704aa459c0a7833d048e4f2c196425584aa0da42244275a2da131420f4255809a0cf432f82470462095401b8f611eca0ba42988c0f17b509561a293cb0aa249fa123c22d04560a847f685cd185238841f34105800a226c43481048123004c04880cf279620f44098c05000a2ffc174901b047f226c4348105002e06f415741058cae2dfc242841507fa145427b858915aa11aa067c035007a1c7400b40918026022c9e58813107a0d145ff8551041a08c411683071fea0b841a984ca81170c0c2334069809a1c72028c491073d011e0288fbd00d206f4009808b00d20144023809101de0c4429183290a523b042c4840f12090246009808b00d2014402384c51e5e45442078499007e024434b919a81230d8c24c827d20e603ac0d08f78811701a40288267229d01ae8ac865122a901a6034806b00a2004c1f580c880d301ac034804700262e5c71f406b808e01a4028806b0122022c06783f681230144023806900d645648ab914f22aa1d2c02685af0236197c3288471202a3de423a809081c7455c8aa92031ef1033e01b914f02363de2035c105229d01a6009805100d21a9c03591950caa0322035c6a7002601a424c8051008e3cbc1b1907301d606e40d08299087a15bc01f91591ef216440618d3080d30144023806900d6453c045c04d079d01ae145914e80d301448aa823f011601448a78051002601ac8ab9153048e033c061827505220954034901501c60bc4599406ba2b2194403584b4848f454c0678f78847f0144797408b80a2011c1e3914e80a3022c028823f0d7e0d241dd423f8026011c028808b047e131422384b51f8610341c28094847f014404586bb08aa3f02045c0510116011c077884081170144045803f039d022e0098051008e022c11f91671e66091c25a803700d63df48b486bb02760a0413d815920321454448907705d24d5213dc6bb02760a040ac8515239641da123c1a500a108fe133805080d705ec43387b100d5073e25a81a58c9e056a045c4c500a101ae121841700ab00740458ba480a301ac028805502473f247e081350caa0b4c7e5406b802601ac023805102460bac01f815507fe032426a81cf053e099432a883d00c60ae419288d1191614a41b683971c7e0aea091c01300d6014402a85d709aa1294128406b80a20154009806b034a00dc7be81ad008d01ae02a916c80a301447e1804700a201547e48fc100d60adc01d8f59012b05647d1406b80a2004c02a83851f81014604a805100d60bac0238155047e00fc26a81cf053e0994091883d057219543298c8b072e09ea11fc047012a056403582eb00aa004c8b390770a620f7c218916b0d4e45bc11f9018812b01ac0098055008e0254175815507fe091c01f84d5039e0a7c132883d05720c94645839706da018c091865505773a542ea42479efa00dc0d2d3cb0c9902560e1872105d605541ff8095007e13540e7829f04ca20f447882b9064a322c1b6839700c60d5c423927310a102561758f7d00fe45aa035c01300aa1a9c8b6803f093245d48c184a50d2d0156023804d00aa041408d83cf00d20a4404a8c09039a01ac6578fc91f8e1d2c7e54095808e01540268105079e025408d81a51f0600dc15b41a585d6046c082807f1f0e194409a409582363e747c2807f22fd015604a8047009a0aec1e78fc70026011c123804d0576))) (q (ReplayFast.packedGroup 6 0xb5c8b984fd1b0e067400d8fc687cf41fc8108f8506e2104c8ba84df0a66432c0ce8fc887bf04f420f811f036220f4002889b07be460c8b2908120463e1c8b782771a1e45dc2978d87219a006c0ce8fca87bf001444d84b5077a195413e82ed04ee0b5c9af83d18e5e4a521e7c19d218604c486283c38b224a521d7c3cf1fc90e5624288f902e22dfc1f6843a86f71db4a05915485271db483e413d827a0a4a1a2c06122a2001444d887f08ca073e8ac856f06f6453a09ec465039e04f417743218d76155c3824293837a0a4c190848b0689042e08584b4868b3de48aa84a7229d0c8614981bd00d63de41ca8321006e00e47de90bf0a1e06741a243959ef201ac1bfc603229d0c8603584b485271a9c133829284f311ec13c430d800a226c1a984f30b2a14541e14293837a0a4c35f8523108236ec07780ed08f60bd437881b1023e0b8c840904d107a07b2149c29305de0bd41e8819d06fe00ec7c38f7b1efe3d942c8830f09f10a4e0de86730362001408f8869113621fc41e830305263e1c7bf837b1ef90a4e339821d075e0f7c149819d061a28a47e180d11f950a4e339829322de0c848bb4293872a07b4171821b052608621cac39521890f7e840907701a241e21d7d16522ba03448ad43038ce60c0c8b9916b20fa067405e90c8848f0c3c29883af048e0aba1ecc6090aea16ec36443d3806a00ec2c5914e831b196c0c643d1a2ce0bbc17a915b2032067483b830f0a621dec15743cf833a3fd21e4c64f08250f1e2329016877b408c32a901887773dfc8bb91510a7643121d3c4fd21923e0c45f918086db3d9409090768057085c74b87c7005507f601d812103fa0db40f2439f825612d21cbc06104ee424a1cac0d121850e168bc865122f90a5614a914c86ef119483a43759e7a194479c4371a30619448bf4019892a0062166c1e11ec90a4e1668293277a0f5c694826e86db207447f4369a29e078483b436388ca02421afd3691f450d6e13f821686ab1b0432e8dcb06aa086a0bac4910512066c04f926102ea09ba1abc1e106910d2e8b0865322b50d268ae915b017a43040ce907480971824025434585ce45421a1c491091d0cd61188340861b0c348b343318082440a196c039051d008e0118636827b4c1457e813c821304247de432989e645ba193c0c91f950c961658fc4864302f4866430d9efa14cc7e04303a2c246048b9916b05963f1a17ac0cb07a2430a177c40d06d23f02175cdd315fa149a173d073093a453216ec21b04170864212820b031d0b4e18382b9847a105c6a18059057218e2145c6630ca201ac1459164857705e445e91c1238e45a48ad8f33047a04fc20b8d4300b218e418382b98a52188c5db42b79d721c7a157c81d107a4e8214ac465229d0a460f09078851719cc3a28f3d068e3e1c01b861d00ca471c0c881b12416011c00d835a84eb00ec598425186e20f62095c251025509ae924845283f3184425d40a1814207e212ac04d0a19094601e846684970104215421f828643f200ac0150025050e1778012826303b409840f789c61ada033cfb30d4e019a04dc5910285019e0338411043e12d2033c3350d4e03dc882809b00cd087e01f91028137026c32f848706ca2ae45d9823f092a16240bd8d071195026e87f93cd020a08fc131401b8a520c1c0cb87a90326490406180190802007400d821f026e0c9c04d4019860e00dc0cb87a90186144c134821f03664e9c00c4247a41a1b92033d103093200fc033910c840b12cc125871726e903de2a480f70403197c2094171890a0e7a07bc6c3027603dc123400381de000a079d37720ed017680f86512045011e840865120f900a61358f328027004c02390fe8027011c7d980470d4e00a42088247002500a63538047005201741a1855f039a08fc19840298026011c3538171040a2dfc03484fb040233cc01480f2840b004c02386a7068608fc27f8f708403443488290a120ba0d4c34841e796fe23e42428321004d03de100910280bb004c1ff8171040a017407b84910a0a141c32b83fd0a3e0e7c1b786af087503de07b8205008e004c0f382478192440a02ec17104ee03dc0098047220600fc884819310f201747b841e788324494328912081ef197c17a865f02e203dc07681e7009a16bc4698c8525b212cc1ba92b903e9079e0b88047061a08140f3823f096903de0b881e701ee091a0f3c485027623e41fe850107e103de32f80ef009a16bc4698c8509660f4c20e80f703cd091e1028013008e0c349e58251047f139c88642058bae05c2100c653221105c610086a702e20d0c0098047223e44b406441718d4e08040098047068608140ac9103002e318c0b84205a20600fc24c806720ce00fc29884eb1a9a1e42100c04704021a9c1028f1b1ee6004c24c803f008e064c28981fb10f20a64893805d15a244a2102c013093200fc023820500ce3dd4790851303f644bc14c8ad0840b064c43c843d0a3a106434b4201808e1a9c8818047279a011c8828013279623c4023865f20063dc488684df25424b341e7910b0a1244220f5c531052904967c186511f0d017624c8912808f011c02e8fbc819f16b4234404780ba011c06780690cae08042cd84b4821303248a740cf80ba0d7c02e810b0686022e25a80371ef1011e02e80130116011c09280168123131c8a740478116) (q (ReplayFast.packedGroup 6 0x96679a80bd1e15095e14881e10852061c83f8307119a0bb428c85610daa08ee29487071b5100b601681af01be19cc0fe81e1069210a4183818724161f4c147830300820894865819d20fd08960d780df0ce608942b081f90a52433458e9080844b0bb40d780df0ce645dc1e7829083fb06bc0a38003835e037c339818703c2478c83f908120fa0bb40a481ed0d861454001904c805b06bc06f867322ae45548a69159005a062490587b3078645440a3907303fa3cbc94d8bf522a610b485f41fd835242fc2048cbc821f0a24087814483e7133c0a841ef8a8e142a019c0330e9e33e4076825683cb08f43f18199057e21a446b91c105a506be3538025229e3de401d801907d60f94147914c82a71dd40a940e5920e15fc8fb80e4835716548614191917a0ae20c6c0c9017a12740bac3af1f29037628c80dd1aa105368b6916f22d605263a5865117be06020a2c0df068605d2055c2ab097e1a7a032c11d04fe0962025c5d911e100be0d58b5a804b00641f28024805702f41d740258056193c2098065004a00ac00c802f00961a9c32780ab1b2e1d1409280390fc606440d283c511361f4c1b8813d0a2a13cc7ef9022827b0ff41fd84330c0102ae2c5848516fe00d41fe8415028a145409190c4809700ac00c802500ca3dec025800b0abe02c2025d01722ba1a9c860846322ca22fc0f9938880570094032802b00960a3c0958539059a00e40f0904c805f22a4017404b804a00ac00580651ef64304231803903ca41d429c82f2805700940328019027a19840f3814d006a04ac00682ff01e211fc0258601004e052448383fb058200ac28a8231017205ec1838133015611cc2c488cb1efe0884862414d851e3dec23c90c0827b0094032813d006a04ac2c5800d01e2041c13381ee82971654164413d80ca0a3c09e414583221fbc3f1889b090a2dfc1fe84150a2a4c4c24a846b0b1213dc80d8f7f270e45da09ed0171ef643048ae846322ca1654255402580ca00940fe813d04ee09ea09ec27b05ea1f8c479889b0cc61a9c0c887d3023e20f49af81a5077a12a425282ed0a324a5436b8d0f05ae47e41858250804b019417a81b1051e00647bd915b20ea04f4012916104ea16242904025a182405c0a2846322ca06bc3f68024827b43048ad80bd22b901960c68065067a014c0a6814b027a06c41578867241a1b94105c14f1f8504f6353813c829b01342c5814d04160abc433920d0dca27ac3a2420b93d604f20a6c9eb016101960c6827b031a09dc0aa81fd029a07f417787e311e6226c105916720320bbc08f883d0cc6193c0ad806504fa11641e882de841707f417787e311e6226c331865500cb0bbc32786a702b64d7c62a84a5204612a403282ed252a146436b830b04a20b5a0a6c1a9033a05340d886a701e507f63539380831b063419e81fd02960a3c0f0835e82973dec7df9075006e052a0fec18d00320cf40fe802f03c241d41478267064607ba0fec18d031f01342c5418d831206341778004831b07840c481a9069206743f1814d87060abc433920d0dca3dfc01d916682970c3c032402f84c21d3c21a8e970f8e00ba029c04d00a504f619e804d0b16011a098c2f503520bba067c04d0319006600c8f2f0d4e033a093cf031e1a067477340cf80323b5c0678127006a053401c8f331e16014e2c5850f01de014a093cef10362065c08f8f010f9a20f407688411e760bb468783070261033e00c8ed7019e049c0a684651e65049e00c8ed7019e3cd47788f3d03623c0426f8f0b067a00a40938f32819f3cd47788f3d1e62137c78580cf006e3b940ce82471e01033e79a8f311e7a06c4780819d1dca0b2c79981051e720a2c13140cb8962033a005c00b1082032a067c5231b760fec270813b0925006e1ec843a8033006c23280190036453c7bc803b06f60d1200cc01908ca006a00cc01b027a1a9c06782ef03620bbc08f883d096a12a41de80f3094a315430b85570032343a067c07902961a9c067414b85ea12e40ce8383061e004411e839c819f06c425a932b01e5032e3628361019d022e24288f90805006e353801a80a701342d782dd070e452c268818e803704f400d9159202a3de4029839500d6455412484b501161ec43ea8221006a3ef485f819d20e60b9c3529151070e16bc077820a80a715bc1bf401b827a006c01a80cb0b16014c0f7835f029608940fe8f98844b3e1c01b8fca83fb04ac01a858b03fa00dc7c181f90402053a0fecfc703f23f0c2d7852082974f147c24053827a0874083830f1d420e1c10c84250462052c71d8225079a0f5c40e881b063e1ec48f180531a1e408c23b901e80a740847c281390752014c5b141ef83de07f47b08039075d07f617681fd09424134023908120fa06043a581f9117641e436b85af01de1b0c6ef41fd85da14e40ce83bb0a320e9c0fc8f87007243320fcc65106ba14220f7d183204207bc7c24111896e252c0f481f90901032e00d813d05de032c17a8085033a07f41c184b9061e343c09c88390fb647049b28111237608942f083a504762cbc85c4383870641da0fed07f22c63e140fe916c83df41fc0f7819d110a137c865401b800a226c09e83df0cbe0e5400d9183204646042099177096a4a54145858903d23f2a00dc11f036220f4002889b07ce09247c1901f22c241f468782ed0826) (ReplayFast.packedGroup 6 0x3fd202dc84101de213c10b8c6b04de036406b4019a02a002e10e801900e6002a012c4bd017d002e0018cb500ea19cc00580250032016c1b44075804a453a021c03f012a318a012c025043a01cc00c4025811a00fc01280750016016c001808f00863e8a047c0c70005023601280750016042c02dc00306420c1c18a805a804b009403ac00b0032000c046803f00e9023600181b7277d01d67de8043a60a10841b3854280330064005c00b008601be10e807280cb02ac1ac40438086456c001800b0d76019404787130dfe1bf418383ab076214a403a808d0cba348414e86a1018a1254900823100dd0236339817880cb000c00586bb00861314339914f22de0da415d815900ca430c8b3808d04960c32048c2f90435019604884c50d7621046dd8523109e03bc23d848d0a9e0b6c07b81f500ca151c364870506e6102a055c5470a99023e12f827f06b6086c12d86f280b70c6c13f8ea0804f000c6dd8523091a0fec21980270a8e016a021c043098a000a021c04301a64e040bd84d51f7d010e069808f0016010c8b28003043a01cc055811b22b902ae29b825f0d7e36ec291854d08f60fec375854f0c7602ac0cf404381a6023c001800b00864e041ab40438086006a06bc8410a4603bc1fd81a718d5034e06980e9011e002c019821d00e619cc0cd4033843a01cc339803301f9034e001800b01d20234021c0d70086024435f81a901a607cc6dd852308f6153c9738c6a81d3023c00580e90212043c10e80730ce60c9c10e80730006046c99e84b4821f002c10e810f028a19ca087c0e9011e043c8bb8247017a42040ce90cc821f002c04780e90212043c001821d00e60a3c020811902371aec389829705020b8c28a80a308961bfa08cc003218a067483c830f055e1f7c9b2852906b1043e08c8f351e7a000c10e8073048e3c0414b8281033a0b8c28a8b7d1e150426074800b0212046410e807304f6043c8be832522e1046679e8ee505963cd2084c08f01d20424047800b043a01cc13d8119020e0544147818902f210a4020879b238e22f418382b926cd0466047811922e2091c83d4119843a002c039827b021f04fc183818902f21e6c8e38190821706c4149410980523cd41238f01033a0962074c00b0212000c12f86bf043a01cc4208dbb0a4614dc2a6867301de11ec1fd854f01d104260058003003721046dd852301de123400d83fa811f023c8a640d3828e0e6a047c08f0016034c67c874f04c210d461a40d38212034c8ac8fbd05964542069c1090006042c98b90bf22b23cbc8a8819d0b2241cc27c830701a5042e0848005113621fc0e791508213087403980030a6e097c2b788410d7e36ec29180ef08f60fec2a7854d01d31bac0cf8215015603a2047c00b0ade03f410e8073011e042498b90bf22a205641734109800a21a443f8a29011a3f341d18fd2811f042498b803f22a63cbc85f8fbd22a2023c26c4109800a21fc44d81cf026903f600188411b76148c0d680ed091a0fec1ec843b0f3e151c364837318fa03a6631800501d1023602180d7001a241c07e80d7120e010c0468027037d03f60788cbd008612340fa81dd0305023602280d7097e0232005c00b037a000a005c02500164552074c87f10d2000c35f8540812309746f9400b804a453407486630122002c8a740e98cc6000c6dd85230231039623f871b0279015620b88670f62015206dc13d01d1014e3858265000a0b5c162830b11e6094436b400b896a010401d84d71ede3e240ce8c871ecd000e005800307aa002c00cc3e50031002e001800b068e0092005c003068e0394001800b1ef2079c08580db007242fa005c00b00063de48a8914d00a60f4c0824053a2b24554035824905ce088419e90be8017000c1a38003001603940018f7900a6157c85f806b08f103960018347003100b6016921481b727ac9768e1308fe12cc1f7802701ca04f2016c51f0236121c07e86f50602036c094402ba62e42fa001c21d035e01cc001914f08b24064015916704f600b2039c10f010500b68b68519029a076c2b08073060e08ea015c1af005600b404185d70ce500b60019019229e175c0fe402b835e000c8a7916d20321164015808302ae0da41a68c7b0a2a0d540a6402b828e0da2001c00307ca08740d7814504f600ac01681af03c206240848c9118c6068a084c02b1f4600fc0d1402b805a08740d7800307ca0514030810904d6406c0f0802a8213000c0d7821d07ca051413d86a7043a06bc00183e5028a01840c3920b0fa6062401681e1021206740d1842921ce0104183822521950426148908120fe07e483e402d843a06bc00183e5028a018480a915706c645442b0817b0a5213546118fbc800706bc0168083031a000c13d810922ba3efc0c4803f03fd066e0f080c91f863e8c05e81591f5504260d7802d010604240c6800304f6066c12b8187031203243e98fc31f9202f40ff81bb0a320bb40ab8fab006a1624081834d01d63ada0cdc1870192482c7e58fc307863f220c6c26b202e03247ca4003805a06bc041800306963efc01f847c8007175c0168109035e020c33981870192000c8f18fcb1f92056417681ed1f5504260d7808302124532041c19b0512037c24885050cb2020a084c091021100b60d7821d021e00b49249015202e07840c68fe5028e406a016c6a70059)))) (q (q (ReplayFast.packedGroup 6 0x124026803500063ee489b8f770052030c0cc81730f5611d4220826907f206cc20a84cc80ff162c01e407187ba44da035c8fb1222349202ec417066900f601e827b00520d4404e8003068e08fc092823700ba01c401b806a80bb09ec100827b03d2162401e8351013a00a4001823f046e01743a28565034a0dc2038c6a716b100f603886c7007a09ec0bf801304a60d1c10b8387043101c613d817f0026193c02a93bf06e10156327817f01ae004a023c3e1028500f601e86a704f61194058403d80fe0e1413d8047013a0174069803d1b2e00a4001823f047a193c12a815b0e8a0dc42b280710b12204c0f4805516b1034e014804703ca02768a086512279011e0238745040209ea023c029082e09ec0bf8347024a2d6401b91cd008e0d041188cf2812b193c98a407f83c609ea037cd190e720d6a034c4850a3e0fd2014c6a7013a000c03f8069005219cc208935f077a0f949c0806f0d5612441f983fd034a08e428a84a501b215bc000916e80df034c339865500de00d417a833b20ee453c66d827c80df195400184110ce61f8c44d88f304fa1464178806f252901a603f809d00d23cf479a84650ca23cc479c84850bfe252c76b80951dc90366178856500e21c9c5e440698006193c2328069047e1d1406c805d01d20cf402380f70ca24e2429885cf02b645fa07bc4650c9e459429885cf02b6460a074c0691b2e03a401ec03d00722d6430d812481d3193c0ad806901b2193c0748b5900d60bec09240e983d22c3c2dc8de1078903660018069047e08c411c838508aa378421a86490afa1b6c5d4406b8412204c001823f253e0a7c80f82e900d501a6232848502c217fc5bf8cf900d204ac20a800300ce0ff428a80051136036403a915d09e60ce206cc3fd0a2a193c091901b22e20a8c8a8407f80fe09dc33940d3a2de014c2b7407f80c2027403f865101a63ce4278839481a71944001864f0abe0024069901f221245fc7c182f1039a365c01c81c9053e145411c8de122f101fe04e80030c9e443479e855f0012408c1b882f101a604948c0828300fe43340d48b5881a72f9c2438bb3066612ba04ec09d01a605fc009893b01d203641ba40e98c9e4c5404e40d981a6027406c80db82fe004a06cc0d3013a119424280bb03ee128c8e440d3813a034c06381c30051035e360926281a719cc424893b0bae050a063c93b002902d615483b6813b3c8c04e9139016a44dc1ee86530d8a04ec89e40b5813a44e42af913d0ca20fa48a0409d89de0f9489a86a722820f743289137227a05842ff8fb9012a3dda048cd19050a085c10d82f90e75018e68c82a1054e0a14048811c8087050c87b400180a610f400080430002014c06480a7087a000c25a8041002e03bc0d4815910823e8c18783908003029c3538053030e06048f191ef000245dc80d84b5013a10fc6ec803500764cf479a90c5046208e47bf8d5d1a8e0cec8b8858306090006029843d000212d4643803505ea0cec1c1400180a602f43538053000243340228c8706764202000c053030e482c16592530a6205d402986a7030e478c05382c3061612d41468233046a08e45dc85172416494c29685310aba145405a817d11860ffc031843d00020ff424b84430922216c91983030ef219c2053c6a700a6000c88681872416029c88292530a5214c480183c322161aec1478559006a4d1c00640a78d4e000c8868053030e478c033843d2006029c88582ed03da06a400b40a782f2471c0c38003087a148c35f8cfb0b124cd41a9801701de06841ed40538d4e014c01d843d0ce61954327843d000610440d28f8708260144010917c80a7014c0cb91ef0caa193c21e800302b6104433983e30546376417e917d04623cf421a937480a7193c32a86530006402c0ad841307724124010904300da014c82280a71df500fe226843d007e000c208403f8c9e13040ad803f084e01e4063904523623d548cb823705fa113c2b240c780c208e4010919d20563d0c1788565089e01b201fc4c10c9e056c1e083e500c2031c03c8c1f007e034c1dc80211b923d52069d19d20563d0c66a9196807f3fc47d3909f007e3c1a063c003183e019a01fc23705e200fc14f4021818a031c06286a70042408a05ac34f05ca0b7a010c239016a061c4858189102a03e4184830b02f61354107820d05ca0b6415887310536008441940c78d4e4dca062c2a30472376440984d5241a47bc68f843d0d4e000c0208e49002e0c1c21e81810caa113c8bb93770a4a315205fc003200502ae83785191fc5025601b8104811f12cc02685a925650236001910080eb1a9c8b2406f8e4e1b5a032cc5108e1016e46b8636808704c425a403390ce4834195402d8b2206aa013c02d01da03bc00381e9096e252c28185a108fe036a00cc2f10291002e1a9814a8007002c13380028017002c03781ae8017002c80c800b203e009c0d780190016000c65a84c30ca6408c0f080bd07460ebc02140278032002c01380330006406c26280030236408a019c1af000614dc0324027835e0064013800b202e002c80d8653001602f40f083af0335009e00c81af00b6000c42084ef0016194c01381e12661009e013803280b7000c29183fb1b76123423a884101de1afc329800b043a006c21d8eb90aea1bac37786c90e921d6c17b858900b609cc3c384570082) (q (ReplayFast.packedGroup 6 0xde01e8fc91f7a00740aa803700ce175c0738fca807f0074196403d8bae3f2c00e8fbd06a6055c7ca403780063ee435f85d700c2210400383e1006e148c6dd83fb09c210ec75c83d90b1609e201bc00312763ee201ac41705a100ce00e8166805b007444f4025803a14fa00fc4b5003b007400f843d007a009403081c1270100960168025003e195401e8143281645da016c01d003e10f401684dd270100b6012803d09de00b200ec6a7003a007c21e803d04ee4d7a00ec01f003a4ddc00f820307d6007a012c025003e1a9c1ee402da816050a00fc4dd007a00d400f803727020124022827726be33c4016916e80530d4c8b7401f806601540198035003a05fc00f9075229a43048b28fbf02da0f248ae401f806600d40bf803d01b622dc014800f003e3db47d580c30c3a1eac1f089190ed6471200fc033006a05fc01e80db27ee00f445b803f00522464118804d003e3de41a08fbc803f007400f8f8708be3d947ac86910d863dfa00fc01d00524f2c0cc883d0f562e741a0801f1f963e8c1a9810d05c1013601e841516fd00fe0bf812a806b00fc026803500fd013601b938100920134022c045006600f40148415082e0fcc1298184809b00f413b935f0a6231c4432920b034a12946c383bc8093007483b4045802a00ca01fc3c9007e007401b938126be066400291c711361b9483b4037812a00ce01b8033007f063c01e4033806600dc2328025003a41a489a90b1033200148e3889b007e009400e9069007a45040f58277227100fe012803d06c21b9489c4033804a44dc0128465006a007401e9069226a00fc858804508b600cc7dc4045804a00f432791dd09121d4c24a8c850b12359c89c403f804a00f401c93b7012e3dda01bd137004b009435383bd006e009401e85671f2900de012801d1fca00dc3538029004a00f4811803f09de40542228dc91fea3e748e180ce807f009423290172036024c80a4037817e00960018025006e019c2b3803c806712dc44540258792007401f86a7004a00a411b9079210200cc133907e807f00fc0148139079208dc327915119a6056c8ab403f9b9e00a2019c51901b1009635383c926be00a411b801d0c9e03cc09c8cd302b6129200ec6a700660ef40148025000600f401f84910066007417a841100da0ba42b74025809a0054175803d007e1244019801d0c9e0f8472e8025123202441eb823101c21a8c17a938100b60fca01fc3fd008a00fc0198049002a01c2024c045007e00cc01e804900e101360198070808b00fc28a8033003a0114029804d002a005c3859138809b014c01e8045007e1454024803d0052003c0a28271003a42c4026913880a700f401f803300a6012489b4053806600fc00a9136809b164c1624045838200f201fc64f016e1b0c35380030066007400b8515007a193c022836f009a000c019801d005200f4327841126be129411b86ad216e0b140cc829f07e6207446a802d238e0bc402c803f206d0136019804126be0ef4252916f2156038a022c64f007a000c019801d002e145401481630d1e09cc02282b51ae60104409920d06524d7a022c411006700f4014800f0066121447c83f908ca014c21d8171006600f4022848507fa0fe402980070052003c32783670166044c0264053807a1214327860b03ee136c0a084f10ad10136043846a809300949fb82870991011601e8567003a00f402280ed090a1e9c0b4853d080a01a2022c033003a193c0228064804b341472e811d06260092022c485007900ce01e8361007a131404540259cba1cec116401d804a00740268029008a005404780330462090c11b913b007a193c35693750c8a08142c0846e806700cc1398025003a014c0228015007a01ac0248fb880d700cc1398025041a204c00e8053008a005401e806b06ca116c08f406b806609cc012801d007a01260248307009a03ac445848504da128c1f7878307ea0904122405381a60072024c33f0051009600e804501a6019a00ec04501d600741c08066803b014c3538029046e00cc1398d73101a470411182990f56204c01e800f023e00d40248025003a3152012c053005208dc01982731ae620348e082230532471c90f83070d4e0744404802527010076044815f00390126177804900d60b3c6924053808a005404f40378d4e1042019c0450066067403340338d4e00f401980d7008a00a400a807100a608dc1de916f05d216c403680b104fa1cbc62a82770aca0daa019c0d7008a034c00a806701d200a4232804d007a193c2428365190a045c34686a3006e3f0c7df8fc50066235419b403781ee0f1c7bd915f006e0a8a07bc03d1116125401480f7029e00dc0198f8126063d8207bc03d005204140fd917081d31194026803d005244d47dc888b090a0d9424a811708b607ec89d40d7808a038c0698067002a44cc0148237007a3ef406b83651ef1035e01b843d052a00f432784850d1a045c351805b22a5034e01e8029001e025c08840b18092074401482371b3e387c10783070532203401291c710124e02022c33b00060134022809f8d4e01c2022c31d0089016e0148417000a016a04ec32f0315011648c8045007a03ac327809d093e04b40ea81d3050a1cec10d838b0d161abc0fa8783145d02760228029001e054a022c045049e369a022c33b01d601143da809f04e6) (ReplayFast.packedGroup 6 0x4334864801904ce432a011c00b1b0500769ce800b003a44048a680750b2a008c80b835305d210fc5be883d0a2a1fc490a816b1ef5008e02680b12232461481686a705d2008c8d2404d8016007600191348017008407680eb003a4314005802101d60074076915100be071c95e8fc280170074005802101da457200ec00b003a01340bf804f229a022c7df404f803a002c9ce404d803a002c9ce801d001602c48ad401d804203b40a183e50e1224646e984231cf2093c126804d003a0084152804f00a1013601080eb257a0084075804c809f03b40a1845d000e1c2448c804f08461cec1c4808100f602b43a340518372008200ec73d062e01dc2cf81328017008407686a707fe002c00e80eb02fe0132005c6a700a2002c012916e80170084076805922ce014402c859501060e34036914f22da1aec0054059804a014601080eb2186008407580ed0d4e433486282cb25ca3eaa010d07300420144077800900c213bc02e906920ee22147f29075209a024405c830710ee00da010c02120fa014402e80ef0006005c839800909de41dc44286a720ba126c840405180ba0144001907320ee41747f2800120ea031403c907a80a31a9c83484dd00b2008483a907d028641e404e920b01720174058876d0706349c7d190810786003c83f402380ca07b2010c12f00a2008c03380150cc641cc0389069072e0164010807100f241d2038c05d20ee01740118051002a06f413b9073016e41c47d0934920d61264055838e8047014402e8035017a008c26e90750332064c8e3887900e241da028c05d00a202141ff812f01be02f443b82a9060e473c35780bb0d0a086c171809b237241ca04dc36d10790216028800320d241d41548877127602d406f83be80a34174839866300a200548348397010a017404d807920ee0086010907a813703c4097815500ba42348478fe9212e03142c890910136049c11b8565037a425204dc6ab013600ec7b44051802a41a482e8051003d02de000907680a3017405b80510726420a05bc05d1fd601041d7405180ba014483b405980ba41da028c6a700b2195c02e8041002e03bc06280b726ce1aec02840599eca0054834805d00b200ec83b40bf8b2218c200ec01d028502f6001906881430ba4043406b9a0201aa02ec05d20e603bc25883e909de420483f9277209a0d4c035401d800e121c9e380bb003a11b426d81770de9017605f80bd018641a432f80a107c205fc49d891920f60ddc7b28fa300ba3c02061c14320b502fe001905d017b1a9c32f82670402028407884fb02aa02f48428fe7222a422c00c9086817b017c40a80f102aa02f468d8d1d11d63d7205ec2e9042248247b240a980ca10fa052c7ab0091025e05891368117071c02f407f800643fa03bc3cd0766120a00dc53100fd004e17a91e3272e0f84004845d05c6315c8dc83070dfd00266dd80090a461f841fd40098a461b241fe80c30a460ff436480090e420c4403b80ef01da371c03085bb07b217b400d8097226e022c0094097a1861c848a78029013241da00dc31101de371c00487210a461afc1fe86c907b211d42c480610036025c00b8003011642c204bc379012e21ea00dc31101de371c00487210a460ff41ec847500c2006c0528017011642ca052c0090a4610241fe401381aa004a00dc0030742005a004c8410012148c03083fb1b76006c00a808b89c20f8449d843a8037148c1fd80ef0962175c1ec40098012175c8a0400fa72e01ba004c4c500c201d404580090036003c29180a51e9e378405f40098d7e148c0548009017a21a467d84611b7502fe8d7903d1a3e463a052c52318f6003c78380a52135022e00091588037003c00185231e42019c8058841035236ec1fd911701da009c8578475082a419c892830f0082022c24a9337044e045414c91e11ee9003e2918061001e02fc90a82d50035030e2308008817f1afc06540bd85aa148c63d80050aaa205405e87b30192030c05f902a81933e4c877803b0a1e46ba061c00301863bec7908d1f1e0d030e3cd8815000637041878ff12622419a05fc52318f63d0c845929b232d02f6001884101de148c6f087e30aa6400485790d9265243ba04bc353012d029636183fd01ca16840f7407d8072065200ec48d014a01f2005c01d0015026e00e809a8173007406440b3803a03e2058c01d0179027e00e80f4813b00741be4099803a07c204bc01d2669025600e84ec812700740ef4091803a076a045c01d241d022600e81ba810f007404c4083803a232a03fc01d120501c600e8a2880db00740c3406b803a055a034c01d0939019600e843880bf00740c4405b8072007a02cc01d051d015600e891a80a7007405c403581060bba011c4dd1f7e007401a8fc900aa004c0298253046224ec32b82770372008c76f8ee902ca3b82011c1b900463e6c7ee8fa501ba0bb47e74023803a105c01140358a0e004c02982530462137449d80911cba3f147d18ee51f863efc01a8f94804722d424a8ccd004501560098053049e0a9c142821b0026014c12782a7050a195c39d838b0d161abc17c8389058e08a4129805904ee315c381805501fe03c202ac0eb00a90166022800c80ab315c02a809d0e0501563e1870280a72464009404d803a0e7a011c01d0045012600e81788033146400c4045803a017a01ec01d02f5))) (q (ReplayFast.packedGroup 6 0x2e00983070015004e0078011000a13bc0048877045e458427d812f00c600d48ad9165202e02fc8b140118006002489a400f8006002400284ef028643ea005c0030012001c8809161226a195c48c939304624efc8b1801f202d000e0078001000e000c68f800900220232001c007001e002400580110006006488d4011801e0054009801107ca002c79b40158022000c005910680230f9400780070002000c68f83cb0002001c001800f1a3e0f9418780111e29003e007800700020c3c029400f80060874004800b0d7a003c11c83e52061003e001800907ca4012005c005000201a403c800f001644d2009c00705d23724000400f801e001c00080210025003e03c8007000a003c00080130a220232009c00f00f2000c00a80132009005600280010a620152009c0130a2a37840008079000e0c3c04f8ef4802701e40099016801f00142778001020e03c403c8007061e000c20a83fb07f21454009800f08fe00548dc81c5011e0d9a00ac005082a0fec28a801300f2003c9e3883d241a047c27b8589002a07a47b14015800610540078005000e0fec28a883d241a13dc2c48017000213d429584ef020e03c4009811f0faa0554187862b05d212b4081841b0b8a21ac91a8015198d005e0f48066802b015c6b4400f80020fec28a801300f2001c1878003001e40b488c82c305d220f441b84ad0faa47bc7a293530039003e1fd8515002601e400790168027000400d8004801f0fec28a807900020014007801b0d4e0fec28a8079000644040038001061e001416182e9107a0994906803b01463e42007c6a70a2a000c0079101000e0004187800505860ba441e84d5095a1f549068101014604dc7a4860d1fad003e28a8005000e000406682e9007d002e00284ef008d002600080690009001e002800709ba4532003c06900010016003800500fe00a480a4005800e000c002800900ce009c0048007000600140309101014e440a004c00700020c3c05080070d4e0004004800b204500260038001061e001407781cb010d001e0028023002e0094015802f0026002400a83e101de031c79b802d05524e5c48c823107c200040838007045e2a4418380c107521ebc3d591e30332343c01c917b001e3e02016c015123208c4000813907c23f149e182ad036a0acc200816f0ad500260168031082a00541f0893b1232093c01986c300121b1c15b84e507f500ce00a8307012200ca018c0150d8624641188031006724ec01e805f1e76088476b81d9001e3b92018c09100920c1c8e388bd0da6101a004c0091e7500b600a803105c600b2018c001043208c4018402d800204e4016805f0fae20fc0ae80fa806302947414013800a008c00b802b002a1b0c01280ef08aa09dc861922b0eda02740098c62805f00140778ff5004a00140118017005600bc10090190b2e09dc80f81d718220c1c9c2402f8bae408a015d00d004a00140118017005600bc8f8402ba3e200241f4806b227d009600280ef0d861154015401780c24534030901700c244d4880893b00120f84030916305da009462b8f31006208c400b821680630184004916305da000437b83070d861bfa012c06100120f8407790c100023b2c798807d1ef61b0c18c845c8047008c1038014804700c4806400b86a60262002c025000a002c8a180032225002e0028037004a002c89c4005804a00cc8a88001061e02cc01180a1000a0e62011c001020e03c40aa8023207d00de000810701e200948078003248900168a8901b000200dc18780a1000a441201bc005043e0094019c023201d00160128003201e00148a1402589ba45740a1821d22a2001480d401f80020bb437b4017842608b43ce822a800b001489c826722ce007c01e8121267a003c7bf4005802e0c1c89c8d05127621dc116822f049e0a9c39e805f0416001200bc09122e9002e0018031220a002c176800301de019c0138017001200948914031804600a400c827701de081c00a90b10012081c00a913f227a0804353913709364502014c029004500be89b8041005900a61038015226600a401780ef005700ac00f402f804e024c01b4029840e03bc10080168047454400c8207028644e2010c30f0141007621a8de1075a00c200cc2e90017000418780868003000401080eb01da4314000802101da406c000802101da4544005800300020084076910500da478c000802101da1a9c21f9176801700840768001001644e2000c0190016360c00580010032025a000c4650001006600084650006000401080eb0032025400b4019a29e000403c83e5003e000c01080eb002e1a9c0208331203200a440885b08003008c0008019003a002c01080ed22664034058913709f60ba4019809d1f2e1f4c8f1920b242a145415e4023804203b400080430016403400c804d226e164c020802301d60ed4044913d227e01cc9b78f77015e16f4680802e809b002c0008019068e016c7bb40238002002c89940018032008c00080b1229d000600e8023007e1a9c00c8001203202a48b740018002007201fc0032206029c87f4023800600643538023200643fc033910d0c361512011c01d00321a9c01f806d00463de4905851b22b1008e353803f00be01b441f920b004610fc0498fcb0c363e1a011d0230a363d8200cc02101d603b401180031fea4d1c353801709f6) (q (ReplayFast.packedGroup 1 0x45940009163000a0024133915b01a23dec8ec806e800300248b29017000e001400082ed0a32012c284400b8016000e004800509de081c0a180032269) (ReplayFast.packedGroup 0 0x45001a137400580090006003c00893930d4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42006 : (runProg 6 (evenMask 217) (s42006,get4 s42006 0) p42006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42006 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3462,(R Z7201 u74 74),(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4294,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z5144,Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R Z6200 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3671,(R (R Z7342 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1134,Z4535,Z1134,Z1134⟩,⟨Z1953,Z5371,Z1953,Z1953⟩,⟨Z2774,(R (R Z6469 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3863,(R (R Z7503 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z4750 u127 127),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2115,(R Z5704 u127 127),Z2115,Z2115⟩,⟨(R u123 (R Z3049 u115 115) 123),(R (R Z6767 u21 21) u85 85),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z659,Z4079,(R (R Z7681 u21 21) u85 85),Z659⟩,⟨(R u96 Z1547 96),Z4932,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R (R Z5982 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6976 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3510,(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z166 u3 3)⟩,⟨(R Z958 u51 51),Z4338,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u98 Z1845 98),(R Z5191 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6268,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z325 u3 3),Z3715,(R (R Z7399 u21 21) u85 85),(R Z325 u3 3)⟩,⟨(R u119 Z1181 119),Z4583,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2004,Z5434,Z2004,Z2004⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),(R Z6516 u89 89),(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z545,Z3882,Z7541,Z545⟩,⟨Z1413,Z4769,Z1413,Z1413⟩,⟨Z2165,(R Z5746 u127 127),Z2165,Z2165⟩,⟨Z3105,Z6805,Z3105,Z3105⟩⟩,⟨⟨Z692,Z4122,Z7771,Z692⟩,⟨(R u32 Z1578 32),(R Z5011 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6034 u74 74),Z2332,Z2332⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3564,(R Z7275 u74 74),(R u1 Z212 1)⟩,⟨Z1004,Z4402,Z1004,Z1004⟩,⟨Z1874,Z5242,Z1874,Z1874⟩,⟨Z2674,Z6349,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3763,(R (R Z7425 u21 21) u85 85),Z353⟩,⟨(R u32 Z1219 32),Z4654,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z5473,Z2025,Z2025⟩,⟨(R u123 (R u113 Z2930 113) 123),Z6652,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z587,Z3990,(R (R Z7577 u21 21) u85 85),Z587⟩,⟨(R u96 Z1451 96),(R Z4812 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨(R Z3154 u127 127),(R Z6836 u89 89),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z741,Z4181,Z741,Z741⟩,⟨(R u32 Z1633 32),Z5067,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z6084,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R (R Z7110 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3644,Z7312,(R Z268 u2 2)⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨Z1905,Z5279,Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z6422,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z389,Z3827,Z7456,Z389⟩,⟨(R (R Z1280 u9 9) u57 57),Z4714,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z5603,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z6732,Z2982,Z2982⟩⟩,⟨⟨Z633,Z4042,(R (R Z7655 u21 21) u85 85),Z633⟩,⟨(R Z1515 u89 89),Z4906,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2248 48),(R Z5868 u127 127),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u110 110),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z772,Z4235,Z772,Z772⟩,⟨(R u96 Z1653 96),Z5106,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6152,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,(R Z7173 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R Z7212 u74 74),(R u65 Z29 65)⟩,⟨Z894,Z4307,Z894,Z894⟩,⟨(R (R Z1791 u3 3) u51 51),Z5152,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6208 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z303,Z3677,(R Z7350 u89 89),Z303⟩,⟨Z1140,Z4547,Z1140,Z1140⟩,⟨Z1960,(R Z5389 u127 127),Z1960,Z1960⟩,⟨(R Z2781 u114 114),(R (R Z6476 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z518,Z3869,(R (R Z7507 u21 21) u85 85),Z518⟩,⟨Z1362,Z4754,Z1362,Z1362⟩,⟨Z2128,Z5720,Z2128,Z2128⟩,⟨(R Z3073 u59 59),Z6779,(R Z3073 u59 59),(R Z3073 u59 59)⟩⟩,⟨⟨Z666,Z4091,(R Z7702 u89 89),Z666⟩,⟨(R u96 Z1557 96),Z4945,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨Z3319,(R Z6985 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3527,(R (R Z7243 u74 74) u89 89),Z187⟩,⟨Z967,Z4353,Z967,Z967⟩,⟨Z1850,Z5197,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z6290,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z334,Z3722,Z7405,Z334⟩,⟨(R u119 Z1193 119),Z4606,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2010,Z5438,Z2010,Z2010⟩,⟨(R Z2865 u55 55),Z6571,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z554,Z3886,Z7547,Z554⟩,⟨(R u32 Z1420 32),Z4778,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z5751 u127 127),Z2189,Z2189⟩,⟨Z3115,Z6810,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4138,Z7781,Z705⟩,⟨(R u32 Z1582 32),(R Z5053 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z6042,Z2336,Z2336⟩,⟨Z3351,Z7068,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3591,(R Z7291 u74 74),(R u65 Z231 65)⟩,⟨Z1014,Z4422,Z1014,Z1014⟩,⟨Z1885,Z5258,Z1885,Z1885⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6356 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z365,Z3769,(R (R Z7429 u21 21) u85 85),Z365⟩,⟨(R u96 Z1235 96),(R Z4670 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5501,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z6672,Z2958,Z2958⟩⟩,⟨⟨Z600,Z4006,Z7611,Z600⟩,⟨(R u96 Z1458 96),Z4854,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R Z5816 u127 127),Z2228,Z2228⟩,⟨Z3158,Z6855,Z3158,Z3158⟩⟩,⟨⟨Z746,Z4194,Z746,Z746⟩,⟨(R u32 Z1640 32),Z5071,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2360 48),(R Z6102 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R (R Z7115 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z276,Z3651,(R (R Z7320 u21 21) u85 85),Z276⟩,⟨Z1037,Z4494,Z1037,Z1037⟩,⟨Z1912,Z5293,Z1912,Z1912⟩,⟨Z2748,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2748,Z2748⟩⟩,⟨⟨Z405,Z3831,Z7468,Z405⟩,⟨Z1315,Z4722,Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z5645,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z6741,Z2991,Z2991⟩⟩,⟨⟨(R Z641 u9 9),Z4051,(R (R Z7661 u21 21) u85 85),(R Z641 u9 9)⟩,⟨Z1519,Z4912,Z1519,Z1519⟩,⟨(R u48 Z2255 48),Z5879,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u110 110),Z6923,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z777,Z4247,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5116,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z6172 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R Z7179 u74 74),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3493,(R Z7221 u74 74),Z158⟩,⟨(R (R Z908 u2 2) u50 50),Z4319,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z5164 u127 127),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R Z6222 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3697,Z7364,Z310⟩,⟨(R Z1144 u85 85),Z4557,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u98 Z1969 98),(R Z5414 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2786 u114 114),(R (R Z6489 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3874,(R Z7514 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1385 u59 59),Z4758,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2134 u97 97),Z5727,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3078,Z6787,Z3078,Z3078⟩⟩,⟨⟨Z670,Z4102,(R Z7713 u89 89),Z670⟩,⟨(R u96 Z1561 96),Z4957,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z6005,Z2312,Z2312⟩,⟨Z3323,Z7008,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3536,(R Z7259 u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨Z989,Z4362,Z989,Z989⟩,⟨(R u98 Z1858 98),Z5211,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2647,(R (R Z6304 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z341,Z3737,(R (R Z7411 u21 21) u85 85),Z341⟩,⟨(R u32 Z1203 32),Z4615,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,(R Z5442 u127 127),Z2016,Z2016⟩,⟨(R u119 Z2870 119),Z6590,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z562 u67 67),Z3973,Z7560,(R Z562 u67 67)⟩,⟨(R u32 Z1430 32),Z4799,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z5759,Z2204,Z2204⟩,⟨(R Z3127 u57 57),(R (R Z6820 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4150,Z7841,(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1603 96),Z5058,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,(R (R Z6053 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3357,Z7082,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z247,Z3614,Z7299,Z247⟩,⟨Z1018,Z4438,Z1018,Z1018⟩,⟨Z1892,Z5262,Z1892,Z1892⟩,⟨(R u49 Z2686 49),Z6380,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z377,Z3793,(R Z7437 u89 89),Z377⟩,⟨(R u96 Z1242 96),Z4693,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z5508 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6714 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4018,(R (R (R Z7636 u21 21) u85 85) u89 89),Z616⟩,⟨Z1479,Z4870,Z1479,Z1479⟩,⟨(R u123 Z2232 123),(R Z5851 u127 127),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3180,Z6869,Z3180,Z3180⟩⟩,⟨⟨Z761,Z4210,Z761,Z761⟩,⟨(R u96 Z1645 96),(R Z5087 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6115,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3415,(R Z7125 u89 89),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z283,Z3658,Z7331,Z283⟩,⟨Z1041,Z4515,Z1041,Z1041⟩,⟨(R Z1922 u97 97),Z5305,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2755 u50 50),(R (R Z6458 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3848,Z7480,(R (R Z455 u74 74) u89 89)⟩,⟨Z1327,Z4734,Z1327,Z1327⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨(R Z2997 u114 114),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z647,Z4058,(R (R Z7667 u21 21) u85 85),Z647⟩,⟨(R u32 Z1523 32),Z4917,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2266,Z5955,Z2266,Z2266⟩,⟨(R Z3235 u55 55),(R (R Z6947 u21 21) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4262,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5127,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2434 112),(R Z6182 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,(R Z7187 u74 74),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3500,(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z933 u66 66) u114 114),Z4329,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1840 u34 34),Z5184,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2485 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z320,Z3704,Z7374,Z320⟩,⟨Z1148,Z4573,Z1148,Z1148⟩,⟨Z1990,Z5422,Z1990,Z1990⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),(R Z6498 u89 89),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z539,Z3878,Z7531,Z539⟩,⟨(R u123 Z1404 123),Z4763,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2146,(R Z5742 u127 127),Z2146,Z2146⟩,⟨(R u123 Z3086 123),Z6798,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z678,Z4111,(R Z7724 u89 89),Z678⟩,⟨(R u32 Z1574 32),Z4996,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2317,Z6020,Z2317,Z2317⟩,⟨Z3327,(R Z7044 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3555,(R Z7267 u74 74),(R u1 Z199 1)⟩,⟨Z993,Z4382,Z993,Z993⟩,⟨Z1864,Z5224,Z1864,Z1864⟩,⟨(R (R Z2652 u50 50) u51 51),Z6328,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3759,Z7416,(R Z348 u67 67)⟩,⟨(R u32 Z1212 32),Z4641,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2020 119),Z5460,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2892,Z6620,Z2892,Z2892⟩⟩,⟨⟨Z567,Z3982,(R (R Z7571 u21 21) u85 85),Z567⟩,⟨(R u96 Z1444 96),Z4805,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R Z5785 u127 127),Z2217,Z2217⟩,⟨Z3141,(R (R Z6824 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z737,Z4166,Z737,Z737⟩,⟨(R u32 Z1629 32),Z5063,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2344 u110 110),Z6070,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,(R (R Z7095 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z261,Z3618,Z7304,Z261⟩,⟨Z1027,Z4454,Z1027,Z1027⟩,⟨Z1897,Z5266,Z1897,Z1897⟩,⟨(R u113 Z2712 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,Z3810,(R Z7443 u89 89),Z382⟩,⟨Z1255,Z4703,Z1255,Z1255⟩,⟨(R u112 Z2058 112),(R Z5580 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R Z6720 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z621,Z4034,(R (R (R Z7642 u21 21) u85 85) u89 89),Z621⟩,⟨Z1502,(R Z4902 u127 127),Z1502,Z1502⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨Z3189,(R (R Z6889 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z765,Z4222,Z765,Z765⟩,⟨(R u96 Z1649 96),Z5097,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3422,Z7147,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z293,Z3665,(R (R Z7336 u21 21) u85 85),Z293⟩,⟨(R Z1117 u21 21),Z4526,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1945 u34 34),Z5314,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2763,(R (R Z6464 u21 21) u85 85),Z2763,Z2763⟩⟩,⟨⟨Z478,Z3859,(R Z7490 u89 89),Z478⟩,⟨Z1351,Z4742,Z1351,Z1351⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5686 u127 127),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u123 Z3035 123),(R Z6761 u74 74),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z652,Z4070,(R (R Z7673 u21 21) u85 85),Z652⟩,⟨(R u32 Z1533 32),Z4922,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z5972,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4278,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5139,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,(R Z7193 u74 74),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3463,(R (R (R Z7203 u21 21) u74 74) u85 85),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4298,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u3 3),Z5145,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2468 48),(R Z6202 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3672,(R Z7345 u89 89),(R Z299 u66 66)⟩,⟨Z1137,Z4538,Z1137,Z1137⟩,⟨Z1954,(R Z5372 u127 127),Z1954,Z1954⟩,⟨Z2775,(R (R Z6472 u21 21) u85 85),Z2775,Z2775⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3864,(R (R Z7504 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4751,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2116,(R Z5706 u127 127),Z2116,Z2116⟩,⟨(R (R u123 (R Z3050 u115 115) 123) u127 127),Z6770,(R (R u123 (R Z3050 u115 115) 123) u127 127),(R (R u123 (R Z3050 u115 115) 123) u127 127)⟩⟩,⟨⟨Z660,Z4082,(R (R Z7686 u21 21) u85 85),Z660⟩,⟨(R u96 Z1548 96),Z4937,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R (R Z5984 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6977 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3512,(R (R (R Z7237 u21 21) u74 74) u85 85),Z184⟩,⟨(R (R Z959 u3 3) u51 51),Z4342,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u98 Z1846 98),(R Z5192 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3716,(R Z7400 u89 89),(R Z326 u3 3)⟩,⟨(R u119 Z1184 119),(R Z4586 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),Z5435,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,(R Z6524 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z548,Z3883,Z7543,Z548⟩,⟨(R u32 Z1414 32),Z4772,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u98 Z2170 98),Z5748,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3108,(R (R Z6806 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4126,Z7773,Z694⟩,⟨(R u32 Z1579 32),Z5023,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R Z6035 u74 74),Z2333,Z2333⟩,⟨Z3337,(R (R Z7056 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3566,(R Z7277 u74 74),(R u65 Z221 65)⟩,⟨Z1005,Z4406,Z1005,Z1005⟩,⟨Z1875,Z5247,Z1875,Z1875⟩,⟨(R (R Z2675 u114 114) u115 115),Z6350,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z354,Z3764,(R (R Z7426 u21 21) u85 85),Z354⟩,⟨(R u32 Z1221 32),Z4662,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6656,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z588,Z3994,(R Z7581 u89 89),Z588⟩,⟨(R u96 Z1452 96),Z4817,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2225 123),(R Z5813 u127 127),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R Z3155 u127 127),(R Z6838 u89 89),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z742,Z4182,Z742,Z742⟩,⟨(R u32 Z1636 32),Z5068,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6090,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R (R Z7111 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3645,Z7313,(R Z269 u2 2)⟩,⟨Z1034,Z4474,Z1034,Z1034⟩,⟨Z1906,Z5280,Z1906,Z1906⟩,⟨Z2734,Z6425,Z2734,Z2734⟩⟩,⟨⟨Z400,Z3828,Z7458,Z400⟩,⟨Z1307,Z4715,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5608,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6735,Z2984,Z2984⟩⟩,⟨⟨Z634,Z4043,(R (R Z7657 u21 21) u85 85),Z634⟩,⟨(R Z1516 u85 85),Z4909,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2249 48),(R Z5870 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3206,(R Z6908 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z773,Z4238,Z773,Z773⟩,⟨(R u96 Z1654 96),Z5107,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6158,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,(R Z7175 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7214 u74 74),(R u65 Z31 65)⟩,⟨(R Z905 u50 50),(R Z4310 u127 127),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1796,(R Z5156 u127 127),Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z6212 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z304,Z3680,(R Z7352 u89 89),Z304⟩,⟨Z1141,(R Z4550 u127 127),Z1141,Z1141⟩,⟨(R u98 Z1962 98),(R Z5402 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2782 u114 114),(R (R Z6481 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z519,Z3870,(R (R Z7509 u21 21) u85 85),Z519⟩,⟨Z1371,Z4755,Z1371,Z1371⟩,⟨(R Z2130 u97 97),Z5721,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3074 u59 59),(R (R Z6781 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z667,Z4094,(R Z7705 u89 89),Z667⟩,⟨(R u96 Z1558 96),Z4946,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,Z6000,Z2306,Z2306⟩,⟨Z3320,Z7001,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3528,(R (R Z7247 u74 74) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z985 u67 67) u115 115),Z4354,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1851,Z5202,Z1851,Z1851⟩,⟨Z2628,Z6298,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3726,Z7406,Z335⟩,⟨(R u119 Z1194 119),Z4610,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2013 119),Z5439,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2866,Z6572,Z2866,Z2866⟩⟩,⟨⟨Z557,Z3915,Z7549,Z557⟩,⟨(R u32 Z1424 32),Z4779,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,(R Z5752 u127 127),Z2193,Z2193⟩,⟨Z3120,Z6812,Z3120,Z3120⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4142,Z7795,(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1599 96),(R Z5055 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z6044,Z2337,Z2337⟩,⟨Z3352,(R (R Z7070 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3594,Z7293,(R u65 Z233 65)⟩,⟨Z1015,Z4426,Z1015,Z1015⟩,⟨Z1886,Z5259,Z1886,Z1886⟩,⟨(R Z2679 u115 115),(R Z6360 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z366,Z3771,(R (R Z7431 u21 21) u85 85),Z366⟩,⟨(R u96 Z1236 96),Z4674,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R Z5502 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z6680,Z2959,Z2959⟩⟩,⟨⟨(R Z612 u74 74),Z4009,Z7617,(R Z612 u74 74)⟩,⟨Z1463,(R Z4858 u127 127),Z1463,Z1463⟩,⟨(R u123 Z2229 123),(R Z5834 u127 127),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3163,Z6857,Z3163,Z3163⟩⟩,⟨⟨Z747,Z4198,Z747,Z747⟩,⟨(R u32 Z1642 32),(R Z5072 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R Z6104 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,(R (R Z7117 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z277,Z3653,Z7325,Z277⟩,⟨Z1038,Z4502,Z1038,Z1038⟩,⟨(R Z1918 u97 97),Z5298,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2749,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z443 65),Z3832,Z7471,(R u65 Z443 65)⟩,⟨Z1316,(R Z4726 u127 127),Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R Z5646 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z6745,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z643 u9 9),Z4053,(R (R Z7662 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z4913,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z5934,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3232 u55 55) u59 59),Z6932,(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4250 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5120,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z6174 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,(R Z7180 u74 74),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3495,(R Z7224 u74 74),Z159⟩,⟨Z920,Z4322,Z920,Z920⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5167,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z6224 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z314,Z3699,Z7365,Z314⟩,⟨(R Z1145 u85 85),Z4558,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1974 u110 110),(R Z5416 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 Z2817 119),(R (R Z6490 u21 21) u85 85),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3875,(R Z7515 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨Z1394,Z4759,Z1394,Z1394⟩,⟨(R Z2135 u97 97),(R Z5731 u127 127),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u123 Z3080 123),Z6793,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨Z671,Z4103,(R Z7715 u89 89),Z671⟩,⟨Z1570,Z4959,Z1570,Z1570⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3540,(R Z7260 u74 74),(R Z192 u67 67)⟩,⟨Z990,(R Z4366 u127 127),Z990,Z990⟩,⟨(R u98 Z1859 98),Z5213,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2648,Z6314,Z2648,Z2648⟩⟩,⟨⟨Z342,Z3739,(R Z7412 u89 89),Z342⟩,⟨(R u32 Z1206 32),(R Z4618 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2017 119),(R Z5453 u127 127),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2872 119),Z6602,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z563 u67 67),Z3974,(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1431 32),Z4800,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2210 u59 59),(R Z5760 u127 127),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z3130 u57 57),(R (R Z6821 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5059,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,(R (R Z6054 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3359,(R (R Z7083 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z249,Z3615,Z7300,Z249⟩,⟨Z1019,Z4442,Z1019,Z1019⟩,⟨Z1893,Z5263,Z1893,Z1893⟩,⟨(R u49 Z2687 49),Z6384,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z378,Z3794,(R Z7438 u89 89),Z378⟩,⟨(R u96 Z1244 96),Z4694,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z5537,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6717,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4022,(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z617 u74 74)⟩,⟨Z1485,Z4873,Z1485,Z1485⟩,⟨Z2233,(R Z5852 u127 127),Z2233,Z2233⟩,⟨Z3181,Z6871,Z3181,Z3181⟩⟩,⟨⟨Z762,Z4211,Z762,Z762⟩,⟨(R u96 Z1646 96),Z5089,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3417,(R Z7127 u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z287,Z3660,(R (R (R Z7332 u21 21) u85 85) u89 89),Z287⟩,⟨Z1095,Z4518,Z1095,Z1095⟩,⟨(R Z1923 u97 97),(R Z5306 u127 127),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2757 u50 50),(R (R Z6460 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z471,Z3849,Z7482,Z471⟩,⟨Z1329,Z4735,Z1329,Z1329⟩,⟨(R Z2105 u9 9),Z5661,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2998 u114 114),(R (R Z6753 u74 74) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z648,Z4062,(R (R Z7668 u21 21) u85 85),Z648⟩,⟨(R u32 Z1530 32),Z4918,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z5956,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3236 u55 55) u59 59),Z6952,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1749 98),Z5133,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2436 112),(R Z6184 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,(R Z7188 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3503,(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z934 u66 66) u114 114),Z4330,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R Z1842 u34 34),Z5185,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6246 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3706,Z7376,(R Z321 u3 3)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4574,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1999,Z5431,Z1999,Z1999⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),(R Z6500 u89 89),(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z541,Z3879,Z7533,Z541⟩,⟨(R u123 Z1405 123),Z4765,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2158 u34 34),Z5743,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u123 Z3087 123),Z6799,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z679,Z4114,(R Z7726 u89 89),Z679⟩,⟨(R u32 Z1575 32),(R Z5001 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨Z3328,(R Z7047 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3559,(R Z7269 u74 74),(R u1 Z201 1)⟩,⟨Z995,Z4390,Z995,Z995⟩,⟨Z1869,Z5230,Z1869,Z1869⟩,⟨Z2671,Z6332,Z2671,Z2671⟩⟩,⟨⟨(R Z349 u67 67),Z3760,Z7417,(R Z349 u67 67)⟩,⟨(R u32 Z1215 32),Z4642,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z5462,Z2021,Z2021⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6628,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z568,Z3985,(R (R Z7572 u21 21) u85 85),Z568⟩,⟨(R u96 Z1445 96),Z4807,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2218 123),(R Z5788 u127 127),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3151,(R (R Z6826 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z738,Z4170,Z738,Z738⟩,⟨(R u32 Z1630 32),Z5064,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2345 u110 110),Z6076,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z262,Z3619,Z7307,Z262⟩,⟨Z1028,Z4458,Z1028,Z1028⟩,⟨Z1899,(R Z5267 u127 127),Z1899,Z1899⟩,⟨(R u113 Z2713 113),(R (R Z6402 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z3813,Z7453,Z383⟩,⟨(R Z1275 u9 9),(R Z4706 u127 127),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2061 112),(R Z5583 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2975,Z6725,Z2975,Z2975⟩⟩,⟨⟨Z622,Z4038,(R (R Z7652 u21 21) u85 85),Z622⟩,⟨Z1508,(R Z4903 u127 127),Z1508,Z1508⟩,⟨Z2242,(R Z5865 u127 127),Z2242,Z2242⟩,⟨Z3191,(R Z6890 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z766,Z4226,Z766,Z766⟩,⟨(R u96 Z1650 96),Z5100,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6138,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z7151,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3666,(R (R Z7337 u21 21) u85 85),(R Z294 u66 66)⟩,⟨(R Z1119 u21 21),Z4530,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1946 u34 34),Z5357,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2768,(R (R Z6465 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3860,Z7492,(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4743,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2110,(R Z5692 u127 127),Z2110,Z2110⟩,⟨(R u123 Z3041 123),(R Z6763 u74 74),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z653,Z4071,(R (R Z7675 u21 21) u85 85),Z653⟩,⟨(R u32 Z1534 32),Z4924,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z5973,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6973 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z830,Z4282,Z830,Z830⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5140,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2460 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3456,(R Z7196 u74 74),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3464,(R Z7206 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5146,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2469 48),(R Z6204 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z300,Z3674,(R Z7346 u89 89),Z300⟩,⟨Z1138,Z4542,Z1138,Z1138⟩,⟨(R u98 Z1956 98),Z5373,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2776,(R (R Z6473 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨(R Z485 u2 2),Z3866,(R (R Z7505 u21 21) u85 85),(R Z485 u2 2)⟩,⟨(R Z1359 u74 74),Z4752,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2119,(R Z5707 u127 127),Z2119,Z2119⟩,⟨(R (R u123 (R Z3051 u115 115) 123) u127 127),Z6773,(R (R u123 (R Z3051 u115 115) 123) u127 127),(R (R u123 (R Z3051 u115 115) 123) u127 127)⟩⟩,⟨⟨Z664,Z4087,(R Z7697 u89 89),Z664⟩,⟨(R u96 Z1549 96),Z4938,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z5986 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,(R (R Z6979 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z185,Z3514,(R (R Z7239 u74 74) u89 89),Z185⟩,⟨(R (R Z960 u3 3) u51 51),Z4346,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1847 98),Z5193,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2517 113),Z6276,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3719,Z7402,Z328⟩,⟨Z1191,Z4602,Z1191,Z1191⟩,⟨Z2007,Z5436,Z2007,Z2007⟩,⟨(R Z2861 u55 55),Z6569,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z550,Z3884,Z7545,Z550⟩,⟨(R u32 Z1418 32),Z4773,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u98 Z2176 98),(R Z5749 u127 127),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3109,(R Z6807 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z695,Z4130,Z7775,Z695⟩,⟨(R u32 Z1580 32),(R Z5028 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R Z6036 u74 74),Z2334,Z2334⟩,⟨Z3339,Z7062,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3572,(R Z7282 u74 74),(R u65 Z225 65)⟩,⟨Z1008,Z4415,Z1008,Z1008⟩,⟨Z1879,Z5253,Z1879,Z1879⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6353 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z356,Z3765,(R (R Z7427 u21 21) u85 85),Z356⟩,⟨(R u96 Z1229 96),Z4666,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z5479,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),Z6664,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z590,Z3998,(R Z7582 u89 89),Z590⟩,⟨(R u96 Z1456 96),Z4840,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z5814,Z2226,Z2226⟩,⟨Z3156,Z6848,Z3156,Z3156⟩⟩,⟨⟨Z743,(R Z4186 u127 127),Z743,Z743⟩,⟨(R u32 Z1638 32),Z5069,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z6092,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R (R Z7112 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3647,Z7314,(R Z270 u2 2)⟩,⟨Z1035,Z4482,Z1035,Z1035⟩,⟨Z1907,(R Z5284 u127 127),Z1907,Z1907⟩,⟨Z2737,Z6426,Z2737,Z2737⟩⟩,⟨⟨Z403,Z3829,Z7460,Z403⟩,⟨Z1312,(R Z4718 u127 127),Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R Z5624 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R (R Z6736 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z638,(R Z4046 u127 127),(R (R Z7659 u21 21) u85 85),Z638⟩,⟨(R (R Z1517 u85 85) u89 89),Z4910,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z5871 u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3207 u110 110),(R (R Z6920 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z774,Z4243,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5110,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6160,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3489,(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R (R Z906 u2 2) u50 50),Z4314,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5157,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6214 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z308,Z3682,Z7362,Z308⟩,⟨(R Z1142 u85 85),Z4553,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z1963 98),Z5410,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2783 u114 114),(R (R Z6482 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z522,Z3872,(R (R Z7511 u21 21) u85 85),Z522⟩,⟨Z1372,Z4756,Z1372,Z1372⟩,⟨(R Z2131 u97 97),Z5723,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3075 u59 59),Z6784,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z668,Z4095,(R Z7709 u89 89),Z668⟩,⟨(R u96 Z1559 96),(R Z4951 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z6002,Z2308,Z2308⟩,⟨Z3321,Z7004,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3531,(R Z7257 u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z986 u67 67) u115 115),Z4358,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u98 Z1856 98),Z5203,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2645,(R (R Z6301 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨Z336,Z3733,Z7408,Z336⟩,⟨(R Z1195 u85 85),Z4613,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,Z5440,Z2014,Z2014⟩,⟨(R u119 Z2867 119),Z6574,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z559 u67 67),Z3923,Z7551,(R Z559 u67 67)⟩,⟨(R u32 Z1425 32),Z4790,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2200,Z5757,Z2200,Z2200⟩,⟨Z3121,Z6815,Z3121,Z3121⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4146,Z7800,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1600 96),(R Z5056 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z6046,Z2338,Z2338⟩,⟨Z3353,(R Z7071 u89 89),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3596,(R (R Z7295 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1016,Z4430,Z1016,Z1016⟩,⟨Z1887,Z5260,Z1887,Z1887⟩,⟨(R Z2680 u114 114),Z6374,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z374,Z3773,(R (R Z7433 u21 21) u85 85),Z374⟩,⟨(R u96 Z1238 96),Z4686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R Z5505 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z6686,Z2962,Z2962⟩⟩,⟨⟨(R Z613 u74 74),Z4010,(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z613 u74 74)⟩,⟨Z1466,(R Z4867 u127 127),Z1466,Z1466⟩,⟨Z2230,(R Z5837 u127 127),Z2230,Z2230⟩,⟨Z3164,Z6860,Z3164,Z3164⟩⟩,⟨⟨Z748,Z4202,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5077,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6110,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,(R Z7121 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z281,Z3654,Z7326,Z281⟩,⟨Z1039,(R Z4510 u127 127),Z1039,Z1039⟩,⟨(R Z1919 u97 97),Z5303,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2750,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7476,(R u65 Z447 65)⟩,⟨Z1317,(R Z4730 u127 127),Z1317,Z1317⟩,⟨Z2079,(R Z5649 u127 127),Z2079,Z2079⟩,⟨(R Z2994 u114 114),(R Z6750 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z644 u9 9),Z4054,(R (R Z7664 u21 21) u85 85),(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z4915,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z5943,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3233 u55 55) u59 59),(R (R Z6934 u21 21) u85 85),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4254,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5122,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2431 112),(R Z6176 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,(R Z7183 u74 74),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3496,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z160⟩,⟨(R Z931 u114 114),Z4326,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1818,Z5173,Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R Z6232 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z315,Z3701,Z7367,Z315⟩,⟨(R Z1146 u85 85),Z4562,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1977,(R Z5417 u127 127),Z1977,Z1977⟩,⟨(R u119 Z2823 119),(R (R Z6491 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3876,(R Z7516 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u123 Z1396 123),Z4760,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨(R u123 Z3081 123),(R (R Z6794 u21 21) u85 85),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z676,Z4106,(R Z7717 u89 89),Z676⟩,⟨Z1572,Z4961,Z1572,Z1572⟩,⟨Z2314,Z6012,Z2314,Z2314⟩,⟨Z3325,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3542,(R Z7262 u74 74),Z194⟩,⟨Z991,Z4370,Z991,Z991⟩,⟨(R u98 Z1860 98),Z5217,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6320,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3756,Z7414,Z346⟩,⟨(R u32 Z1209 32),Z4626,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z5455,Z2018,Z2018⟩,⟨(R u119 Z2873 119),Z6604,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z564 u67 67),Z3975,(R (R Z7569 u21 21) u85 85),(R Z564 u67 67)⟩,⟨(R u32 Z1432 32),Z4801,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),Z5781,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3137,(R (R Z6822 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z735,Z4158,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5060,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2342 u110 110),(R (R Z6056 u21 21) u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R Z7084 u89 89),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z251,Z3616,Z7301,Z251⟩,⟨Z1022,Z4446,Z1022,Z1022⟩,⟨Z1894,Z5264,Z1894,Z1894⟩,⟨(R u49 Z2698 49),Z6390,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z379,Z3799,(R Z7439 u89 89),Z379⟩,⟨(R u96 Z1245 96),Z4701,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z5540,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6718,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4030,(R (R (R Z7638 u21 21) u85 85) u89 89),Z618⟩,⟨Z1489,(R Z4875 u127 127),Z1489,Z1489⟩,⟨(R u123 Z2234 123),(R Z5859 u127 127),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3182,Z6873,Z3182,Z3182⟩⟩,⟨⟨Z763,Z4214,Z763,Z763⟩,⟨(R u96 Z1647 96),Z5091,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7137,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z288,Z3661,(R (R Z7334 u21 21) u85 85),Z288⟩,⟨Z1114,Z4522,Z1114,Z1114⟩,⟨Z1924,(R Z5309 u127 127),Z1924,Z1924⟩,⟨(R Z2759 u50 50),(R (R Z6461 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z472,Z3854,Z7487,Z472⟩,⟨Z1333,Z4736,Z1333,Z1333⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5671 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u123 Z3028 123),(R Z6755 u74 74),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z650,Z4063,(R (R Z7670 u21 21) u85 85),Z650⟩,⟨(R u32 Z1531 32),(R Z4920 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z5963 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z6958,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4270,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z5137 u127 127),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2456 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3505,(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z936,Z4333,Z936,Z936⟩,⟨Z1843,(R Z5186 u127 127),Z1843,Z1843⟩,⟨(R u49 Z2500 49),(R (R Z6248 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3708,Z7377,(R Z322 u3 3)⟩,⟨(R Z1173 u55 55),Z4578,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2001 u55 55),Z5432,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6508 u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z542,Z3880,Z7536,Z542⟩,⟨(R u123 Z1406 123),(R Z4767 u127 127),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2162 u34 34),Z5744,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u123 Z3088 123),Z6800,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z680,Z4115,(R Z7731 u89 89),Z680⟩,⟨(R u32 Z1576 32),Z5005,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨Z3331,(R Z7050 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3560,(R Z7271 u74 74),(R u1 Z205 1)⟩,⟨Z999,Z4394,Z999,Z999⟩,⟨Z1871,Z5236,Z1871,Z1871⟩,⟨Z2672,Z6340,Z2672,Z2672⟩⟩,⟨⟨(R Z351 u67 67),Z3761,Z7422,(R Z351 u67 67)⟩,⟨(R u32 Z1216 32),Z4643,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2022 119),(R Z5463 u127 127),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2924 113),Z6632,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z569,Z3986,(R (R Z7573 u21 21) u85 85),Z569⟩,⟨(R u96 Z1446 96),Z4810,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨(R Z3152 u127 127),(R (R Z6828 u21 21) u85 85),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z739,Z4174,Z739,Z739⟩,⟨(R u32 Z1631 32),Z5065,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2346 u110 110),Z6078,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z263,Z3620,(R (R Z7308 u21 21) u85 85),Z263⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨Z1900,Z5272,Z1900,Z1900⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6403 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z385,Z3823,Z7454,Z385⟩,⟨(R (R Z1278 u9 9) u57 57),Z4710,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),(R Z5586 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,Z6726,Z2978,Z2978⟩⟩,⟨⟨Z626,Z4039,(R (R Z7653 u21 21) u85 85),Z626⟩,⟨(R (R Z1513 u85 85) u89 89),Z4904,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5866,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3193,(R Z6901 u74 74),Z3193,Z3193⟩⟩,⟨⟨Z768,Z4230,Z768,Z768⟩,⟨(R u96 Z1651 96),(R Z5101 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6142,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,Z7152,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3668,(R (R Z7338 u21 21) u85 85),(R Z295 u66 66)⟩,⟨Z1121,Z4531,Z1121,Z1121⟩,⟨(R Z1950 u34 34),(R Z5362 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2769,(R (R Z6466 u21 21) u85 85),Z2769,Z2769⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3861,Z7494,(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1355 u89 89),Z4745,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2112,Z5700,Z2112,Z2112⟩,⟨(R (R u123 (R Z3046 u115 115) 123) u127 127),Z6765,(R (R u123 (R Z3046 u115 115) 123) u127 127),(R (R u123 (R Z3046 u115 115) 123) u127 127)⟩⟩,⟨⟨Z654,Z4074,(R (R Z7677 u21 21) u85 85),Z654⟩,⟨(R u32 Z1535 32),Z4926,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z5977,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6974 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4286,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5141,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z7197 u74 74),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7208 u74 74),(R u65 Z28 65)⟩,⟨Z883,Z4306,Z883,Z883⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5147 u127 127),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6206 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z302,Z3675,(R Z7348 u89 89),Z302⟩,⟨Z1139,Z4546,Z1139,Z1139⟩,⟨(R u98 Z1957 98),(R Z5381 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2780,(R (R Z6474 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z512,Z3868,(R (R Z7506 u21 21) u85 85),Z512⟩,⟨Z1360,Z4753,Z1360,Z1360⟩,⟨Z2122,Z5712,Z2122,Z2122⟩,⟨Z3052,Z6778,Z3052,Z3052⟩⟩,⟨⟨Z665,Z4090,(R Z7698 u89 89),Z665⟩,⟨(R u96 Z1556 96),Z4940,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R Z5988 u89 89),Z2292,Z2292⟩,⟨Z3318,(R (R Z6981 u21 21) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z186,Z3515,(R (R Z7241 u74 74) u89 89),Z186⟩,⟨(R (R Z962 u3 3) u51 51),Z4350,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u98 Z1848 98),Z5196,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z3721,Z7404,Z330⟩,⟨(R u119 Z1192 119),Z4605,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2009 119),Z5437,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2864 u55 55),Z6570,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z551,Z3885,Z7546,Z551⟩,⟨(R u32 Z1419 32),Z4775,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5750,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3113,Z6809,Z3113,Z3113⟩⟩,⟨⟨Z697,Z4134,Z7779,Z697⟩,⟨(R u32 Z1581 32),(R Z5041 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6040,Z2335,Z2335⟩,⟨Z3341,Z7067,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3589,(R Z7284 u74 74),(R u65 Z227 65)⟩,⟨Z1010,(R Z4418 u127 127),Z1010,Z1010⟩,⟨Z1881,(R Z5257 u127 127),Z1881,Z1881⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6354 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z359,Z3767,(R (R Z7428 u21 21) u85 85),Z359⟩,⟨(R u96 Z1232 96),Z4667,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),(R Z5480 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z6670,Z2946,Z2946⟩⟩,⟨⟨Z591,Z4002,Z7605,Z591⟩,⟨(R u96 Z1457 96),(R Z4848 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),(R Z5815 u127 127),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3157 u127 127),Z6853,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z745,Z4190,Z745,Z745⟩,⟨(R u32 Z1639 32),Z5070,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z6100,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R (R Z7113 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3649,Z7319,(R Z273 u2 2)⟩,⟨Z1036,Z4490,Z1036,Z1036⟩,⟨Z1911,Z5287,Z1911,Z1911⟩,⟨Z2743,Z6440,Z2743,Z2743⟩⟩,⟨⟨Z404,Z3830,Z7463,Z404⟩,⟨Z1314,Z4721,Z1314,Z1314⟩,⟨(R u112 Z2073 112),Z5644,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6739,Z2988,Z2988⟩⟩,⟨⟨(R Z640 u9 9),Z4050,(R (R Z7660 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4911,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R Z5872 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u110 110),(R Z6921 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z775,Z4246,Z775,Z775⟩,⟨(R u96 Z1656 96),(R Z5114 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6168,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R (R Z7177 u74 74) u89 89),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3491,(R Z7220 u74 74),Z141⟩,⟨(R (R Z907 u2 2) u50 50),Z4318,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5160,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R Z6216 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z309,Z3684,Z7363,Z309⟩,⟨(R Z1143 u85 85),Z4554,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1966,(R Z5411 u127 127),Z1966,Z1966⟩,⟨(R Z2785 u114 114),(R (R Z6484 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z531,Z3873,(R Z7513 u89 89),Z531⟩,⟨Z1374,Z4757,Z1374,Z1374⟩,⟨(R Z2133 u97 97),(R Z5724 u127 127),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3077 u59 59),Z6786,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z669,Z4098,(R Z7711 u89 89),Z669⟩,⟨(R u96 Z1560 96),Z4953,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,Z6004,Z2310,Z2310⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3533,(R Z7258 u74 74),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z988 u67 67) u115 115),Z4361,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u98 Z1857 98),Z5209,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2646,(R (R Z6302 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z340,Z3735,Z7410,Z340⟩,⟨Z1201,Z4614,Z1201,Z1201⟩,⟨(R u119 Z2015 119),Z5441,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2869 119),Z6576,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z560 u67 67),Z3967,Z7556,(R Z560 u67 67)⟩,⟨(R u32 Z1426 32),(R Z4798 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,Z5758,Z2202,Z2202⟩,⟨Z3125,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3125,Z3125⟩⟩,⟨⟨(R Z721 u110 110),Z4147,Z7807,(R Z721 u110 110)⟩,⟨(R u96 Z1601 96),Z5057,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3355,Z7075,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3613,Z7298,(R Z244 u85 85)⟩,⟨Z1017,Z4434,Z1017,Z1017⟩,⟨Z1891,Z5261,Z1891,Z1891⟩,⟨Z2681,Z6378,Z2681,Z2681⟩⟩,⟨⟨Z375,Z3774,(R Z7435 u89 89),Z375⟩,⟨(R u96 Z1241 96),(R Z4690 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R Z5507 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z6688,Z2965,Z2965⟩⟩,⟨⟨(R Z614 u74 74),Z4014,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z614 u74 74)⟩,⟨Z1473,Z4868,Z1473,Z1473⟩,⟨(R u123 Z2231 123),(R Z5849 u127 127),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3176,Z6862,Z3176,Z3176⟩⟩,⟨⟨Z749,Z4206,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5083,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6112,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3413,(R Z7122 u89 89),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z282,Z3656,Z7329,Z282⟩,⟨Z1040,Z4514,Z1040,Z1040⟩,⟨(R Z1920 u97 97),Z5304,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2754,(R (R Z6457 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z450 65),Z3847,Z7478,(R u65 Z450 65)⟩,⟨Z1324,Z4733,Z1324,Z1324⟩,⟨Z2083,(R Z5652 u127 127),Z2083,Z2083⟩,⟨(R Z2996 u114 114),(R Z6751 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z645,Z4055,(R (R Z7666 u21 21) u85 85),Z645⟩,⟨(R u32 Z1522 32),Z4916,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z5954,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3234 u59 59),(R Z6935 u89 89),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5126 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2432 112),(R Z6180 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3446,(R Z7185 u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3498,(R (R (R Z7229 u21 21) u74 74) u85 85),Z161⟩,⟨(R (R Z932 u66 66) u114 114),Z4327,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u112 Z2484 112),Z6236,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z316,Z3703,Z7369,Z316⟩,⟨Z1147,Z4566,Z1147,Z1147⟩,⟨Z1978,Z5418,Z1978,Z1978⟩,⟨(R u119 Z2829 119),(R (R Z6492 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3877,(R Z7521 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨Z1403,Z4762,Z1403,Z1403⟩,⟨Z2143,Z5738,Z2143,Z2143⟩,⟨(R u123 Z3082 123),(R Z6795 u89 89),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨Z677,Z4110,(R Z7722 u89 89),Z677⟩,⟨(R u32 Z1573 32),Z4986,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z6018,Z2315,Z2315⟩,⟨Z3326,(R (R Z7042 u74 74) u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3553,(R Z7264 u74 74),(R u1 Z195 1)⟩,⟨Z992,Z4378,Z992,Z992⟩,⟨Z1863,(R Z5221 u127 127),Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),Z6324,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3758,Z7415,(R Z347 u67 67)⟩,⟨(R u32 Z1210 32),Z4630,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2019 119),Z5459,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2876 119),Z6608,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z565,Z3978,(R (R Z7570 u21 21) u85 85),Z565⟩,⟨(R u96 Z1440 96),Z4804,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u59 59),(R Z5782 u127 127),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3139,(R (R Z6823 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z736,Z4162,Z736,Z736⟩,⟨(R u32 Z1628 32),Z5062,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2343 u110 110),Z6066,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z255,Z3617,Z7302,Z255⟩,⟨Z1025,Z4450,Z1025,Z1025⟩,⟨Z1896,Z5265,Z1896,Z1896⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6392,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z380,Z3800,(R Z7441 u89 89),Z380⟩,⟨(R u96 Z1247 96),Z4702,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R Z5541 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6719 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z620,Z4033,(R (R (R Z7640 u21 21) u85 85) u89 89),Z620⟩,⟨(R Z1490 u21 21),(R Z4900 u127 127),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u123 Z2235 123),(R Z5862 u127 127),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3184,Z6887,Z3184,Z3184⟩⟩,⟨⟨Z764,Z4218,Z764,Z764⟩,⟨(R u96 Z1648 96),Z5094,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,Z7144,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z289,Z3663,(R (R Z7335 u21 21) u85 85),Z289⟩,⟨(R Z1116 u21 21),Z4523,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,(R Z5312 u127 127),Z1934,Z1934⟩,⟨Z2762,(R (R Z6462 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z475,Z3858,(R (R Z7489 u21 21) u85 85),Z475⟩,⟨Z1348,Z4739,Z1348,Z1348⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5679 u127 127),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u123 Z3029 123),(R Z6758 u74 74),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z651,Z4066,(R (R Z7672 u21 21) u85 85),Z651⟩,⟨(R u32 Z1532 32),Z4921,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z5964 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6959 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4274,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5138,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2457 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R (R Z7191 u74 74) u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3506,(R (R (R Z7233 u21 21) u74 74) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z941,Z4334,Z941,Z941⟩,⟨(R Z1844 u34 34),(R Z5189 u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2501 49),(R Z6252 u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z323 u3 3),Z3710,Z7396,(R Z323 u3 3)⟩,⟨Z1180,Z4582,Z1180,Z1180⟩,⟨(R Z2002 u55 55),Z5433,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),(R Z6512 u89 89),(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z544,Z3881,Z7539,Z544⟩,⟨(R Z1407 u89 89),Z4768,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u98 Z2164 98),Z5745,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3104,Z6803,Z3104,Z3104⟩⟩,⟨⟨Z690,(R Z4118 u127 127),Z7769,Z690⟩,⟨(R u32 Z1577 32),Z5007,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2320,Z6032,Z2320,Z2320⟩,⟨Z3333,Z7053,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3561,(R Z7272 u74 74),(R u1 Z207 1)⟩,⟨Z1002,Z4398,Z1002,Z1002⟩,⟨Z1873,Z5240,Z1873,Z1873⟩,⟨Z2673,Z6348,Z2673,Z2673⟩⟩,⟨⟨(R Z352 u67 67),Z3762,(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z352 u67 67)⟩,⟨(R u32 Z1218 32),(R Z4646 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2023 119),Z5464,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),Z6634,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z586,Z3989,(R (R Z7575 u21 21) u85 85),Z586⟩,⟨(R u96 Z1450 96),Z4811,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2223 123),(R Z5810 u127 127),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3153 u127 127),(R Z6833 u89 89),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z740,Z4178,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5066,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),Z6080,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R (R Z7109 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z267,Z3642,(R Z7309 u89 89),Z267⟩,⟨Z1030,(R Z4466 u127 127),Z1030,Z1030⟩,⟨Z1901,Z5277,Z1901,Z1901⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6404 u21 21) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z386,Z3826,Z7455,Z386⟩,⟨(R (R Z1279 u9 9) u57 57),Z4713,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),(R Z5597 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,(R Z6731 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z628,Z4041,(R (R Z7654 u21 21) u85 85),Z628⟩,⟨(R (R Z1514 u85 85) u89 89),Z4905,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),(R Z5867 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,(R Z6904 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z771,Z4234,Z771,Z771⟩,⟨(R u96 Z1652 96),Z5104,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6148,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,Z7166,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3670,(R (R Z7340 u21 21) u85 85),(R Z296 u66 66)⟩,⟨Z1133,Z4534,Z1133,Z1133⟩,⟨(R u98 Z1951 98),Z5368,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2770,(R (R Z6468 u21 21) u85 85),Z2770,Z2770⟩⟩,⟨⟨(R Z482 u9 9),Z3862,(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z482 u9 9)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4746,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2113,(R Z5701 u127 127),Z2113,Z2113⟩,⟨(R (R u123 (R Z3047 u115 115) 123) u127 127),Z6766,(R (R u123 (R Z3047 u115 115) 123) u127 127),(R (R u123 (R Z3047 u115 115) 123) u127 127)⟩⟩,⟨⟨Z657,Z4078,(R (R Z7679 u21 21) u85 85),Z657⟩,⟨(R u96 Z1546 96),Z4930,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z5981 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6975 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4290,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5143,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R Z6198 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,(R Z7199 u74 74),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42006 ok42006)
