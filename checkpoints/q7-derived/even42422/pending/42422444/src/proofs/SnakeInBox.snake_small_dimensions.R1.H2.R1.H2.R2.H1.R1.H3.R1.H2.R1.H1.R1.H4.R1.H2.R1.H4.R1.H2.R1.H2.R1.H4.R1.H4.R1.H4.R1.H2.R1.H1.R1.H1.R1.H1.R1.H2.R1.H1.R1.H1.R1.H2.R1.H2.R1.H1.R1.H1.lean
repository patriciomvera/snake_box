import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s14917 : Store4 := (node (node (node (node (node (lf 2113546) (lf 1107989974287310998) (lf 16577896691) (lf 91269531746326)) (node (lf 113811198713999) (lf 1646665) (lf 3162371) (lf 129755928952906)) (node (lf 120958896808090) (lf 6376054855) (lf 3539291) (lf 120958896808090)) (node (lf 1417261) (lf 1827033) (lf 135249057988616) (lf 1417261))) (node (node (lf 10134610055) (lf 12685107355) (lf 140204444672215) (lf 9076545766473557393434)) (node (lf 18522472472) (lf 12175328519691929477130) (lf 3211535) (lf 135256305746036)) (node (lf 125905424130181) (lf 14564384969) (lf 3309941) (lf 125905424130181)) (node (lf 12819226791) (lf 16443613413) (lf 84671790792716) (lf 12819226791))) (node (node (lf 110512261243017) (lf 12685058205) (lf 1121531563521802424) (lf 91270471270436)) (node (lf 1677910025) (lf 1062963875027697804) (lf 3309861) (lf 9076861061328427384936)) (node (lf 1035927981531660455) (lf 121510733373595) (lf 954846693550129168) (lf 1035927981531660455)) (node (lf 3959873589) (lf 136904835899561) (lf 111060070252556) (lf 3959873589))) (node (node (lf 9887797121270329483274) (lf 1564857) (lf 2072701) (lf 127554489745446)) (node (lf 120407194837147) (lf 14027448465) (lf 3350935) (lf 120407194837147)) (node (lf 128105521160359) (lf 16980353237) (lf 954875283268796468) (lf 128105521160359)) (node (lf 1098981675520925860) (lf 68726792478765) (lf 1163278) (lf 1098981675520925860)))) (node (node (node (lf 1204359) (lf 12416639145) (lf 204517216788532) (lf 129752439291926)) (node (lf 927837190414786694) (lf 119310502125705) (lf 3227907) (lf 129757942218856)) (node (lf 87421577519247) (lf 65426780905495) (lf 3162467) (lf 87421577519247)) (node (lf 11879686285) (lf 1777873) (lf 134149546344456) (lf 11879686285))) (node (node (lf 13355901063) (lf 16845889723) (lf 9372063017957968363702) (lf 1261594)) (node (lf 1252047979033067543) (lf 119860459299010) (lf 3293461) (lf 9224281872839343685702)) (node (lf 1026919682631073957) (lf 14564368537) (lf 3309943) (lf 1026919682631073957)) (node (lf 855780697969049742) (lf 15638257863) (lf 91268860657676) (lf 855780697969049742))) (node (node (lf 7379454317793297612932) (lf 4228341815) (lf 68727732002907) (lf 127554355527716)) (node (lf 119309428007049) (lf 43435743043599) (lf 3309863) (lf 137454792163436)) (node (lf 1384489) (lf 999920078253801626) (lf 954857688666570768) (lf 1384489)) (node (lf 20535787574) (lf 136904835670185) (lf 135249326424076) (lf 20535787574))) (node (node (lf 95118293049477) (lf 1515697) (lf 14020088513050138345532) (lf 135251071254566)) (node (lf 120407194820755) (lf 16174948553) (lf 3293511) (lf 120407194820755)) (node (lf 101716168319113) (lf 14967070935) (lf 78074452492296) (lf 101716168319113)) (node (lf 7986405415) (lf 139104127590573) (lf 7453376396575170412558) (lf 7986405415)))) (node (node (node (lf 9463472261) (lf 12416622745) (lf 9298276040563618513076) (lf 137449020801046)) (node (lf 79724190736521) (lf 1044949476249747592) (lf 3318163) (lf 137454523727976)) (node (lf 999903581552459918) (lf 135804653068487) (lf 3309923) (lf 999903581552459918)) (node (lf 15906218149) (lf 1990885) (lf 78074720927756) (lf 15906218149))) (node (node (lf 40133852274697) (lf 8389107771) (lf 9372058511608756486326) (lf 108861986488346)) (node (lf 118209782145171) (lf 130306155323595) (lf 3244315) (lf 9076897071433748742214)) (node (lf 1368103) (lf 9150562459341049888920) (lf 3244411) (lf 1368103)) (node (lf 11879702673) (lf 15503777959) (lf 127552744914956) (lf 11879702673))) (node (node (lf 1812045835) (lf 17114325179) (lf 139105067032763) (lf 135250937036836)) (node (lf 118759605084296) (lf 113813078204559) (lf 3195187) (lf 118759605084296)) (node (lf 57727112224777) (lf 8389369947) (lf 954873082366459928) (lf 57727112224777)) (node (lf 958517) (lf 9150666052579047833768) (lf 9076473702282449567758) (lf 958517))) (node (node (lf 918820095555379332) (lf 1630279) (lf 139104127525053) (lf 111063962566726)) (node (lf 981871590655615122) (lf 2768982) (lf 3342667) (lf 981871590655615122)) (node (lf 8560118009301034123400) (lf 14967038159) (lf 90169080578056) (lf 8560118009301034123400)) (node (lf 101717107859607) (lf 1080994217999302828) (lf 111060204470286) (lf 101717107859607)))) (node (node (node (lf 9597689991) (lf 16711622809) (lf 9298276040562678857908) (lf 137449020801046)) (node (lf 936845489248239752) (lf 58829979639883) (lf 3547567) (lf 137454792163436)) (node (lf 160532187643941) (lf 1108007568621101206) (lf 3285391) (lf 160532187643941)) (node (lf 8707709976289488437388) (lf 133056343867586) (lf 82472767504396) (lf 8707709976289488437388))) (node (node (lf 1188989886728962057) (lf 12685107373) (lf 136905775554777) (lf 129752707727386)) (node (lf 7896026202252887867526) (lf 130305886871693) (lf 3490077) (lf 134153975529546)) (node (lf 96218610196615) (lf 6107521051) (lf 3539325) (lf 96218610196615)) (node (lf 16174686381) (lf 136905372803303) (lf 135249326424076) (lf 16174686381))) (node (node (lf 5033385995) (lf 12819226783) (lf 1144052860663513274) (lf 111061680865316)) (node (lf 50031738707979) (lf 999913480378695822) (lf 3522871) (lf 50031738707979)) (node (lf 128104447402149) (lf 14832853197) (lf 954862088592195628) (lf 128104447402149)) (node (lf 103366442524836) (lf 8255266891) (lf 108861181181966) (lf 103366442524836))) (node (node (lf 9961593097067841052682) (lf 118211393167559) (lf 140204578889951) (lf 134153707094086)) (node (lf 1286173) (lf 16376332501) (lf 3277139) (lf 1286173)) (node (lf 12483674284) (lf 14966972575) (lf 111059801817096) (lf 12483674284)) (node (lf 135802505322663) (lf 132507057856689) (lf 137448483930126) (lf 135802505322663))))) (node (node (node (node (lf 1106053) (lf 8120639543) (lf 16846332147) (lf 91269531746326)) (node (lf 113811198828687) (lf 57729796874311) (lf 3187075) (lf 1654858)) (node (lf 120958896808076) (lf 7986667591) (lf 3318163) (lf 120958896808076)) (node (lf 59926403915789) (lf 1827025) (lf 137448081276936) (lf 59926403915789))) (node (node (lf 11208351879) (lf 16845873339) (lf 140204444672183) (lf 108861986488346)) (node (lf 18522472476) (lf 12175328519692063694858) (lf 3244303) (lf 137455329034356)) (node (lf 99517413499013) (lf 16711885015) (lf 3342709) (lf 99517413499013)) (node (lf 11745419407) (lf 15906676901) (lf 9224065668171392303116) (lf 11745419407))) (node (node (lf 6198790635083801870468) (lf 16980091061) (lf 1121531562716496056) (lf 91270471270436)) (node (lf 10330573028832560988168) (lf 1062970472097464460) (lf 3326245) (lf 134155988795496)) (node (lf 1035923583082487942) (lf 138003676356811) (lf 8855121781696298680336) (lf 1035923583082487942)) (node (lf 168229171806260) (lf 128108474212521) (lf 127552744914956) (lf 168229171806260))) (node (node (lf 95117487743109) (lf 1564849) (lf 68727732084845) (lf 129753513033766)) (node (lf 120407060603027) (lf 14027432137) (lf 3547567) (lf 120407060603027)) (node (lf 128104447402121) (lf 16980353229) (lf 1080980470881976372) (lf 128104447402121)) (node (lf 1499191) (lf 68727060930637) (lf 134149948997646) (lf 1499191)))) (node (node (node (lf 1597575) (lf 12416639129) (lf 204517485223988) (lf 1228822)) (node (lf 927837191354310790) (lf 128106595147913) (lf 3252619) (lf 1900648)) (node (lf 105014031999119) (lf 135804250415303) (lf 3195235) (lf 105014031999119)) (node (lf 15906250925) (lf 122060556402896) (lf 135249057988616) (lf 15906250925))) (node (node (lf 13356032135) (lf 138001528610971) (lf 9372063017957968232630) (lf 134150754304026)) (node (lf 100615985504407) (lf 119860593516738) (lf 3326229) (lf 134153707094086)) (node (lf 1026915284316102788) (lf 16711885001) (lf 3449251) (lf 1026915284316102788)) (node (lf 3288703017) (lf 15638257831) (lf 91268860657676) (lf 3288703017))) (node (node (lf 7379454317793767399558) (lf 12819325111) (lf 68727731871803) (lf 129753378816036)) (node (lf 118757524684936) (lf 114912858300615) (lf 3326247) (lf 137455463252086)) (node (lf 22542605918217) (lf 1126021967399051418) (lf 954873081829589008) (lf 22542605918217)) (node (lf 1482805) (lf 9150666052579048063144) (lf 137448349712396) (lf 1482805))) (node (node (lf 112711552835717) (lf 104466222612656) (lf 139105067245805) (lf 111061815083046)) (node (lf 120409073901723) (lf 14027399313) (lf 3342663) (lf 120409073901723)) (node (lf 128105521160357) (lf 14967070927) (lf 9076437670186895654920) (lf 128105521160357)) (node (lf 7986405399) (lf 139104127393965) (lf 8560181040999756775438) (lf 7986405399)))) (node (node (node (lf 11074084997) (lf 16711622837) (lf 9298276040563618382004) (lf 108861718052886)) (node (lf 114908697043081) (lf 1044953874296258696) (lf 3326211) (lf 1933420)) (node (lf 999903581552427150) (lf 135804116066455) (lf 3342691) (lf 999903581552427150)) (node (lf 12684992653) (lf 1876163) (lf 7305550241306580729868) (lf 12684992653))) (node (node (lf 40134926016521) (lf 8389107757) (lf 2039929) (lf 9002902905366661087258)) (node (lf 6715326495144419672198) (lf 114912724082829) (lf 3277083) (lf 9224471024023693590598)) (node (lf 161631296618535) (lf 1794139) (lf 3441021) (lf 161631296618535)) (node (lf 16174686383) (lf 1908841) (lf 129751768203276) (lf 16174686383))) (node (node (lf 5033271307) (lf 12819292335) (lf 140204578660539) (lf 137449960325156)) (node (lf 1269787) (lf 122609439694991) (lf 3277107) (lf 1269787)) (node (lf 97318121824421) (lf 6241869853) (lf 954862087652671518) (lf 97318121824421)) (node (lf 7852171301) (lf 9150666052578913616040) (lf 84671925010446) (lf 7852171301))) (node (node (lf 918828891648401540) (lf 179225630408775) (lf 1139548161054572732) (lf 127556637229126)) (node (lf 981886983952629915) (lf 2768986) (lf 3162451) (lf 981886983952629915)) (node (lf 8560118009301034107016) (lf 17114587351) (lf 91268592222216) (lf 8560118009301034107016)) (node (lf 135802102669479) (lf 1135039063399170220) (lf 9076842997451894620174) (lf 135802102669479)))) (node (node (node (lf 10134560903) (lf 1531963) (lf 2023543) (lf 9224480004834669281302)) (node (lf 10403111059) (lf 58829174300683) (lf 3178761) (lf 1998964)) (node (lf 160532187676709) (lf 1108004270018969750) (lf 3482023) (lf 160532187676709)) (node (lf 1433647) (lf 15906709733) (lf 9076473701182937939980) (lf 1433647))) (node (node (lf 84122371432581) (lf 12685107357) (lf 136905775554745) (lf 135250265948186)) (node (lf 7896026205551489900678) (lf 130306155323533) (lf 3178789) (lf 135253487173706)) (node (lf 100617059360903) (lf 8255135771) (lf 3383707) (lf 100617059360903)) (node (lf 11879653521) (lf 132506789404841) (lf 137448349712396) (lf 11879653521))) (node (node (lf 1155085) (lf 17114325167) (lf 1144052860663316666) (lf 137449960325156)) (node (lf 10404368998033204142090) (lf 14027448525) (lf 3359035) (lf 10404368998033204142090)) (node (lf 97318121824393) (lf 16980353243) (lf 954875282731925548) (lf 97318121824393)) (node (lf 134153036562613) (lf 1941613) (lf 111060204470286) (lf 134153036562613))) (node (node (lf 9961593105863934074890) (lf 8486430125394151096454) (lf 140204578693311) (lf 135253218738246)) (node (lf 1946378253) (lf 16376365269) (lf 3293523) (lf 1946378253)) (node (lf 1425580) (lf 17114587295) (lf 129751499767816) (lf 1425580)) (node (lf 135801968320663) (lf 132506990739664) (lf 6125012669280108625942) (lf 135801968320663))))) (node (node (node (node (lf 1204357) (lf 8120639513) (lf 16846348531) (lf 108861718052886)) (node (lf 783713206245908614) (lf 57729259986953) (lf 3195139) (lf 134153975529546)) (node (lf 1302559) (lf 5839052823) (lf 3490145) (lf 1302559)) (node (lf 11068532865974057410572) (lf 1810649) (lf 111059801817096) (lf 11068532865974057410572))) (node (node (lf 13355835527) (lf 138001394393243) (lf 136905775308983) (lf 127553684439066)) (node (lf 1237015) (lf 120410416455883) (lf 3178773) (lf 137455463252086)) (node (lf 125906229502117) (lf 14564384921) (lf 3211639) (lf 125906229502117)) (node (lf 12819226767) (lf 16443547813) (lf 90169349013516) (lf 12819226767))) (node (node (lf 7379382255801213173892) (lf 12684992669) (lf 1121530463204868280) (lf 108862657576996)) (node (lf 101715094462601) (lf 1062970472298815628) (lf 3162407) (lf 135255500439656)) (node (lf 1035927981128999046) (lf 122610245001371) (lf 9297843639466133225488) (lf 1035927981128999046)) (node (lf 20535754804) (lf 136905372803273) (lf 9076842996352382992396) (lf 20535754804))) (node (node (lf 112710479126669) (lf 1548473) (lf 68727329366077) (lf 1359910)) (node (lf 120409073885339) (lf 16174948557) (lf 3162439) (lf 120409073885339)) (node (lf 97318121808009) (lf 14832738461) (lf 76974940848136) (lf 97318121808009)) (node (lf 4228309031) (lf 68727060930605) (lf 135249460641806) (lf 4228309031)))) (node (node (node (lf 1597587) (lf 16711622839) (lf 139104933028021) (lf 134150485868566)) (node (lf 1187857) (lf 1044953874766045382) (lf 3260675) (lf 134155988795496)) (node (lf 122606218043535) (lf 119311441649815) (lf 3228003) (lf 122606218043535)) (node (lf 12684992677) (lf 2900074) (lf 137448081276936) (lf 12684992677))) (node (node (lf 1122313) (lf 16845856923) (lf 9150697582724241866934) (lf 135250265948186)) (node (lf 118209782161559) (lf 1679437) (lf 3211543) (lf 135253218738246)) (node (lf 1026919682362613892) (lf 14564270233) (lf 3187075) (lf 1026919682362613892)) (node (lf 11879702701) (lf 16577781959) (lf 108861046964236) (lf 11879702701))) (node (node (lf 7379454317793767399556) (lf 12819325103) (lf 13946297033705294348346) (lf 1343524)) (node (lf 118759605084310) (lf 114912858300559) (lf 3457325) (lf 118759605084310)) (node (lf 57727112241189) (lf 1126020867820175514) (lf 954855490180153368) (lf 57727112241189)) (node (lf 434213) (lf 8855486620552901755048) (lf 82472901722126) (lf 434213))) (node (node (lf 112711552966797) (lf 1630403) (lf 139105067245789) (lf 129753513033766)) (node (lf 120409073868947) (lf 16174948497) (lf 3244363) (lf 120409073868947)) (node (lf 128104447385737) (lf 17114587355) (lf 82472499068936) (lf 128104447385737)) (node (lf 65424633159703) (lf 1135039063399366860) (lf 108861181181966) (lf 65424633159703)))) (node (node (node (lf 11074117765) (lf 12416524441) (lf 9150688575524852891828) (lf 9002902903167637831702)) (node (lf 936845489248256140) (lf 1044953874766045320) (lf 3350935) (lf 134156257230956)) (node (lf 1351717) (lf 1108007568621101254) (lf 3211625) (lf 1351717)) (node (lf 15906349229) (lf 1990887) (lf 7453124193896525578252) (lf 15906349229))) (node (node (lf 40134926082057) (lf 8389107741) (lf 66528440393833) (lf 9224263834251578359834)) (node (lf 7895918115861830975622) (lf 130306960629963) (lf 3293467) (lf 127556905664586)) (node (lf 161631833489447) (lf 6241869899) (lf 3473789) (lf 161631833489447)) (node (lf 11879686313) (lf 62129453998121) (lf 1146892) (lf 11879686313))) (node (node (lf 1812062219) (lf 12819292319) (lf 138005018534075) (lf 108862657576996)) (node (lf 50029725442059) (lf 999913480378728646) (lf 3309875) (lf 50029725442059)) (node (lf 101716168335525) (lf 8389369885) (lf 954862088323760168) (lf 101716168335525)) (node (lf 134702591025317) (lf 8255283307) (lf 84671925010446) (lf 134702591025317))) (node (node (lf 918828892453732493) (lf 179226167279687) (lf 1139548160517701820) (lf 129755660517446)) (node (lf 981886983818403986) (lf 22683533398) (lf 3195219) (lf 981886983818403986)) (node (lf 12550791341) (lf 14967038111) (lf 91268592222216) (lf 12550791341)) (node (lf 135802102669463) (lf 1135037413527748780) (lf 134149948997646) (lf 135802102669463)))) (node (node (node (lf 11208302727) (lf 8254873627) (lf 66528440148023) (lf 90170288537626)) (node (lf 10335994003) (lf 58829979607051) (lf 3211529) (lf 2015350)) (node (lf 95119098552453) (lf 1108007568553853078) (lf 3178869) (lf 95119098552453)) (node (lf 11879702695) (lf 16443580645) (lf 84671790792716) (lf 11879702695))) (node (node (lf 92918464454789) (lf 16980091067) (lf 136905641238745) (lf 137449289236506)) (node (lf 7896026205551422750854) (lf 130306960629901) (lf 3195173) (lf 137452510462026)) (node (lf 127005875364007) (lf 104576584825608357357895706) (lf 963877533110681628) (lf 127005875364007)) (node (lf 16174686377) (lf 132506789388489) (lf 108861046964236) (lf 16174686377))) (node (node (lf 15944059559947) (lf 17114325151) (lf 1135045111048782010) (lf 108862791794726)) (node (lf 10404369013426366930954) (lf 14027448521) (lf 3506491) (lf 10404369013426366930954)) (node (lf 128104984289447) (lf 14832853149) (lf 1080980470345105452) (lf 128104984289447)) (node (lf 134152768102564) (lf 68727060930667) (lf 127552879132686) (lf 134152768102564))) (node (node (lf 9961593105864873598986) (lf 8486466154191170060422) (lf 140204511576254) (lf 137452242026566)) (node (lf 10478164998020038606860) (lf 1761367) (lf 3342675) (lf 10478164998020038606860)) (node (lf 1523884) (lf 1585318752055656528) (lf 1114120) (lf 1523884)) (node (lf 855785096552431766) (lf 132506990543024) (lf 9076491721079005593622) (lf 855785096552431766))))) (node (node (node (node (lf 1597573) (lf 12416639157) (lf 2007157) (lf 127553416003606)) (node (lf 927828394321764486) (lf 128107668906183) (lf 3219847) (lf 137452510462026)) (node (lf 17044242358287) (lf 7986667543) (lf 3514795) (lf 17044242358287)) (node (lf 11879686309) (lf 1810641) (lf 129751499767816) (lf 11879686309))) (node (node (lf 11208417415) (lf 12819325083) (lf 135805995245751) (lf 129752707727386)) (node (lf 30238650343447) (lf 113263389532354) (lf 3277077) (lf 111063962566726)) (node (lf 810742502202318980) (lf 16711885013) (lf 3252619) (lf 810742502202318980)) (node (lf 105015105872015) (lf 16577798375) (lf 90169349013516) (lf 105015105872015))) (node (node (lf 7379454313395251101828) (lf 16980091053) (lf 2056315) (lf 111061680865316)) (node (lf 119307280507017) (lf 1695823) (lf 3211559) (lf 9224480049914646020200)) (node (lf 1035927981531652230) (lf 138003407790235) (lf 954855489643282448) (lf 1035927981531652230)) (node (lf 20535787572) (lf 136905372803241) (lf 129751768203276) (lf 20535787572))) (node (node (lf 112711552868493) (lf 1548465) (lf 14020088513050675216444) (lf 134151559610406)) (node (lf 102815008776339) (lf 14027432081) (lf 3211591) (lf 102815008776339)) (node (lf 128104984289445) (lf 16980353181) (lf 9076428662987640897544) (lf 128104984289445)) (node (lf 3691307031) (lf 13429788191944845393964) (lf 137448483930126) (lf 3691307031)))) (node (node (node (lf 106662426886276) (lf 12416622761) (lf 9298276040563618513108) (lf 135249997512726)) (node (lf 9346855575561) (lf 972891882211819656) (lf 3293443) (lf 135255500439656)) (node (lf 999903581552459926) (lf 135804250415255) (lf 3260771) (lf 999903581552459926)) (node (lf 11611185293) (lf 1892581) (lf 5682236762817187397644) (lf 11611185293))) (node (node (lf 22541666230281) (lf 1126004373065261210) (lf 9372063017957162926262) (lf 7453376403172240179226)) (node (lf 100615985488019) (lf 59928551710733) (lf 3424537) (lf 137452242026566)) (node (lf 1026919682631049348) (lf 16711884953) (lf 3219847) (lf 1026919682631049348)) (node (lf 11879702697) (lf 16577781927) (lf 111060070252556) (lf 11879702697))) (node (node (lf 1006739467) (lf 12819325087) (lf 139105067229371) (lf 134151425392676)) (node (lf 972878684850667656) (lf 122609439695047) (lf 3162419) (lf 972878684850667656)) (node (lf 57727112241161) (lf 1126021967331803290) (lf 954862087250018328) (lf 57727112241161)) (node (lf 7852171301) (lf 9150634525732254580904) (lf 82472901722126) (lf 7852171301))) (node (node (lf 774704907479523460) (lf 1663171) (lf 139104664527037) (lf 137450094542886)) (node (lf 837756402579759250) (lf 22683533398) (lf 3293515) (lf 837756402579759250)) (node (lf 6789194545579406164104) (lf 14967070879) (lf 84671522357256) (lf 6789194545579406164104)) (node (lf 93696104730989123407757334) (lf 1135039063399366828) (lf 9076689875064563744782) (lf 93696104730989123407757334)))) (node (node (node (lf 90169349832837) (lf 16711622825) (lf 9298262528114529304756) (lf 111060741341206)) (node (lf 936845489248256136) (lf 1663051) (lf 3514795) (lf 135255768875116)) (node (lf 160531650773029) (lf 999917878962077846) (lf 3178861) (lf 160531650773029)) (node (lf 15906218125) (lf 1892547) (lf 78074720927756) (lf 15906218125))) (node (node (lf 1188989886728896521) (lf 12685107381) (lf 136905775554793) (lf 111061009776666)) (node (lf 7896026205551489900690) (lf 121509793849485) (lf 3375389) (lf 129755928952906)) (node (lf 161631833538599) (lf 8255135819) (lf 3506557) (lf 161631833538599)) (node (lf 11879686289) (lf 1621361843598065704) (lf 134149814779916) (lf 11879686289))) (node (node (lf 5033287691) (lf 17114325175) (lf 1144052860663513306) (lf 9002902910864219226148)) (node (lf 50031738724379) (lf 999913480378728590) (lf 3326259) (lf 50031738724379)) (node (lf 92919941079177) (lf 14832853205) (lf 954873083440201768) (lf 92919941079177)) (node (lf 134702859460773) (lf 7315742795) (lf 90169483231246) (lf 134702859460773))) (node (node (lf 918828892453707908) (lf 179226167328839) (lf 1139544861982818492) (lf 1622086)) (node (lf 981886983952621714) (lf 14765719765) (lf 3227987) (lf 981886983952621714)) (node (lf 12483674284) (lf 17114587343) (lf 108860778528776) (lf 12483674284)) (node (lf 105015642742935) (lf 132507057856721) (lf 135249460641806) (lf 105015642742935)))) (node (node (node (lf 13355786375) (lf 11585104751533025091610) (lf 1684412239320891446) (lf 91269800181786)) (node (lf 151736094523416) (lf 12175328513094859710474) (lf 3244301) (lf 2048122)) (node (lf 125905692598437) (lf 14564384981) (lf 3277173) (lf 125905692598437)) (node (lf 11879702671) (lf 15638241445) (lf 8707556834106585333772) (lf 11879702671))) (node (node (lf 110512261111941) (lf 12685058221) (lf 136905641107641) (lf 9076897047244492931098)) (node (lf 1253401) (lf 990906280989769868) (lf 3260709) (lf 129757942218856)) (node (lf 819750800968704134) (lf 138003542139083) (lf 1135024766928781398) (lf 819750800968704134)) (node (lf 16174686353) (lf 132506789388457) (lf 9002902897670079692812) (lf 16174686353))) (node (node (lf 24740957888523) (lf 1564861) (lf 1144052310303523002) (lf 111061815083046)) (node (lf 10404369013426501148682) (lf 16174948559) (lf 3522875) (lf 10404369013426501148682)) (node (lf 101716168335497) (lf 14832804045) (lf 954873084245508148) (lf 101716168335497)) (node (lf 134153036538020) (lf 68726792478797) (lf 129751902421006) (lf 134153036538020))) (node (node (lf 96217938927759) (lf 8486466157489704943750) (lf 140204243140798) (lf 127556905664586)) (node (lf 103914386186381) (lf 5973401671) (lf 3490139) (lf 103914386186381)) (node (lf 1523886) (lf 1827037) (lf 134149546344456) (lf 1523886)) (node (lf 1107989974287311014) (lf 132506722107568) (lf 90170020102166) (lf 1107989974287311014))))))
set_option maxRecDepth 524288 in
private def p14917 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7c0d983fe8fd30ec413d47e7871e0fd43f2c3ef0fc70b941ff47e180361c4a3efc24f06de03ac0874531836e14c23eec071048a04023edc099036205ea220c425088102ae05580cc8fb305fc0bd8239036e06623ebc32f043203423eac321065a02e23e9c029062609fa222c32f088902ee1cf8128816f02dc00480ba8fa305ec126817c83bf05840f9814483bb077c13281dc87f70ffc1fd81b30f9f062c0bd47cd841209aa3e5c2b90d291ce619987388f93086c0bf4553814e154a3e3c04f091d149627d85208a230bf436f40458122011220fc22d02f90f961f28562876f144429283b70eca107a3e2c21b0df11f0e0a781328ab30a8c3a882ee80f7128403d43e587ca15623e0c02b02891efe37687bd89a607123ddc19b02f51ee600e800e8f6f00ac13e47b5831e005409547b1803a004c0ab80488a2f004c3d843e78a2e0f9a3d9c14d02651ec60ab812a8f5f074c08c46fd8dfa071a265c4cb02651eb61d083988f5708b43a2478782921e1a3d4c01f0e3d1e9e18182f48f4b040c07847a380aa123a3d0c19702f502be057810e8f3f0cdc17a4061809e01823cec1570f311e6e15c82a68f3300740a14797841a110a1fec1b307f91e5601581468f270964088404180820854068479189f60bd23c7c1e302891dee1cf816d05161dec095827b03721db2270c1ed0269137627084dc83b7099c13481da8f1b07ac0e4478b847e06b4135478983d207123c3c1cb02591e061d587808f0b02cc19283148f070b7c13d478182b2050a3bfc1bf011110660ea84188efb0bf4178477b873e05b414583cc8ef3117c22b823d08ed1dde0f586ea888308342204775833604da3b9c14f0269145e28b83d28ee30eac0b081f102891dbe17283fc8edb0b7c1fe476b84c609a410045298296045a28cc5190a511da60e781c48ecf0a1413a476583c605240a2476386720bca3b0c51907191d7e24784d5038908ae1048200844b0894115475d83aa055420c475b83a207123acc2e7012d08ae115826a8eaf10243aac493099d1d4e0e5812682a3054408b475185fa0b1c13f474f89f61302384c24708ed1bae0e6852c8dbf0744178852f8dee071224fc40308da1172030c08f0dbe127c030452d838a149e375811a8a3f149420f451d886a102228cc4fb05e1141e27682a0853f0abc14f450386720bd227fc3330e99138e107870889bf138c26f44e18a0e13fa000c4e10001135e27084d68957138425544b58a0612d2254c5030951145628c851e8967146425944a78a32129a24fc527093d14462978514893b14bc24e44938a5a14721c6c5110719000624980008e0f005438342a784de0a9a13ec26d04f909ee136827a855309bc154474d88c211723a5c109010d1b3e36784bc8e93086c0c0817c8e8f068c011808a8e8b065c0be403d82e600f404244a38346128a3a1c06b001d1d060d18023028d1cfe13783988e7b08b40bf44278166109c05a473b8d9e1342369c6d304e50c261848276809b01540264711886a107a298c063033112ee1c687110975143628685308e730b1c29d473580421cd239bc19b0de11cd604d810901791cce04d810901ed144e263813489470084084808a8913144c1c6407d8026003a026c10700fa000424484a280970134001804a8e630db423f429386e60c52148c29107120a4a397c2e30e5b0d641c542eb85d60252395c23508d11ca620287188e4b02b410587248e4f00840424725864a0332391c0210e251c860d1817e8e3f0044007471d830201da38dc401073a1c661d38398897314dc28384b88a5710041cc42ab84da0b4415544d987420fba257c33305e5126629584ae83df07bc24c84d88e2f008c00745258a5e1492284c3a5082110661d2812c87a714241c643d187a60e3c1e8441388320e4420946d780261b5a38ac16d02551c4e04d800e8e2314b4284470f87460fba27cc2f5091b000427c8519091914d608480f0893714b424d451b83a6046a282c377071509fe136827e892f100c1cc416f82de05cc217c3ab028d10ae2158395085d0df624b850506f91336266851b0a6912b629784ac89ef0cac22140df81be12c627b852709611c361c282948e1710141cc4709847e06d413544ed89da13da29dc26f0555136e29d84da8e0f063c03745178a5a145a37ac4c70265142e285838c89d31c1c13944e78a0613a2265c6e90989125624a84ca890f121c2738276894314bc25046f18dea04da377c1e90de21bba383c4e90a061322382c48d00011c0e181870184ee1bfe17a84e70a5e13d2276c52709d9120624080008987125426146d980021b6408d44a58a5a129206ec05101f60372241c2f309e6120c28e81d108151bf637b82f289f7140c27d450f871a0bcc28786fb8a3213e2263c38d098e14bc28546f985ea072437bc4fb0a061352370c38d0dc2072237ac4c7090e13440e446f381f6028a0e1c1c30de304dc36684d08ddf07a40e446ed8a1e0e32375c4cf0dd314b425d46e7839e071a372c1d10dc70e340e386e18a1e134e28c84d28913149c24446dd8dba0a8a277c50309dd122e15084ed09161b7e24480008dbb143427646db826e1b4636884c689230e34288848f8922123c00046d9897614b424046d78032003a36ac2770da7139c368c487090b121400046cf8a5e139a286c48b0a1a0e32366c52f098d) (q (ReplayFast.packedGroup 6 0x9d6182827482030404036835d05510c7e18f82f680df01bc0398365020111060c4817c857b0af41c542798056218c0b18799028a110413c48f585660e2c16582a68f530e4c3d448f3859e0aca3acc06f0eb201da173c009000a0a2c0244241848208fc1738267048208fc04b806e91e3124c1e948ef870e0b62226c46308991dd636782728a5b071429684d103021b343ba817a8def1bdc17842e780ee0b9c03748a9849609aa159c2b311511f7615982a705c21f72476c23b020123ae228823d08e523a6402842891cf09ac0f9854e91c700740a2454f82be0512065c0cb0a9d237e12c811284f309e446f88e291cb06c404b48e384f21db41e847bd82321ef425f48e184b611f246fc1b307a11d563aa840a91bb130426a88db823205243c781c491b314ec16d88d30ef1235e27984fd0dd2235626b883891a70ddc16c48d180ea0aa23eec7dd00e5233e19f82a8919b0ae43cd84db06d60b641c382e100e9232e219840886af0d5c1af82a89193232427e85029193016400048c789ce13ec39c48c582f6066c099473984ee0bbe39c82ee9187052c2948133118306043dd48bf8672143a45ec01f051609f245dc31305f700a413e42f985f60e1417c48b9845a117a45bc19b0f4122d619b83d90a1d04de24a86e10f9204da459c87d02f922c620488af85fa078c456c43308591de626d83910ef20aa2455c19301c922a615b838a914f087419d86fc91470c8429d4779856e1de240ec4fd10bd1c76051851b01f21c72161c15705851ffe126881c8fc300443f047f783421fda3edc88d0fb50cb63ff832c8fe706743f9404580220112233c35508cd22460118890904f064441340ab841602aa0efc3a703bd1cae1aa872a911f009c4514865848a223a406c3b110190c761bb831c90c70ea443247b784ba218a222c3b10f6d086610c844488830c8c2204771804e1dc223ac145028e05540a98844819b08540664361848e0d8423a48a584da0ec41cc41d7874a075c094434f839a04621a6c34f06fe0d32451c3af03f6051a227c23d089e11ca450c26904ce07620bcc19102f12026249840a876f10d41db453988ba116c202880889bf137c29c489f858e1b7226dc2b905510cf61a8844b067912de10f84db096d21be1ea886e913b0f5c248489b884611fa44cc40308bd225e18182f0912b06b40cc449f86b2127a449c48d05e50a564448294862f0da418b432986520342448c1a30285223e036881a911b06dc04c488b80aa0002444c27d05ba09fa443c51b03a60e341f0840a8f5b10043d642db85520b6c29d4885880611ac22e48838e0a129c26980a301af035c0e34535800a14d2440c1a5033e09aa41cc1cd0e93046c3a481c6906b086c0be48278746209a2a6c25f045220e441a454782b20f32243c48709e900c62a380310a9921fe09b81c90f93066c3e4487d8436071a37cc3070df121d60e8887490f70c140f386de90f30094168808690ef073443ac527038d21ce0e681c690e310dc208486f88c60f9a233c23508cd20f6170883c8193057c064804a90db083c103814490d70cec17a486982121ccc04d886781de0d7408148658516007c13d431d84da09bc16f82d486370c741c0831a90c70dec0894861803602f242fc33b05e521761bf838705ad1e0e16882a685d30ba43c183fe90b706cc3f582e90fd121661d583cc90af0ebc3854855893600da0fbc02703ee051a429c30505e121461b582d8909f0b941fe42eb828a094c103878a8587007400982eb0422082c161812c8f63063c0be42eb80860bac3d84295852a09f2426c25d06f60442425c35b08e91c36171870d058921260aa82110416049c09480030585210e0ce81751085211e0be817f031a061c422c1a104d5210e0ac839f101f05ec0be880f01760684103882c8fa3063c3e8477b83220e8c1f8416d87520e7c009816d003e04ac0c8877a90830e7c394483f907211f2295c3a50a551f460bd817d0fa2207241ec1b10102025241dc37f058920e612d825102fd1fd612987f4906f096c404483588b6117c201847690670a9c29d827b04fe0c861b48320906306441d183f486eb0dd43c9482f8fa206a240ec015031e1ed4409881d025d20b611b826a9057118c2054829866e0bca413c003103f05f40bd812b103304bc40c8237103d207611b881c904b08b407a4823845a1172410c17d02f6207e126881d835e09aa40dc36502052066097820f0255205e00981690255149617985250a39205600981690259204e0c780150f6a083c09747e980561fa2174c2e907fd20460098157025608fc096480f82b20eac095800302892036015827e901706340be42c3871e0512160c2c3070e0b02404c37708fd1e5600e815f027d0cb61d887948073030401c42a3866e0a8a020c32d0081201e0bf823902f520161bb847c8e5f0884077824502f90d9e402836701e513b60b1879886430c8439742a3854613b417a4805845a116c22f817d01e6100c12384770e8a040a401c19501cb088c0be4075832e1d1403a823b01ca04023ffc3b100561ffa400c17b049608243fc47ff828608240bf824b0ff71fec0bf47fd86ea044a3fdc17b0ff306d411c826a89570bcc25584fc8fef04fc3fac24b02fd1fce0c3817a8fe3008c0d180848fa70eb43e947ef860a1c023f6c3ef07e2090c1b184728fd7) (ReplayFast.packedGroup 6 0x86c3d845cd8f6e03ca13cc279117914de0bd853384361cda28cc30703d61464388430b8a7623cc154410786160a2413e40df820e037c17944e785a220ca250c53b054e0a9615287e90642203224cc287061609f21bec18300c10d4e3c182d10fd2228c40642ff90ca03ca148c1e7091e0922061c6e3073e234a038c0710186081632683a30d25030e31280c30c3e0f5c0388391071e0e3437684fb0a2a0a440e8850f040a225c3b084090f7e0cdc45786a485230a0c1d2887d04310a0e2ff809b0c3908160e883910dda143c27386e481870c1431283d70ec101c62e6876300e2235c061839b0d02182404d82f30672189a061c1cd11aa12a4080852311ae17343b1811500e21f2404d8685080e077405080a305e60bc4205840905fe0c04102835304e20be4250848908921cac299853709320df40618283005a0a442af44a189420ce433f468591aa17344848071109a1e8c44183a10d0a21fc3cc48838b9a01c434085df00b2139448186628f93040446b81cd0b9a1d8c4418407013a148c3e48488910718241d0860c81ab028c06a888290ff0164481487d813618aa429c6630742199a426c62b0742189a3b1c8d5060a1d8c27d848f05ea0a74071477981a602723b1c0710ec621ec429865f09f624023b1c5cd00e21adc1d086b88e0f034c37f45cd8b9a1892346c2c900991896038868289bf137c10f450780b20ce428387628c3f016444e45d790fa1ec22e6c3d701c5169e24a84d710fd154e32583a10c9d09de0e682768a5b0de40874529891e1c1a177c2ef029a143626284878dd20d3a226c5b1073a16da13bc48f0a5908662ff83a50c1903a625284ce80e303a41ce839f0ef201c410c85ff013623da10cc07101d20e7c280868c84070cec10e83d50a1a11320f7c4310432213405b40e98ef218941018071074a03a40f7809b04ee0144314427787220e3c00084850e0a14a429186cd09a60bf4181887f03c61a6c0e88883081222b431641ef8a02182a074c3a507220e3c074809b03de1e640e882770de6229c25484a509aa148427981c5038e1474205840905e20bcc0f1821b08c210cc17e833300ed09de30f84e50ba507be05281ef0d3503a61d282f9013a03a4300860d09ca07bc2e640e9874a0c144658277009e13543cc81d10dbe121c42981c7058e13cc10d853b094a05f407480a1024a154a038c0710b69080e2d387790bae080a47bc64f0c3a074446c45d78a0217fc04d861d00a223da280c27703ce092626484d510fd080e3bc85d683df074414b804f11060004382852909fa148c269830306020bcc2058409038e071419e8203049207bc28045d78bae013c47bc48f120d1a363bc88cb009e175e32084e50bad169e3bc80710b4d189603885b10c920e9434681d111ee1774486887b0c0e026c46c862491ef013c46588830943128430348d980a2220a469c6e307461a22465c3050a511f7647b82f28ef31de43ee88d49047014424747dd80e2123c3e5c0510b691f261c8809b0c1a102c179846108920ccc41186108ef301cc46a82770c15128604d862480f3128403c474d89aa071a3a4c1e7026f04dc2444707839e14b234cc3470a7514b626084d50e910d760f381cd0a5901de22e842d0d4901c603883a50746241404d8271000a063c3d8817b04360d743ee88ed0e0e01dc3a687cb0c4e074434c86fd066614ec3bc808111a51d36038818f120a026c3d8835d11da1c1c0bd821b074a1d3439c47998bc61394333474d84e2074437286fd12160ccc29d808111b11ce61d2869a86bb001415b82a906ba01da038c0710c99139e28a821b06661d3420540718f3201c41c8838f039a235c46a84e70f46178427286650a5a07a439c81e305fa0404291869d0d36232c2164799920a01ce04d862880e30e84349864d120a073404d862900e6235c46a84e70f461784038869f09ca199429681e30e720bf41818799029a046425e84bf0d9a134c3d987c9038d1e661ce8391071e1a3c218842d08f21e62486c4e50cc11a6615c88a70d31240e24789029213242434a839b0d1924261ce83a10d112416482818f1212182c1d182770d260e34485c3d50d3d242620f809c920b2414305490791aa1932482c64d04ee2352481c14d09821324460c11711821eca480c1cd071e002446e48d589aa130441c47538dea135c0a48753038d0bbe0a688d484ef0c1427384fb05de09da021c091008523560f38134900302fc054470183e6051a37fc0a5013914a600084eb89d613f439c4275860a1bfc13a44e5871e126e0d187411122200439042738986135c3a441d38346223a038c5e1054e0b1c154833303a60e74038864d11aa1fbc1c7857d0e0209cc18184e509361ba4294869d0c1619940fd874091ab15f4142868a8e3b068c0bd4071812201c20e9c64d03a61a6a371c6490736192a294c005029614a438e80368203130c46a40e38dda0f4c37484d3107101ce10e83d50dc501c600280e300e601c4122810091ff07343df48fd83a20282071c0050552038c03848838002220c27e82f291f70d0c16c48f98e9e1eba464c305119101160488009000a0112066c33900b2224a022c045019a011a1bfc37f070e0b5213bc30504ed1c760c0808d00e5074e154833305e613cc25286e9000a074c38e48f781aa028a243c305090e214a3ccc4390565))) (q (q (ReplayFast.packedGroup 6 0x225e492813f004e044a23ec2e1107a04f40d8825b08f908ce11b82328ff706bc13482630ff5221e0e688da90371234178478d83a2225c3c4473b838a03a4050446f85e613cc27d86e9110d0c263d0846f0fd61e6a129c3090e761e32078c0f701e208ec40d413d8102239209dc13b027a094a3e0c3b10f8120661c9817d103205ea3b9c1e90ee51dd6142877502a10ff61fe83d0861b05f40bd82270442251217dc30d05120bea412c347104925160ce826a9273097449c47cd837a1f324a1c01b1283026c448447d88fa11fc0d488ab0c4b0074312435586aa08d407e493f87120c8c22282d8927b08bc126817a927708f41354239847213de114826a878b0f1427b493986f6043a29ac5350e45131e11b824d04d5094e12984c6926f1a641a3822d0a7124d63f9826b044e211a0ddc2e1037524b60858109109b020c0bf8807045d0c46188827e88cf04240594405851622ea1e4c4b908cd02d6010810901690a56010892c83f701c41cc403f83f60c4c01f414786f609740d3847e807f0eb4136880d088a00ac0a387c1001e00fc49a829507921014426842a926b0e04195840511c210aa0e1c8d11121057e0f481c282b7056c0af826a92670a2c00f804692630024044492f800e0e62496c1090e6a02d410580d088e7004c23946d5860a1b5248fc3a1123d24ae1ec8929866e122a151c3d9054522a618284f88def066c37b4715809e1c52202c405085908060c8820090ef079c29b429f80a60f5c14f47bd87ae1ada38ac1810db11bde36881328ab307343de41c98dee07222a0c21b10ed00d601a854089df13ec27780090ab11aa641e804a8c6b05140d78146837706ec04c4473873e1c52121c24308e518be0878111004202e2266c01b016512ae25586a90c5d12ae19c83370c6908061d1812a83fb07f410083af02850bb60fe81a704010256176809482ef063c0bb4165830e059409541ad876206b2119c207115106ae25586f2830b1ebc28d86f30146102c0d58233030a1334395492783f6009c0a244cb8296132c08c40d781ae0bca1fec2df07f90d361a6834b06b20a9a296c0850a5a0222492c023027d02560df80949247063c093492184a606cc13546d3850a1b4a1b4c36907152416103820d0821076611b81d891eb0de416c46818d021a62295c3ad0a550d5e1d083568f5b0eb43d6436585b60d94162436786ce1a62312c3af0c491fbe00e87ee84f30ec413c470b84de1c2a0d6c01d03590b0e13482c290e30e74438454f8036153a21bc39d086d23461d18904820f0eb408344998752126245ec3a9117922ee1d688ba910f1484443434185722342185c341068a0c2a1a0c30b068223d2448c26f001d1d06011800f072e08ae3a088910e42069c125822a914b100c1d088a491c70e8424b470188d6115a0d3c3af0046068c38081a68df3087437c43cf85160f3a18cc319073a238a175c39f05d5238e1d5827907360c661d58863117a0a2c0b18371079e0c8c18c47f98756058c471444f87561fe20d3c8910346069c3fd43f1832205f41f883ef056a113a06fc21d0676015406f44e784de1c5a012c02509cd21c62008870923f11ac1fa4043818e010a48ec1d10a3920460c8846b07dd0d5e2018356820b041405f80b68ff3068c390889102f608a40b087f88b4f07c43ca44eb860607a42d384ea8fdf20440ab8517030e246214dc305123a0a6c14e87ee923b1b5414c84f8923713ec1c641f988660f3a0d3c1f9034e051a48cc7f704d5245e200873e85d70eac1754437880210dc20746f983d61be2354c33b0d511a06340873c87db11ac1f6491587b218f2489c195044205f2168c2d10d3114de29b817c86af11ac1ab48e784ba11fa1abc41708220d5c4734911839e1474139852288df065c15c83f0882711bc20944b189620372457c46b115e2212483c46b082d1d361c684fb0a060ce402c89068d93123c3a640cb814a00b406080ca8d6f1adc1ec86c8921f013c2d0490d84e613f2483c2fd113e09fa482c005103f064440f490185960b3c47b838a80830eb4004809b008123de15a83410551229e0e888a691e718641ec861691cf0c9c17b4685892a130c342462183d618821b3c22d068e0d9c29c424184820762021c009000a010a3c8c1cd11221d040a481e30f7913761998790843f137410f488991120a541c082d68b9f173c04d85d491a7003438d48c187aa1af245cc18f025d02c6058814486c310541b0841088db1054208846d05ed20ae13588810f3b089c0bb41ad90221e740ab8517028a04b40d6825310da09aa3c0c1d110550bae3c08159025a0bac09544c790da1e2a09ac4c7026922be22b825108fd223e1b182c48f0f068c196413583ce1efc3c38134910707a412440418082223c44187d306f21e4a451c3d50c7918862fe81e70c411b6e0f386da86630f941de83308caf074432b4897899e124c28e40d5839a235446b84a901aa0bca441c7d30082020c447487f87220e3c189842c909b096c402454f83e2153a020c1fb062622ec0a28041016d1f260f3875e8f33063c29b87b08a671e842998744857b07443df42bb85760af2050c0c101411d8e1eb866a8e6f0d1c26d4711891e2402371c347055118960ce86248d0b05344604681906e0d1c45c467f80a217022cac0510b2918960d088e68c3f0e3c00484e68c3b) (ReplayFast.packedGroup 6 0xe7c050800903ce1904038864503d6194424c839b073a09e4065857080f302840f381e30d160e7403880790ff2197433388bd039e0bf448682f0814f060c36c4079814207ac0f381e30d160e6c03880791212029c33a4079814207ac0f381e3014a1a2c0388391071e002403c80a70cf619740ef8145085e18d41158529078206842ec804f085206e413585ad11562382053c1cf014a0e441c78009014e15cc2c087c1085e18d411581df078206842b48429037209ac47088ab01ca1c542b240a7839e0e741cf8009014e19a424c80cb83ba0be406540a784e613f40528391071e00243e0842f0c6a08ac0a483c1078605840d081190fd209f413584c1097e0bf4088848f09a60bd40e3833301b2086c0be8245048e03cc22e88e90c5901e60f180a50d160e740388391071e002433c857f0cce1a843e0842f0c6a08ac24c81df07820f0c1df81a10bc6033c21487e904d6201411f82c711560394226824700f2023c1be80a70a860f8c2a240a186361a2c1cd80710dfe02840f9832b062d07ce1ce80710cf222f40e6855905fa07140a484d103e60b9a195c071039e1da426784930dbe1bac20582fd0302118c45e841f0cf90286345831b0dfe0e6c195832f0ed2135426784a90926073c37580a1081606042318369883e160a197c39d0afe073439d432b839a1cec2bd4317862e19d2191c00901221364127808486371a2c1ce839f063615c432781d10e750c761c780090e990c6e1ce839f0c9e01c432283178a2222f2146c6e3068e08b420f845f10ca0a3215fc38f001209ec1c7800904fe14ec19082a685770cdc0ae42958a761d1c3ef8720852724f40be42558822105c1938796815f0954057428d8136173212ec44b09be11a2070c17f11562202020c04101c1095e195893e84a3026c14a4041814a188201fc041007d09061d58546847f0ddc23e42258746207a0d6c013035902d604d80b483f700340fd41c3904e070a109c2970f790596009816483fb0d6c47541d9875613b2083c01f020d06fe201846c837310b41b98428828706743e740c190b6050a054c01f0026224201cc0c10012127425680390eca02a20d8c3d5055e014c494418b836220ba0aec91b05e904ae0f3859a81c317ec0f485fc80cb073432b4033868614ea005c8a10016100c1d0846b081e084c0194049870a0e2415f404783720ffa019c23f031609ac114845902fe096c3c5400b88060e84235840f123e0fbc172839904de00cc070837b04ba002c22e849f071610e4398400b8066247c1cc826f01c209741bd83a108d60fbc0328403081e0b9413680490016003400388a1042608dc13583f9037a06fc12088e7008e108c40040e188d6100c22c870106b20dbc075834880cb00cc235840300ca11643ef870080cb00cc1cc800b074211ac1f78403081e2284109831d12721edc032822503661dfa032c0331272034c20183a108d6103c48f83ef05ca0e64136804904de101c223845d093e038415f805b00ca14fc1e4853c80cb00cc20183a108d6103c48f83ef05ca0e6424f837b071610e413683b88067100c1d0846b081e247c1f782e5073209b4024800b001a0e5c450821300ca00cc095845d08b20db412b889a825708dc12589210f9a07f2032c2e508d6100c05e806508b211e411940658426095c21183c502ba11fa024c32300921c04210829280930d641b440339142100c1d0846b081e084c48f83ef07320194024803280cb09b413782e508d6100c095806508b207641b582d483b3002c04580870362131a032c2e504de0d6415f800b001a0c741b68453010e0d2403280ee8257002c3808885063a08dc128808b010e06c4135404984da0c6c191831708421c02019c91f074211ac1f782e50806103c0198049086e10f439688ae8093247c1d0846b07de0b9402481bd07fd012620183a108d6103c48f83ef05ca0e6413682410016001c095804903b10906195828c8093011c0248095065e0aea0ecc399000e09bc48f83a108d60fbc1728403081e228410981d906b2090415f41d9874211ac201840f1142084c0ec888480670e641cb891f074211ac1f782e50806103c450821307f60e04019843108850fee1cc8007074211ac1f78403081e228410983c707f204ac1fd836d03b211621fdc701110a11ec41643b987720c14183867a8773183c181860487330e8420183b9073100ce1c080328773247c20183a108d6103c1f783b905ca0fea0aec3a108d6100c1c1815d06da1164119818b07de11e61fc83fa82bb084c1d083810e02221412b847904661e5c0ff83f902ba0f323aac36b067e0b2c1c545518eaa071a293c1cf0306149c37344b1867612c442f454b87461d143ff87a089b30064048852c832709940c9830c828700ac1d8814286c705f422d83630e11096623584d8822309643fe407f816e02e404d8110806b01fc1ba403388f2110c13483fe805f00bc01a854a805f00cc017855083b7076c09443c987920d52245c0530915228620183a1120d20063eb80b88e03100c380453591e21472222c8a1046503e605180f901e90c461d6831086f30de404188de820714d4399823b020502c601483b10162111209ec2e1027904ee0a2812d028604ec09541f3895a20020a0c3af02aa07cc0a0494580ae123a3c9c36f0f2501e6027808f00f21212472c2fd0179)) (q (ReplayFast.packedGroup 6 0x11ee21c866a88f319b41ea866e88df1b343e1439982320e62040c08100950c1e0bd817d049a0c1c49e446d80560ec4444880c88d3134c376446189021c1437484d3110d117e10e887288bb0f5c09a427d84fa1f4222dc0130449114e0d48350889b0f6432d444b87b217e20e7c1cf0a690d460c8817a84bb0d4412e425b809e096a1f8c39107e1095e1c08256888f0e84408444383de1fba115c0530455110613687ac800f001c40c4241873e090221ec3af124d10c608a843088730f64337439987520e6221bc4310c9910ce1eb869282bb0c0c0ae443188620334214862888630354341442f87ae161a095c1e9025510b60e684ca8853073420f81810db210a402987ab0b6910a608080d70d2510162d68599080a16e2211c3031236140a088c48f0221038645584f701c1108616b8606883b015c20bc04f0b5d103e3418409928a235216bc1cd0f91024e0088863117a24cc1b8809305ad101e02c80550b29096e0478285029e2154240406d868e1b8c34c806d019d035612d80d50dc61a641a3840700db08b439e841f010601b4079440782621b8c15b83470e6e08b439e854d088206a21fdc6e3104a01b420f425b819e035606a8628819f0d1c371822d0e7a107c067893704b6116a09bc1e9026d0fd6401826b11021f3a1f9c3ad0049035606a864c87cb0eb438543e387520092159c3e3054e14ec1a182b287c70b4c03c82b3119d0f3e3d188d487931ca42e440a7839a029a1e2c19b01110f0e26d82b90f361d143d0819708a20bba019c2cf00650f06247888281b3006c06c43bf80a616720f9c1f302a10ef60e783b9891e23721dbc02b07670734376848909a6130c46d439982c60f3a1c9c51f0a1507e60a481f886fb053c289437b917a0bf4246879e86ef22f417e879e86eb07343c442bb86060aea1b9c1e911fd0dbe0a5851286db02cc1ba80b8817f02fc05c436984da14aa1afc39f0e3107ee1d781fa8373052c0dc4355832214da1a7c3a50fa10ce6137871a86630f5c376432f85520b6c447432b8ea213e218ec2850b590c6e43380f6862f0a1427487c285df0fd417783f2860f099c0d442ef87361faa173c2dd0a0901e61668078857f00843a5428d86de237a141c1d103ce1cea140c015112109fe3b6876f054d09f601c800e84f70a9c3aa82a884f318042b6814f0c0d09ce1af82f684a70ad4158838a82a7054c0aa826a848f1cac25c8354848b06541f9423f8426230435b4185833e06943c581848457016402b858e810f0dc40434219860e206a0f9c6cf0ecd07be01c839300261ee20f5c2fd0e69077e01c87a88223130426488c281b3004444840d1849a24ea045c0210115033e12383eb1129028610880d080f30b4c1c54077852a1c84163821b04a501ce1c8838f03a20af445882f0807300e4345839f0c9a00e4050803901b101c6313809b0c1100e601c866500f21784038864d05de240c305805500e501c603880390cc901c603880a50ef2079c08a8079072218a410280cb057a0f5c485828d0d0501c606780710c1619dc03c85e100aa034c1d2811507660e441c780cb0f1a1a74189807703c607bc43f407783d61d7a01cc0770d2608140748111065a01e42f081df014a00e4388809d0a32015c02789130d3a1a0c2da862511ee0ae426d813d00e901de0ef87070c5207cc34183d700ed07ce03c8391051a242c03b41eb83a2073406541df822201e42f0860b013600fc31480550d3a1c4432680cb03a2147429085230952135c37981c70c3a16d203bc391071e1bb424484d3098620e40658077057900e60ef838f0012044413d827f05020bf4178838f001213d427984fd00721ba426b857d1072193406581570f1e1b7a0efc38f0012044413d827f057e0a0417e86830c16026c01f86290d3a140c27a874d076e0f5c0744185898e05f203bc1e303a2143c24486ed0ec20ccc26b851505fa071c2058409043611842258433083a01da08cc39b073a09e2065c7390c9901e603c84e50cc901e608880cb0232061403c83d701c906e625d834e80f3061406581190d1606e403c83d70912130c23787af0a360cdc3b0814b03020bf445e83690add01e6345839d0c56026c03c860c837304640c283d706390616065818503720bbc06741b98d160e6c313809b00f218220c2c1850d160e6c34941858196053408c833901d223e417940cb840a04641eb81850e92032c1c8838f05060e9424486ed09ae14540dc81df04320af40e8878d0ec2078c204860f05fa22b20efc09b0c5607443c6875b081218b40f1843310fd06e603886050136188a0c2c11907ae22fc08c418387ae0abc28341198222187c341411180e219da074c69b07421a4a072c6850911036603c80cf80e6182a065c68b073e01e4141409791da0e1c04b40a1839a1a2c03c80a1073a1a6c06582730a4613f445380cf030a03a441c40cb84e6148c27e839d073e077406780ca81af0f5c24440cf897e134c26084a901ae028a065c38f0012046c0c080cb0efa09f2065c39d05f20ef41f2840a81430e741cd839f00e20e4430286750cf2026c0e7862303ba0be4453867d04e613f429182f305e21024205833306720bf421984610ce2115c22e853b05520ddc10d85270dce16b426a84cf056612a437488fd023602fc0c0833080f31a2c1ce839f00f2193c0e880790d16) (ReplayFast.packedGroup 6 0x1ac154826b10ea0fac3ca89050d35019e0d1880702f605fc011818900ce08bc13087f50fee093c102816e80cf068c0bd817f01ce03b43f880670551021602c867e80ef0e5c24d406b83461d1c3f882e10375018e10b820d124900f6087874680371e1c00d8063007a1934042806b0d5a12ac31486af0df2184a035c06b00ee0cec22f84d509f6030c3d386ba80ef18dc48a81bc80d718f430c88c90d79006e031801b0f221932031c64d010a1934035806300ee068c0bd8181010e0f6407140878d761ddc30b40638e82068c0bf817b00c6201c0da82270302005c135879500fb078c375407780d61abc03e861900ee0a6c35e4085875e1e4203ec0e30cb501de30c8077034e1b2a035c08700d5006e0e981a300460e5c39088070e2e08bc130826304961fdc085801b02dd00f60d1802309ce05fc24d8807075608bc13082630fee093c01e406b8346008c251810906fe021417082d507020dac1b8807d01220942031c1a302f605fc031806b0fe203ac15441bd8c760aec31e41bb804602140dd80990ed624920b9c20f02e6138c0f081bd04b1039602980e4818300ac1d880c1037a0ba210ec08301e108661d6891681ef222c40e40c992260cb42508143034220f4480826b05120322014c029128101f603e80f684270b843ed41b58e42089c0d1817b04d206d41768924840b02443f840af906e02ba0fbc04f0921062e26d819705721e840c58074836f0aa429d82db10760b62043c1a3100e05ec39080870fea07c4117826b021206dc3f8408789360eac0d1880702f61c840d384e7010e249411781b504c2093c00d817283db0ccc38141d98ee20eac0ec41998e42068c11485a707e902be44c836280db01b400481a30e4205ec3ec8807010a0224114819905a61fec057889683bf00240d187210fb2021449880e7049e2132063c7db057d02d6063830f0169077612f82670352201a03dc04f00f5073e1b588ef0695071641f842a811f0fec067408789460b4c047403b859a1f6a00dc01b099a2184063803b010e0c52047c02102121e1439a407b811e01ec24241b9843a0cec06e415182a21d120d6c79b0f420ae40cb82ee82a31e6c15c87a109b6065c0fe82ee811b0b1c04683c4826b01e412982a6820f007c01583ad076502061ec858c803f020421881070d4a0f6414b801f03721602083c08103d20a5c00f843109260dbc2be408181021992072c32b0db9035e0298596810302041d480e50936035a072c08107520eda040c0810cc9030e02c848e81030a5c00f87870102030c06bc5e100560ec402b83bd0866124c452869a818700ac1d882970e9a0e34244862909f6251426185dd02a211b40c082fd083e1e7c2f34081852e007c2be407d84421e92022c02b0762118201fc683003f01f424f803f008a004c06b801f0102030a06bc2250425030e13680c300ae014c3a48134818709b438980c3075a09b400780d7066e13bc1c640c384da03943898225001e00e40618749035a1822072c71303b9035e3a48610808b01f424f803f01ca073c0228493083609c40f680d700a616c42dd8405117a0cdc0e681e705fa14bc17a40d781ae22f443182fd0626077a06bc69108420cdc24a4045803e09b43f0871f008a19242ff88bd03ce0bf436f88d30c9d011600f826d0e3e1f8408381f700ae035c45e828b05fa01142f388d70f3d035e30381cd03ce071426b80d70a661a220fbc26d0fc2108445e886305fa077e16382a305ae18420e7c07d0926127c072807d007e073c0f681df06e61a940d885b883db194c23e837b0c91077e0ef849100ae014c2d885bb0b6616e42c888bd066e244c0f4886905fa1f120efc1df00a616d20efc421117a218c17e82c70546077635282190c21073e24f80e500fa00fc13687e103be1bb426981cf0c920dd434741cf8dda1bec1d488bd05160ddc17e86a503da1842072c07d007e124c07288b50ca504d62c887230b3101f624f803f03ee01f400f826d086e004c39e827d044a003c0cd809b0186014c0e783d7002604d430541cf8db601c2061c5b308ba166203ec03f0862127c0e7801f04da00e438f80c307b60b0403e80c3003e09b401c871f0b4a1924157839d0c9e077417c81d10ac1073e00f826d007201f42188039003e09b438f8391071e169423e841f0e7a08b40c0819b0db617fc17d81cf0aa6192c3c6891307d21944434845911761f4c42e82e6839f0e441eb82af07ce13fc24541ad855e24aa074c88102fd020600f826d07261c7a01fc665007e07dc0d686290c9a02042148492814f22f43fc84250731020600f83b1076500fe040866509ca127c01c801f065a00fc1884081814e199404083d7040a0f5c34580e912221a72053c0390962073c00f826d014e01f432040a7803e09b438f85a900a6029a0e7c6690cc6214c1d1839b0c82073c33044b183de007c326838f076512b60e88534893f07dc31443118c4a1cbc46f83790621126610e84b081271d5c0e340818102024a0fbc0cd0d05076613581a103ed020645e828b10c602043fc4093917a0a2c43183190ff2058c0ec80ad01261aa224ac89f0fa5124e1ec869e841702d439a820b0fea07fa1dfc059077d02060b181d90e4a02021c9c0390fa107e60a786f483db122424a81ed09c207e41c9448d802a22e2226c44d0cb111f62d280530c8d)))) (q (q (ReplayFast.packedGroup 6 0x85409440fd8b9621bc2e340598d0603f402c8799031e152c00a869507ae046207ec0590a96074403e8112803f074400f40598d0601642db8053090a1b3424883d70d2a0e8c0c88143039604a40a488c4819b06440a181cb0252052437b817a80b301640e880530199016602c81d10322050c0be821b038e135426984fb0dda0a74179405983a2033402c80fd0b65033606684908287064441a86c8819b0f5c066411b808e0744376850f0ec20af437284a70a2a0c040f280a3081608d408d412383a200043af86c9112613f429181e505e2102c18084650237087c19e40cd819a02563af80010d92224c0f28523012a102a07ec8b503a20f5c2878331057a1b9419a84a70a2a0794051840b046a12dc07e4119822607043dd80ce82271bb426985d6821f091c05140738bba178c48e80730bc904361f2869c8217159c3e3856a820f1b443e140f58b7603d42d940f98b46167c07ac46307aa20241e9401f8d92086c0028481094a007c449404983c607ac304404787aa23c43c0400b880611ac0058049123e0fb40918509064e0bdc1c380468093012413940ef854e0ac4063406380c6161a076c9150c6d035e2da869f03621a4a02bc05701ad03a60e581251165039e485869281c32204135810b0115037e203822b0c6d03663f683ff0fc60e1c1218830814f2204053408b8116084c39340a7814e05ea067c7530911021e02a80870b21032620e85da806708b401940c3847203a2060c109004202ca058c18702ce076a056c18502f502ae0cd81f8814f05fc0c3822704d50256118825c811f0b0c006401b80360032044c3830589021e02885d2801b00343264043889617c2006c5e1081e010c0068271119a01b6034827680cb0b2414f4043881e0034021806500da1a4a032c08700c9015602a890e810f100c04781fb0d0101a602785b480cb019439b80ce80cb033c37182b70d320d1c455822d0a9a11dc29c404b895213ec3ee4043879e18a2006c64d009617b4006804b0085007e19980f8801b0034025801f0cfa233433a83d501c5007e025801f0b79012e2f0804b001a1a7c0328682809701a404380a7117a04640b187f905160c6405880ad0096216406c8094810f01a4006802b07621a7c2be832d1066066c09e82c700f616d404380f70c51021e196819d03420ec4015883303260c2c1358385050e095c0b0834107f901a60068087001a01b4034800d00da030402d83b1005620cc16782cb065a06740d0869f0d26032431480df0c160bec2a7838b04a609ac2388244810f0ec40158833058e0cb40cd857d00f601b4034c5b500d21a4a036c90b01c501a618483a102a101961ec810680c70f542c6404584761d62019c3470dc60d9407a400d8c9a01140068676803f013c13b400d801a00e442b801f0d061784006803910ae0cb40d0803308fe0024031809b00c9018e04e811306cd011632685e100c60114047802b00cb0ec423080550c5101162f08063039a00fc01583b1008a0ee4015826d00aa0cb40078629033a005c20f822d115601a40ec80ef051a03d2022c03f005609b40228055001e18a42368017083e08b417e818100d2046c07a84dd0981018e031808f0bb20f3c31140638bb2010e204867080371e1c03281a30086006c031817b03021c8410d81a70c9a21d435040658086006c03281a302f60604390821b00da018e043806280db195443a86aa80cb068c00d80430e7a0c0c0328089034619340bd81810e42086c227806300d902260cc809c80cb0c0c02180650035021e0d1849b072a1c841148807034e1394227846b010d01960d180770e2e1c8411483f5043601943ca81e3039101960d1806480db21d436181f30b11018e0d1872104520fd4031849b072a201c272844f08d624142088173124901963d080168087010c0d3869c8087019433b801b03461c84114821b0e7a201c011864d008618a4036815b027e078c370807d88661a0a036c44f0606068c0bd81810d1607cc2bc842300d710bc2c240438c9a006c390822903461cf4403844f00da0acc035832302b6010a035c303034605ec0c0868b03e615f2032c0650036068c39e87210452008c0bd880700ee1c5c298852d0fe2043404482d507120b741bf814709360e541a484570e12006c0d188070e4208a403b817b0e2e14c43f8806b0046056c02580ab027d01ae00d81a30e7a008c0bd88070a621c84114852d0346006c0bd84e5002e062407081f100c6249410781be80cb069c03286ad0046068c00d817b100e01dc38b853101120b1c0c087210452069c227864d0d8a1dd42c5815b00fa04fa032c0230346006c0bd880700ee1c5c2988089059a1fc40a3849b072a030c073806b06661c8410d80650df9039e01181a3003605ec40380770e2e14c404482cd0fe2051c39e8721045214b424d8395034e1394227806b067e114403c808701ce09ac0c4801681cf07c421f8925041e1042061c0230346006c0bd880700ee1c5c2988089059a0b1c3f8814709360e540f6806a810f008c0ad813f088a0952035c2a908ae1d0c447406790fa183200dc78700361934341849301c5006e00d864d0d3e19dc03381df034605ec0c0817f100e069c011806b045e1fdc0a486290d3a0c0c08b874f10d501ae0a1849b072a068c0bd818102fe086c40381a70072026c07380ed044e) (q (ReplayFast.packedGroup 6 0x2c0c8801f074a00a4019802510ee05ec0cd853703d21a3c2dc867b0b02183c023831704b60b1c07785e4804b007c000800b026200cc0c8817b02fa093410d83a511a2009418381a9035e06cc094877b03960ac437e83330a7623d40784037832205ec0be824d104e0e941d483e300b220cc18381dd0352208448083f9050e0f32010c3a5032200a40be82ab0f06008407582b10fb621e2019c19102fa05ec2238357036607542634025867210041d28191005205ec010819f11ee244c41581d50876105409482f7063e08241c081c480170004005801f0b6a00942018681007e1a72005c001006e19dc00084eb0d3a16d4000802500e2002c0db80870666123c38282910492129c25986fb0c1618a40f180dd05ea03ec0e082fd01b6041404f400b804a00041378841003e01c4019862900a20a44305868b001615f2023c62d09321a92012c02501ce04dc34e403f9106208c314402581ce16d42488051009e18a4000801f004a178201bc01f074a0862019c3a500650096200802502f605f40d2819f044209ac0ea843b0a12212c197402588020e940c68047014d00860bd8293033e012a005c021006d000634180250002002c00f83a900b600fa02cc3a503aa05ac094403f84da007c47188270a96124c1aa81e90d4a0cdc07285b88017007c1a7802500020ea400f83a504da125c06b400180b2152c000805300b2009400f8191088205f40bd821b03361bbc2e4400180b2152c01f8059004a007c1d28441044a002c00083c109fa20a4363403f80b2009401f801f032211040bd819b020e0f042c0405980b2009401f806100a615942d8805300be171c02983d706fa07a42dc406180c2009400f806706d20192033c48f0992009400f889d0ee60da434b4065891e0e341eb83c10d810186012803f00d6124202fc26d0a56007a01bc4850d9a00da012c02500b30d3c00f4025804a0164353405b874a10041d3892f04490166012801f074a16b402980cd0b5a014c44e8674809709940b881d68067004c01940258d06012c2da801f074a0092025c07d0b6a1a4c029800109e2060c0d882af0c521a7c03282a1045a178419982910e66182a023c1d508760d8201bc485093a0a140a786d30f86023401b403382ca00cc0238049831a030a023c0ad025d00ce0b4841880530594009817b02fa205c263812e804b014c066401f8d36007c02c818f02f6066c3d8821b02a2005402d82f9004a07440e380cf0d921bf42a884d5089212a4025810e804b1ec410d818f02f6074403386e500f215442ad83dd109e157200fc059026200cc00f83a3032205ec0be805d033e009415583e303fa1f9a00fc69b0066011c0b68059073e04c41f1805d030216d402481d111b2177c2bd8627009e0a0c00f80290c1101260338060808f00cc02c80490d260744023806700be01e403080a900721a2c34f878d021901e60e8818102fa086c37283e10aa101862f080610af9017e15583330356143c07382d10c510126019805900be02a401c804900ce16ca02fc5c700b200cc0e8805f05f204c4033804900f205ec0be821b049a1b942a881a907ba0f840d9855c80f3061c08f812504fe158c2b085550e1a170c1da855e8093016401981d100be04c402e81810091019e15682a90666143c1ef848280bf0aac1f983330b7214942d8405d82f605f412681a9035e076a024c0fd07ca170c3c685c880670164137813100660e7c058804903222344413817b02fa11cc12681a900ba017c2df88770c2a0d540f181e90d6221041af86b307e212641fb863300f2031a02fc19102fa086c0bd88d103a21bf42d6833311b214ec154821d0c45017602c8049032200cc1cf805d09d60d5406681e30b6e0144033805e80f31cd423388f7064a01e2033c26f0e52107c31f405f80b214040c8817b02620e7c058817d049a06a40458191104e23441cf8913014e05ac094821108ce183202ec059009206440bd803302620e7c058817d049a06a410d82f900ce074406681c70dfa135419984a90a76028c41e805d00be1522033c19102fa086c41388d104de074443d84eb06aa071c37e859903c616e426a83331082231c29d892d11c9012633b805904de00cc1cf804909d6019c39486a080cf01242db808b0066012402c85b7073e02c413f80d30a0213ac30686a100ce039c04a81f70bc5012602c826f00660e7c05f81d109d6236402480ab052e039c08d8626809302fc02c807100910256137835f074e0e7c36b80210212109c39787d7014e05ac1e54049852e074446c887b01ce025415e87610236012205fc05904de00cc1cf84eb017e0f240e880f9114e16ea05fc05903a201c407a40ab8e5218ea019c0330d35022e35184990c5500ce02c8033032208940bd817d0026066c10d808b03a2071c339857708de1342045c19102fa086c0bd819b044a004c41388d10262074443b86f1038e078c26884d50d9a12a4463813311fa0bf405f8278806700cc33b4071845a1a641a3873d065e06dc0d28538806707442da805911b218a407986bf10f6074446c807100660a5c137809501ce182408486d7011602ac2bd40f383a2236443d8297008e046c091804f01ce00cc371841f045a1a641a3873d0b9e219404180f2812b074446c8119012a177a08cc1d111b2011c091804f0bcd025602780948227) (ReplayFast.packedGroup 6 0x9601080110016009402980470c05009600885aa8043008401280110cbd009601080250032006c0c8871d07461f4406f841f082e010a016c7f302f2202c42240258032006c0c883a30fe605ec0be81a10436210c036823d02a604a40e586c88043002c00c8017005a006c01483c300ce0e8c0c8815502fa1c74094821b0396021c36440178cca0046000864d06ba182c005c0170d06124c02d80110cca00641d18191104e234400587f302f605f40d1806503e200c41b640118096005c00086590022052c0058637090e00642628481026622dc042401f8fa2006a00bc019002e070c00f800b005a19943148019005a008432687cb0049005e00c801f005a008400b402d803201d400d4017802200b401d8016804b0444008401f80b2006400f802f03220092017c049003205ec0be824d043600fc1d1803300ba0fd4018802f03ea082410380bb008100c61088112805f05ec00c8049001605f401f83a3104e00cc02e819f05f2234400880b90166020c01a82a70a760c8422a8451005e1cfc036870f077600c2024c00b0032006c013806711a206440f8884902f6068c1b6402580360164321400b804a002c0248181009e014408b4025809e00440a5800b804a002a028c4bd0d9a04cc0cd8070809f00943264049804a05ec0cd864d002210b400f40258032009401d8191061900ee0008664804b00640128209042a00ec0aa826904c2114a01dc09b018100c60188556804b00641d1809b104e064420f812903aa081c1088467003206441d1807500b9006603e80e70032006c0338155004a00a439e822d068e1a64371843d015d009601d80190036039c03e806702aa0984008802d009e012401381f1087a1f040a2813f036e0e3c1a1833f0f2601441c482c50049014618a80bd00fe0014050812c809f00ec00c801b01ce019c13287f3002200b4026c015031e1ec43ac809700dd012603e80190036012416d83330712039c033804f054e09ec163804d00c2066c0a0863b0e0618c2026c04900fa013c15382df0032006c16e824101ce0e2413d804c809f01f400c801b00920b6c15282e305ca0904314804d809a19dc028807d1196182a026c0110b7a170c18e807d05b60ccc027404981ce01f402482a70a760cfc162404980fa006407382c700760044024832d03360184026807b0bc1013601d859700320cb40cd804d0c150186008806100f61682030c03b0ba9012647d81b68077006400d80e700fa019c0aa8261002200b427281a300461f4439e892503e20a5401d852c8033006433240378272049a00cc00100fa035407340118032004401b40198022006c00c81910746145c0304019809208fc008c0490022006400d80750fa207bc03140198092006423c80210023004403c80190ae90046040806b0021020603c8019009211e203cc049003601d4031801382ae07bc2218013025a023c10381a3124901d63f98191074605ec0be884300da03440aa812903aa0362036c3a303221f94418406b8026070a031c04900c5006600080118032178400880f700f1004600d86650c9a00441ae860a802301e41ea80750036012403680210b0e01ac008894280db0064326806d0bc101e6024869e80eb006c01bc04908f6012c34140198036012401b847b089a01d400c804900961a1a00cc04b0d6a2354024801906ba23ca00cc04900c2012c00c823f00f205f40bd8537033e06940f181e90d760204489809b10560314233408181da08bc4538237047a21c435c4079830206540cb85c1091e014431b854110d101d600d8037009211ec226814d00ea066c28687b280eb012401b844d02f60604038c54102fd01ae4518638806f193400d857d006e09bc024835d0202235427e806b00e218a4073860b11ee040c199834505ea04d417e80b5041501c625a80490d3e06e42da406b809200840734061809202042c2404980d6006c035806702aa012410080130af90126024806b00ce204c0f7857c809301ac024801d0af90126035804900ce0554130806109ca0d4c0d18071027e07c410382950a5a205401d406180c201aa033c7f300cd01ae024866500b3000406a404980b6012402c406780ca211a024c05b00920186030857c80cb088c27b406183de110c3e8808e8093016c03087f309ca068c390817b03220124035879504662052030c05b00b3000402c845b0ae9016e02d864c80bf190c02dc431003d01663b1866c809f09d4305404b8926000421b40478daa0a6445440418002199c3348661086a0744049403f81aa00de00f864280531b8c1a38699045a1cf420f837905fd00961548851054d00863d081ad0572136c3cd835b00ea062c048813c803f0454005c01b0cc9000600f834f0002002c0c8817d0436007c1d2817b004a04c41268033006e00840d481af0252072c137852b038e134436684d5033600a40af81430266042c0a7803e804b000400f800b004a0ce41d2819102f605f402c8131049a07fc014882711a221dc02081dd035214dc41083f903d204a43bd83ef03960ac4206814307a20a3c3ea85d1009e04aa020c0010262007c0058033004a0ce40c883a502f605f402c8877049a07fc01488d1033e22040c280d103ae088441883ef078e0ad420982f7063e0ca41c0862f016e14dc0f480410256126430d403f8b8a013c2f940258002))) (q (q (ReplayFast.packedGroup 5 0x540c780e9006d002e00d800900320e8c01684fb09ca12bc0db40098002006400d87f3003e004c0058075001a0024025803b0e82005e011871d023a063448c400d8036002c03a8019002e003400f8155004e068c014c721124a086c0f18032802f00340d385e0801b007c03480108017006c00f801904de019c42b802b0936002c014800d002e009a015c01b00ce055400c826f10ae007c00987f3072a1a040068017004e098401181a300562492013c1b70bca0ccc02085d880170994013800a805707c414a852d059a026200cc01b06a60064069800d0bc1006600d802b006a0062015c353001a174a00cc00100560a0419684a1076200241328019005e0de40ba831a806b00040158891022a04843e081e3007e032a00cc3b100560994005c1f108e90016423801a800300140008664800b006400d800b014a0ec404e800502aa002200cc67700160c1400c4009926a088442340018016079c00080350c99001601c8009000a04ea005c00b00430004010864c80171994023860b0036026c027800d00160d4c2f0400b8072007c00d809b001a0124002822500120bac2ec804b03a61d74005404f8c1600e400d87d10136013a023c60b0036026c01c8271008e1f44027c011077e021431b40478036012400282250012026c01c801f009605540f88047034604fa025c01b0fe6019c01d81a3100e0382024c0390092004a01ac1cd006901260ab87b4808f021c008401783221c7400b400d801a1f4402a8010807706dc0e782a7069a0d640444037806e05ea006c3a3022a003434980cb0c52080c34f400d807600b4012806702aa139400684d7091e015407480151245002e33c8673001619ea021c129039600c601881c68017002c25640418016057201fc00b057900d600587be8067002c3704031801611a2012c00b0911006601282f0801b002c00683a5073e1bb437d851500e5005e01880190bea229400b4019803209c400b803180ea003200cc03100560ec400683a30fe606440be817b003201b401780d08063002c0188491075e00341d1854b0b26014c2f4870b00e900c600683a3003217bc00586ed0a2a24742f5402f82aa21b409440178bb2005c2fb800b06061d8200bc00b001a0e8c1d7870b0be2005c248402d80160e32012c00b1235008600580e2803305643f98191101d005e3e8805680231244005c0190016004400b801b0fe60e8c0c8802d02aa05f409482330f8219da008c4930041002e01280110042002c00c801b0322107c38e83510336182c314868d0bc100b63f98065005900960108297001623cc14d802080230084008843900220064012854b00bd) (ReplayFast.packedGroup 3 0x2406f8077002e0002009c00f00061994004826104ca204c117872101bd003e00186650012019c1308155001a1ed400980df00461c740d1892503e214b4446838305c200f2006c66504ca000c3f9800909ca07bc02680de800719943f9800f0e3a0064001801d001a1d6407f801f02a6049c0e5817d004b086c018401f83421e72006c665001e1c7400640198cca003c00c838f061a05f40aa821b00850066332800f003e099423a81e3003205f200fc665061a003e332800f034601dc000811d0051006610d8032801f063c006c00900ae0322000c0010e2d002e000800e80130004332801b0012009426b800b0502)) (q (ReplayFast.packedGroup 1 0x243f98003001e000427281ef001a001406f818f002a011414940018cca00040c780150f6a123400381cb001604e401281768003199400980030fe6) (ReplayFast.packedGroup 0 0x420044332801b0cca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14917 : (runProg 6 (evenMask 217) (s14917,get4 s14917 0) p14917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h34 h41 h42 h50 h51 h55 h57 h69 h74 h85 h89 h98 h105 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6553 u34 34) u55 55) u98 98) u119 119)
  have u80 := (R (R (R (R Z6554 u34 34) u55 55) u98 98) u119 119)
  have u64 := (R (R (R (R Z6555 u34 34) u55 55) u98 98) u119 119)
  have u128 := (R (R (R (R Z6556 u34 34) u55 55) u98 98) u119 119)
  have u25 := (R (R (R (R (R Z7693 u34 34) u55 55) u89 89) u98 98) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s14917 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R Z1409 u89 89),(R u113 Z2921 113),(R (R Z7322 u34 34) u98 98)⟩,⟨Z336,Z1818,Z3317,(R (R Z7743 u34 34) u98 98)⟩,⟨(R (R Z720 u74 74) u80 80),(R u41 Z2200 41),Z3741,(R (R Z720 u74 74) u80 80)⟩,⟨Z1095,(R u112 Z2473 112),(R (R Z6846 u34 34) u98 98),Z1095⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1500 85),Z3031,Z7421⟩,⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R Z1896 u33 33),Z3384,(R (R Z7766 u34 34) u98 98)⟩,⟨Z925,(R u112 Z2273 112),Z3848,Z925⟩,⟨(R u85 Z1185 85),(R u113 Z2553 113),(R (R Z6942 u55 55) u119 119),(R u85 Z1185 85)⟩⟩,⟨⟨Z187,(R u96 Z1557 96),(R Z3101 u128 128),(R (R Z7491 u34 34) u98 98)⟩,⟨(R u10 Z567 10),(R Z1973 u98 98),Z3495,Z7835⟩,⟨(R Z984 u81 81),Z2330,(R Z4744 u42 42),(R Z984 u81 81)⟩,⟨(R u25 Z1255 25),Z2669,(R (R Z7012 u55 55) u119 119),(R u25 Z1255 25)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1644 96),Z3158,(R (R Z7591 u34 34) u98 98)⟩,⟨Z648,(R u112 Z2065 112),Z3613,Z648⟩,⟨Z1024,(R u112 Z2386 112),(R Z5618 u42 42),Z1024⟩,⟨(R Z1359 u74 74),Z2743,(R (R (R (R Z7133 u34 34) u55 55) u98 98) u119 119),(R Z1359 u74 74)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1444 96),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R Z7357 u34 34) u98 98)⟩,⟨(R Z349 u69 69),Z1853,Z3321,(R (R Z7754 u34 34) u98 98)⟩,⟨Z761,Z2209,Z3765,Z761⟩,⟨(R u85 Z1124 85),(R u112 Z2481 112),(R (R Z6878 u55 55) u119 119),(R u85 Z1124 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1507 85),Z3047,(R (R (R (R Z7449 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R (R Z536 u3 3) u9 9),(R (R Z1922 u69 69) u117 117),Z3418,Z7775⟩,⟨(R Z931 u81 81),(R u112 Z2281 112),Z3856,(R Z931 u81 81)⟩,⟨(R Z1199 u119 119),(R u113 Z2604 113),(R (R Z6961 u34 34) u98 98),(R Z1199 u119 119)⟩⟩,⟨⟨Z191,(R u32 Z1573 32),Z3113,(R (R Z7525 u34 34) u98 98)⟩,⟨Z611,Z1990,Z3505,(R (R Z7845 u55 55) u119 119)⟩,⟨Z989,(R Z2343 u105 105),(R Z4806 u42 42),Z989⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z2674,(R (R Z7032 u55 55) u119 119),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z290,(R u96 Z1652 96),(R Z3182 u64 64),(R (R Z7595 u34 34) u98 98)⟩,⟨Z657,(R u112 Z2073 112),Z3649,Z657⟩,⟨Z1029,(R u112 Z2428 112),(R (R Z6738 u34 34) u98 98),Z1029⟩,⟨(R u25 Z1375 25),Z2778,Z7137,(R u25 Z1375 25)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1451 96),Z2994,(R (R Z7361 u34 34) u98 98)⟩,⟨Z380,(R Z1867 u98 98),Z3326,(R (R Z7758 u34 34) u98 98)⟩,⟨(R Z774 u80 80),Z2232,Z3773,(R Z774 u80 80)⟩,⟨(R u85 Z1128 85),(R u113 Z2508 113),(R (R Z6891 u34 34) u98 98),(R u85 Z1128 85)⟩⟩,⟨⟨Z159,(R u32 Z1523 32),Z3051,(R (R Z7457 u55 55) u119 119)⟩,⟨Z554,Z1953,Z3445,Z7794⟩,⟨Z936,Z2292,Z3869,Z936⟩,⟨(R u96 Z1235 96),(R u113 Z2617 113),(R (R Z6995 u34 34) u98 98),(R u96 Z1235 96)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1602 96),Z3141,(R (R Z7529 u34 34) u98 98)⟩,⟨(R (R Z617 u74 74) u80 80),Z2016,Z3555,(R (R Z617 u74 74) u80 80)⟩,⟨Z1005,(R u48 Z2351 48),(R Z5014 u42 42),Z1005⟩,⟨(R u25 (R u10 Z1317 10) 25),Z2679,Z7066,(R u25 (R u10 Z1317 10) 25)⟩⟩,⟨⟨(R Z295 u69 69),Z1765,Z3204,(R (R Z7733 u34 34) u98 98)⟩,⟨(R Z666 u69 69),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),Z3670,(R Z666 u69 69)⟩,⟨Z1040,(R u112 Z2432 112),(R (R Z6796 u34 34) u98 98),Z1040⟩,⟨Z1394,(R Z2783 u117 117),(R (R Z7148 u55 55) u119 119),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1458 96),Z2998,(R (R Z7394 u55 55) u119 119)⟩,⟨(R Z405 u80 80),Z1885,Z3339,(R (R Z7762 u34 34) u98 98)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2238 u105 105),Z3823,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1147,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6922 u34 34) u98 98),Z1147⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1547 96),Z3081,(R (R Z7479 u55 55) u119 119)⟩,⟨Z562,Z1960,Z3456,(R (R Z7812 u55 55) u119 119)⟩,⟨Z968,(R u41 Z2313 41),Z3879,Z968⟩,⟨(R u96 Z1242 96),Z2659,(R (R Z6999 u34 34) u98 98),(R u96 Z1242 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1606 96),(R Z3153 u117 117),(R (R Z7542 u55 55) u119 119)⟩,⟨Z638,(R Z2028 u119 119),Z3579,Z638⟩,⟨Z1019,(R u112 Z2376 112),(R Z5436 u42 42),Z1019⟩,⟨(R (R Z1354 u74 74) u89 89),(R u49 Z2698 49),(R (R Z7128 u34 34) u98 98),(R (R Z1354 u74 74) u89 89)⟩⟩,⟨⟨(R Z322 u3 3),Z1796,Z3249,(R (R Z7738 u34 34) u98 98)⟩,⟨Z671,(R (R (R Z2186 u74 74) u98 98) u105 105),Z3703,Z671⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u112 Z2436 112),(R (R Z6840 u34 34) u98 98),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1404,Z2879,(R (R Z7169 u55 55) u119 119),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1420 32),(R u113 Z2924 113),(R (R Z7328 u55 55) u119 119)⟩,⟨Z346,Z1824,Z3318,(R (R (R (R Z7744 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R (R Z723 u74 74) u80 80),(R u41 Z2203 41),Z3756,(R (R Z723 u74 74) u80 80)⟩,⟨Z1114,(R u112 Z2474 112),(R (R Z6847 u34 34) u98 98),Z1114⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1501 85),Z3032,(R (R Z7444 u34 34) u98 98)⟩,⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R Z1897 u33 33),Z3385,(R (R Z7767 u34 34) u98 98)⟩,⟨Z926,(R u112 Z2274 112),Z3849,Z926⟩,⟨(R u85 Z1186 85),(R u113 Z2555 113),Z6945,(R u85 Z1186 85)⟩⟩,⟨⟨Z188,(R u96 Z1558 96),(R Z3103 u128 128),(R (R Z7497 u55 55) u119 119)⟩,⟨(R Z590 u16 16),(R Z1975 u98 98),Z3496,(R (R Z7837 u55 55) u119 119)⟩,⟨(R Z985 u81 81),Z2335,Z4747,(R Z985 u81 81)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z2670,(R (R Z7023 u55 55) u119 119),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩⟩,⟨⟨Z285,(R u96 Z1645 96),Z3163,(R (R Z7592 u34 34) u98 98)⟩,⟨Z651,(R u112 Z2067 112),Z3620,Z651⟩,⟨Z1025,(R u112 Z2388 112),(R Z5634 u42 42),Z1025⟩,⟨Z1360,Z2748,(R (R Z7134 u34 34) u98 98),Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1445 96),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R (R Z7358 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R Z352 u69 69),Z1854,Z3322,(R (R (R (R Z7755 u34 34) u55 55) u98 98) u119 119)⟩,⟨Z767,Z2223,Z3767,Z767⟩,⟨(R u85 Z1125 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6879 u55 55) u119 119),(R u85 Z1125 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1508,Z3048,(R (R Z7450 u34 34) u98 98)⟩,⟨Z544,(R (R Z1923 u69 69) u117 117),Z3420,(R (R Z7791 u55 55) u119 119)⟩,⟨(R Z932 u81 81),(R u112 Z2285 112),Z3861,(R Z932 u81 81)⟩,⟨(R u32 Z1212 32),(R u113 Z2605 113),(R (R Z6967 u55 55) u119 119),(R u32 Z1212 32)⟩⟩,⟨⟨Z192,(R u96 Z1599 96),Z3115,(R (R Z7526 u34 34) u98 98)⟩,⟨(R (R Z613 u74 74) u80 80),Z2004,Z3506,(R (R Z7851 u55 55) u119 119)⟩,⟨Z992,(R Z2344 u105 105),(R Z4861 u42 42),Z992⟩,⟨Z1307,Z2676,(R (R Z7033 u55 55) u119 119),Z1307⟩⟩,⟨⟨Z292,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3189,(R (R Z7608 u55 55) u119 119)⟩,⟨Z660,(R u112 Z2074 112),Z3651,Z660⟩,⟨Z1030,(R u112 Z2429 112),Z6746,Z1030⟩,⟨(R u25 Z1376 25),Z2780,Z7139,(R u25 Z1376 25)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1452 96),Z2995,(R (R Z7366 u55 55) u119 119)⟩,⟨Z392,(R Z1868 u98 98),Z3327,(R (R (R (R Z7759 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R Z775 u80 80),Z2235,Z3774,(R Z775 u80 80)⟩,⟨(R u85 Z1129 85),(R u113 Z2509 113),Z6892,(R u85 Z1129 85)⟩⟩,⟨⟨Z160,(R u32 Z1534 32),Z3052,Z7458⟩,⟨Z559,Z1954,Z3446,Z7795⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2295,Z3876,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1236 96),Z2628,(R (R Z6996 u34 34) u98 98),(R u96 Z1236 96)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1603 96),Z3147,(R (R Z7530 u34 34) u98 98)⟩,⟨Z618,Z2018,Z3559,Z618⟩,⟨Z1016,(R u48 Z2352 48),(R Z5240 u42 42),Z1016⟩,⟨(R u10 Z1327 10),Z2680,(R (R Z7072 u34 34) u98 98),(R u10 Z1327 10)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3207 u128 128),(R (R Z7735 u34 34) u98 98)⟩,⟨(R Z668 u69 69),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),Z3697,(R Z668 u69 69)⟩,⟨Z1041,(R u112 Z2433 112),(R (R Z6808 u34 34) u98 98),Z1041⟩,⟨Z1395,(R Z2784 u117 117),Z7161,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1466,Z2999,Z7397⟩,⟨(R u65 Z443 65),Z1887,Z3351,(R (R (R (R Z7763 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z2239 u105 105),Z3830,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1148,(R u113 Z2549 113),Z6930,Z1148⟩⟩,⟨⟨Z178,(R u96 Z1548 96),Z3082,(R (R Z7484 u55 55) u119 119)⟩,⟨Z563,Z1966,Z3488,(R (R Z7813 u55 55) u119 119)⟩,⟨Z979,(R u41 Z2314 41),Z3881,Z979⟩,⟨(R u96 Z1244 96),Z2661,(R (R Z7000 u34 34) u98 98),(R u96 Z1244 96)⟩⟩,⟨⟨Z247,(R u96 Z1607 96),(R Z3155 u117 117),(R (R Z7563 u55 55) u119 119)⟩,⟨(R Z640 u9 9),(R u112 Z2058 112),Z3589,(R Z640 u9 9)⟩,⟨Z1021,(R u112 Z2377 112),(R Z5474 u42 42),Z1021⟩,⟨(R (R Z1356 u74 74) u89 89),Z2734,(R (R Z7129 u34 34) u98 98),(R (R Z1356 u74 74) u89 89)⟩⟩,⟨⟨(R Z323 u3 3),Z1814,Z3253,(R (R Z7739 u34 34) u98 98)⟩,⟨(R u10 Z676 10),(R (R (R Z2187 u74 74) u98 98) u105 105),Z3704,(R u10 Z676 10)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2437 112),(R (R Z6843 u34 34) u98 98),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1406,(R (R Z2887 u119 119) u128 128),Z7294,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1432 32),(R u113 Z2930 113),(R (R Z7353 u34 34) u98 98)⟩,⟨(R Z347 u69 69),Z1828,Z3319,(R (R Z7745 u34 34) u98 98)⟩,⟨Z724,(R u41 Z2204 41),Z3762,Z724⟩,⟨(R Z1119 u21 21),(R u112 Z2477 112),(R (R Z6859 u55 55) u119 119),(R Z1119 u21 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1502,Z3035,(R (R Z7447 u34 34) u98 98)⟩,⟨Z512,Z1899,Z3412,(R (R Z7768 u34 34) u98 98)⟩,⟨Z927,(R u112 Z2275 112),Z3852,Z927⟩,⟨(R u85 Z1188 85),(R u113 Z2557 113),(R (R Z6949 u34 34) u98 98),(R u85 Z1188 85)⟩⟩,⟨⟨Z189,(R u96 Z1559 96),(R Z3104 u128 128),(R (R Z7522 u34 34) u98 98)⟩,⟨Z599,(R Z1976 u98 98),Z3498,(R (R Z7838 u55 55) u119 119)⟩,⟨(R Z986 u81 81),Z2336,Z4749,(R Z986 u81 81)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2671,Z7025,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z288,(R u96 Z1648 96),Z3176,(R (R (R (R Z7593 u34 34) u55 55) u98 98) u119 119)⟩,⟨Z654,(R u112 Z2070 112),Z3642,Z654⟩,⟨Z1027,(R u112 Z2389 112),(R (R Z6721 u34 34) u98 98),Z1027⟩,⟨(R u25 Z1371 25),Z2749,(R (R Z7135 u34 34) u98 98),(R u25 Z1371 25)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1446 96),Z2985,(R (R Z7359 u34 34) u98 98)⟩,⟨Z353,(R Z1865 u98 98),Z3323,(R (R Z7756 u34 34) u98 98)⟩,⟨Z768,Z2224,Z3769,Z768⟩,⟨(R u85 Z1126 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6880 u55 55) u119 119),(R u85 Z1126 85)⟩⟩,⟨⟨Z141,(R u85 Z1512 85),Z3049,(R (R Z7451 u34 34) u98 98)⟩,⟨Z548,Z1924,Z3424,(R (R Z7792 u55 55) u119 119)⟩,⟨(R Z933 u81 81),(R u112 Z2286 112),Z3866,(R Z933 u81 81)⟩,⟨(R u96 Z1229 96),(R u113 Z2615 113),(R (R Z6992 u34 34) u98 98),(R u96 Z1229 96)⟩⟩,⟨⟨Z193,(R u96 Z1600 96),(R Z3130 u57 57),(R (R (R (R Z7527 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R (R Z614 u74 74) u80 80),Z2007,Z3531,(R (R Z614 u74 74) u80 80)⟩,⟨Z993,(R Z2346 u105 105),(R Z4945 u42 42),Z993⟩,⟨(R u25 (R u10 Z1315 10) 25),Z2677,(R (R Z7058 u34 34) u98 98),(R u25 (R u10 Z1315 10) 25)⟩⟩,⟨⟨Z293,(R u113 (R u65 Z1701 65) 113),Z3190,(R (R Z7623 u55 55) u119 119)⟩,⟨Z663,(R u112 Z2076 112),Z3665,Z663⟩,⟨Z1031,(R u112 Z2430 112),(R (R Z6769 u34 34) u98 98),Z1031⟩,⟨Z1380,(R Z2781 u117 117),(R (R Z7141 u55 55) u119 119),Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1456 96),Z2996,Z7367⟩,⟨(R Z403 u80 80),(R Z1870 u98 98),Z3328,(R (R Z7760 u34 34) u98 98)⟩,⟨Z883,(R Z2236 u105 105),Z3794,Z883⟩,⟨(R u85 Z1130 85),(R u113 Z2512 113),Z6893,(R u85 Z1130 85)⟩⟩,⟨⟨Z161,(R u32 Z1535 32),Z3054,Z7460⟩,⟨Z560,Z1958,Z3447,(R (R Z7804 u55 55) u119 119)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u41 Z2300 41),Z3877,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1238 96),Z2647,(R (R (R (R Z6997 u34 34) u55 55) u98 98) u119 119),(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1604 96),Z3150,(R (R Z7535 u55 55) u119 119)⟩,⟨Z627,(R Z2024 u119 119),Z3560,Z627⟩,⟨Z1017,(R u48 Z2364 48),(R Z5345 u42 42),Z1017⟩,⟨Z1348,(R u49 Z2686 49),(R (R Z7078 u55 55) u119 119),Z1348⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3208 u128 128),(R (R Z7736 u34 34) u98 98)⟩,⟨(R Z669 u69 69),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3699,(R Z669 u69 69)⟩,⟨(R u85 Z1070 85),(R u112 Z2434 112),(R (R Z6814 u55 55) u119 119),(R u85 Z1070 85)⟩,⟨Z1396,(R Z2785 u117 117),(R (R Z7167 u55 55) u119 119),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u25 Z1485 25),Z3009,(R (R Z7401 u34 34) u98 98)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1891,Z3352,(R (R (R (R Z7764 u34 34) u55 55) u98 98) u119 119)⟩,⟨Z921,(R Z2241 u105 105),Z3842,Z921⟩,⟨(R u85 Z1175 85),(R u113 Z2550 113),(R (R Z6936 u34 34) u98 98),(R u85 Z1175 85)⟩⟩,⟨⟨Z179,(R u96 Z1549 96),Z3092,(R (R Z7485 u55 55) u119 119)⟩,⟨Z564,Z1970,Z3489,(R (R Z7814 u55 55) u119 119)⟩,⟨Z980,Z2319,Z4168,Z980⟩,⟨(R u96 Z1245 96),Z2666,(R (R Z7005 u55 55) u119 119),(R u96 Z1245 96)⟩⟩,⟨⟨Z249,(R u96 Z1608 96),(R Z3156 u117 117),(R (R Z7588 u34 34) u98 98)⟩,⟨(R Z643 u9 9),(R u112 Z2061 112),Z3595,(R Z643 u9 9)⟩,⟨Z1022,(R u112 Z2378 112),(R Z5490 u42 42),Z1022⟩,⟨(R (R Z1357 u74 74) u89 89),Z2736,(R (R Z7131 u34 34) u98 98),(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨(R Z326 u3 3),Z1815,(R (R Z3261 u119 119) u128 128),(R (R Z7740 u34 34) u98 98)⟩,⟨(R Z695 u16 16),Z2189,Z3706,(R Z695 u16 16)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R (R (R Z6844 u34 34) u55 55) u98 98) u119 119),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1407 u89 89),(R (R Z2890 u119 119) u128 128),Z7305,(R Z1407 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1440 96),Z2946,(R (R Z7356 u34 34) u98 98)⟩,⟨(R Z348 u69 69),Z1852,Z3320,(R (R Z7747 u34 34) u98 98)⟩,⟨Z735,(R u41 Z2205 41),Z3763,Z735⟩,⟨(R u85 Z1122 85),(R u112 Z2478 112),(R (R Z6874 u55 55) u119 119),(R u85 Z1122 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1506 85),Z3041,(R (R Z7448 u34 34) u98 98)⟩,⟨Z518,(R (R Z1920 u69 69) u117 117),Z3417,(R (R Z7772 u55 55) u119 119)⟩,⟨(R Z930 u81 81),(R u112 Z2280 112),Z3854,(R Z930 u81 81)⟩,⟨Z1191,(R u113 Z2603 113),(R (R Z6955 u55 55) u119 119),Z1191⟩⟩,⟨⟨Z190,(R u96 Z1560 96),Z3105,(R (R Z7523 u34 34) u98 98)⟩,⟨Z600,Z1977,Z3500,Z7842⟩,⟨(R Z988 u81 81),Z2341,(R Z4792 u42 42),(R Z988 u81 81)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z2672,(R (R Z7027 u55 55) u119 119),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z289,(R u96 Z1649 96),(R Z3181 u64 64),(R (R Z7594 u34 34) u98 98)⟩,⟨Z656,(R u112 Z2071 112),Z3644,Z656⟩,⟨Z1028,(R u112 Z2390 112),Z6729,Z1028⟩,⟨(R u25 Z1374 25),(R Z2759 u50 50),(R (R Z7136 u34 34) u98 98),(R u25 Z1374 25)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1450 96),Z2993,(R (R Z7360 u34 34) u98 98)⟩,⟨Z354,(R Z1866 u98 98),Z3325,(R (R Z7757 u34 34) u98 98)⟩,⟨(R Z773 u80 80),Z2225,Z3771,(R Z773 u80 80)⟩,⟨(R u85 Z1127 85),(R u113 Z2506 113),Z6886,(R u85 Z1127 85)⟩⟩,⟨⟨Z158,(R Z1515 u89 89),Z3050,Z7453⟩,⟨Z550,Z1934,Z3434,(R (R Z7793 u55 55) u119 119)⟩,⟨(R Z934 u81 81),(R u112 Z2287 112),Z3868,(R Z934 u81 81)⟩,⟨(R u96 Z1232 96),(R u113 Z2616 113),(R (R Z6993 u34 34) u98 98),(R u96 Z1232 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1601 96),Z3138,(R (R Z7528 u34 34) u98 98)⟩,⟨(R Z616 u80 80),Z2014,Z3553,(R Z616 u80 80)⟩,⟨Z999,(R Z2347 u105 105),(R Z4984 u42 42),Z999⟩,⟨(R u25 Z1316 25),Z2678,(R (R Z7064 u55 55) u119 119),(R u25 Z1316 25)⟩⟩,⟨⟨(R Z294 u69 69),(R u113 (R u65 Z1704 65) 113),Z3202,(R (R Z7629 u55 55) u119 119)⟩,⟨(R Z665 u69 69),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),Z3668,(R Z665 u69 69)⟩,⟨Z1036,(R u112 Z2431 112),(R (R Z6783 u34 34) u98 98),Z1036⟩,⟨Z1385,(R Z2782 u117 117),Z7143,Z1385⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R u96 Z1457 96),Z2997,(R (R Z7373 u55 55) u119 119)⟩,⟨(R Z404 u80 80),Z1871,Z3337,(R (R Z7761 u34 34) u98 98)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z2237 u105 105),Z3810,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1131 85),(R u113 Z2513 113),(R (R Z6897 u55 55) u119 119),(R u85 Z1131 85)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1546 96),Z3080,(R (R Z7464 u55 55) u119 119)⟩,⟨Z561,Z1959,Z3451,(R (R Z7808 u55 55) u119 119)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u41 Z2312 41),Z3878,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1241 96),(R (R Z2652 u50 50) u51 51),(R (R Z6998 u34 34) u98 98),(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1605 96),(R Z3152 u117 117),Z7536⟩,⟨Z628,(R Z2027 u119 119),Z3561,Z628⟩,⟨Z1018,(R u112 Z2375 112),(R Z5375 u42 42),Z1018⟩,⟨Z1351,(R u49 Z2687 49),(R (R Z7085 u34 34) u98 98),Z1351⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3210 u128 128),(R (R (R (R Z7737 u34 34) u55 55) u98 98) u119 119)⟩,⟨(R Z670 u69 69),(R (R (R Z2184 u74 74) u98 98) u105 105),Z3701,(R Z670 u69 69)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2435 112),(R (R Z6839 u34 34) u98 98),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1403,Z2878,(R (R Z7168 u55 55) u119 119),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1490 u21 21),(R (R Z3023 u51 51) u57 57),(R (R Z7413 u34 34) u98 98)⟩,⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z1894 u33 33),Z3375,(R (R (R (R Z7765 u34 34) u55 55) u98 98) u119 119)⟩,⟨Z922,(R u112 Z2269 112),Z3847,Z922⟩,⟨(R u85 Z1177 85),(R u113 Z2552 113),Z6941,(R u85 Z1177 85)⟩⟩,⟨⟨Z183,(R u96 Z1556 96),Z3094,Z7486⟩,⟨Z565,(R Z1972 u98 98),Z3493,(R (R Z7833 u55 55) u119 119)⟩,⟨(R Z983 u81 81),Z2329,Z4688,(R Z983 u81 81)⟩,⟨(R u96 Z1247 96),Z2667,Z7006,(R u96 Z1247 96)⟩⟩,⟨⟨Z255,(R u96 Z1643 96),(R Z3157 u117 117),(R (R Z7589 u34 34) u98 98)⟩,⟨(R Z644 u9 9),(R u112 Z2064 112),Z3596,(R Z644 u9 9)⟩,⟨Z1023,(R u112 Z2385 112),(R Z5610 u42 42),Z1023⟩,⟨(R (R Z1358 u74 74) u89 89),Z2742,(R (R Z7132 u34 34) u98 98),(R (R Z1358 u74 74) u89 89)⟩⟩,⟨⟨Z334,Z1817,(R (R Z3262 u119 119) u128 128),(R (R Z7742 u34 34) u98 98)⟩,⟨Z705,(R u41 Z2191 41),Z3739,Z705⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2472 112),(R (R Z6845 u34 34) u98 98),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1408 u89 89),(R (R Z2891 u119 119) u128 128),(R (R Z7310 u34 34) u98 98),(R Z1408 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14917 ok14917)
