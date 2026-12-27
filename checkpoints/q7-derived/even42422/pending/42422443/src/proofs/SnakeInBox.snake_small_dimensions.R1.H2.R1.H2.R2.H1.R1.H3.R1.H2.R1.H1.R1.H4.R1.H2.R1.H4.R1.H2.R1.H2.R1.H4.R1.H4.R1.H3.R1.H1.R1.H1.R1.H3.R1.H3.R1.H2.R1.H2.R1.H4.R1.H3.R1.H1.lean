import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s20698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084252369413516525592) (lf 57349) (lf 57349)) (node (lf 102266259734690) (lf 140751448047696) (lf 102266259734690) (lf 102266259734690)) (lf 132506252353737) (lf 8658067549)) (node (node (lf 114908697059469) (lf 8264916051025648255006) (lf 114908697059469) (lf 114908697059469)) (lf 1482931) (lf 16846119067) (lf 3178765)) (node (node (lf 4093878299) (lf 9298276037806919712880) (lf 4093878299) (lf 4093878299)) (lf 35738221977629) (lf 141302345490593) (lf 3162443)) (node (node (lf 53330676293663) (lf 936847140595564592) (lf 53330676293663) (lf 53330676293663)) (lf 680003) (lf 8657969233) (lf 131951059927107))) (node (node (node (lf 1335443) (lf 9297933715856727310360) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 8117414146134136815628) (lf 11879686309) (lf 11879686309)) (lf 981902380739747986) (lf 2089087)) (node (node (lf 679955) (lf 9371810775139363586092) (lf 679955) (lf 679955)) (lf 1564857) (lf 9298167940976811344028) (lf 3326229)) (node (node (lf 88521223397517) (lf 12013830180) (lf 88521223397517) (lf 88521223397517)) (lf 103915996946589) (lf 1603345245797105700) (lf 3195229)) (node (node (lf 123708011454609) (lf 96766553096206) (lf 123708011454609) (lf 123708011454609)) (lf 1035941177416278150) (lf 2023651) (lf 783709907710230552))) (node (node (node (lf 11208351879) (lf 1008916277895102488) (lf 11208351879) (lf 11208351879)) (node (lf 12819243183) (lf 8117414147233648443406) (lf 12819243183) (lf 12819243183)) (lf 1108007568553853078) (lf 70927023808577)) (node (node (lf 14429659287) (lf 7822284277342989189172) (lf 14429659287) (lf 14429659287)) (lf 8120705081) (lf 9371954918371161194702) (lf 3424553)) (node (node (lf 34636831121435) (lf 13959618640) (lf 34636831121435) (lf 34636831121435)) (lf 12953575583) (lf 16712081637) (lf 3178861)) (node (node (lf 55528088969221) (lf 90170691190816) (lf 55528088969221) (lf 55528088969221)) (lf 128657491869900) (lf 16443547861) (lf 864783497096069160))) (node (node (node (lf 918828892453707908) (lf 6641539521041959993372) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524493969) (lf 7674638258362913259556) (lf 97318524493969) (lf 97318524493969)) (lf 1794139) (lf 141304224751809)) (node (node (lf 50031738740763) (lf 9372062987713613070400) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 70925010329633) (lf 3391803)) (node (node (lf 105014032031887) (lf 806234502782550030) (lf 105014032031887) (lf 105014032031887)) (lf 106115691323553) (lf 200118633267244) (lf 3375481)) (node (node (lf 31339370061861) (lf 108863462883376) (lf 31339370061861) (lf 31339370061861)) (lf 647183) (lf 8523849851) (lf 1135012668878323776)))) (node (node (node (node (lf 90119) (lf 9297861658262689251352) (lf 90119) (lf 90119)) (node (lf 128655344124066) (lf 5903651734897633214476) (lf 128655344124066) (lf 128655344124066)) (lf 8855446076609906966728) (lf 8389369917)) (node (node (lf 97317584773261) (lf 8855446048566051340318) (lf 97317584773261) (lf 97317584773261)) (lf 1482805) (lf 12839366271999406669852) (lf 3293453)) (node (node (lf 51131384569883) (lf 12013633548) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311901) (lf 141302345375905) (lf 3342667)) (node (node (lf 10625756950164884652056) (lf 87970325725196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 116561924391044) (lf 17248952529) (lf 109962706051116))) (node (node (node (lf 2483134469) (lf 7822230218754297856024) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 6051225688587089690638) (lf 11611185293) (lf 11611185293)) (lf 14832804051) (lf 141304358756543)) (node (node (lf 3557007385) (lf 9150539918246993887276) (lf 3557007385) (lf 3557007385)) (lf 1564851) (lf 1826911) (lf 3277083)) (node (node (lf 121506572230797) (lf 12013928496) (lf 121506572230797) (lf 121506572230797)) (lf 7084401006900703232156) (lf 1876133) (lf 3342685)) (node (node (lf 8265006124671624741008) (lf 120955809267726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1646791) (lf 1859763) (lf 109961364504600))) (node (node (node (lf 122891) (lf 8412679151501408124952) (lf 122891) (lf 122891)) (node (lf 11745419407) (lf 8117288053041151606810) (lf 11745419407) (lf 11745419407)) (lf 5839167513) (lf 70926889590897)) (node (node (lf 14429642887) (lf 8855401024664405458996) (lf 14429642887) (lf 14429642887)) (lf 12416622745) (lf 9371954918370892693662) (lf 3244337)) (node (node (lf 52229017165839) (lf 14764925020) (lf 52229017165839) (lf 52229017165839)) (lf 17114325179) (lf 15369576617) (lf 3309933)) (node (node (lf 99517413531813) (lf 114359947362336) (lf 99517413531813) (lf 99517413531813)) (lf 1810637) (lf 1040503) (lf 109962706681900))) (node (node (node (lf 9961593105864873598986) (lf 6862963500321660567580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030849681) (lf 8117459201921619902512) (lf 132503030849681) (lf 132503030849681)) (lf 6376087579) (lf 141303956250817)) (node (node (lf 87421711769747) (lf 1080987069293920352) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 70925010313297) (lf 3277117)) (node (node (lf 7010483411371519295630) (lf 806234503587856410) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557105825) (lf 7584145455) (lf 3473785)) (node (node (lf 11342766245) (lf 140749300564016) (lf 11342766245) (lf 11342766245)) (lf 14966972615) (lf 17114833147) (lf 139651399680126)))) (node (node (node (node (lf 286739) (lf 8264898033328603856920) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 8117288045344570212364) (lf 3288703013) (lf 3288703013)) (lf 8855446076609906933904) (lf 141304224719069)) (node (node (lf 792721505079378060) (lf 7084333445201925619756) (lf 792721505079378060) (lf 792721505079378060)) (lf 103916265447589) (lf 121510733455517) (lf 3244303)) (node (node (lf 33537319477261) (lf 16577052686) (lf 33537319477261) (lf 33537319477261)) (lf 68723570745373) (lf 1153045214430625952) (lf 3260753)) (node (node (lf 88521357631633) (lf 108861046964236) (lf 88521357631633) (lf 88521357631633)) (lf 1630279) (lf 140753663295664) (lf 1080987063388209163))) (node (node (node (lf 1351813) (lf 8264979098121896673304) (lf 1351813) (lf 1351813)) (node (lf 103915728511117) (lf 7674566188674247294990) (lf 103915728511117) (lf 103915728511117)) (lf 5839151175) (lf 1153061708849987774)) (node (node (lf 10182836931263069306884) (lf 9150593961442522431532) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1564823) (lf 69825364451359) (lf 3440927)) (node (node (lf 121508719763613) (lf 12617932860) (lf 121508719763613) (lf 121508719763613)) (lf 9298023808193998979228) (lf 6912794663) (lf 3318163)) (node (node (lf 1368227) (lf 90170288537626) (lf 1368227) (lf 1368227)) (lf 745539) (lf 8121131109) (lf 1026904287588679704))) (node (node (node (lf 1206988890263601156) (lf 8412724187497681911832) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 7674638252865355120666) (lf 35737416622121) (lf 35737416622121)) (lf 8120967253) (lf 70926621089857)) (node (node (lf 270361) (lf 9298023806540972556346) (lf 270361) (lf 270361)) (lf 16711688377) (lf 53332690051153) (lf 3391797)) (node (node (lf 88521357615255) (lf 16577708126) (lf 88521357615255) (lf 88521357615255)) (lf 1581121) (lf 1117019166727536808) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 96768029491236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6376005711) (lf 2089207) (lf 837765197866680366))) (node (node (node (lf 96217938911367) (lf 7084360458003596869660) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 14967087323) (lf 9482770506746634698944)) (node (node (lf 981886983818403986) (lf 1144046260170244208) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 6510223393) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 936847139521822752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 141300197695649) (lf 1648379043114500142) (lf 3416479)) (node (node (lf 12416524453) (lf 122058407919676) (lf 12416524453) (lf 12416524453)) (lf 1712209) (lf 17114816731) (lf 1135039057157390448)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 8191093036038052151308) (lf 33538124849165) (lf 33538124849165)) (lf 6107586579) (lf 1153060609606975676)) (node (node (lf 936845490254913678) (lf 9297969755648862617644) (lf 936845490254913678) (lf 936845490254913678)) (lf 1098979476296319140) (lf 139103322218653) (lf 3178773)) (node (node (lf 6241361933) (lf 12013797408) (lf 6241361933) (lf 6241361933)) (lf 103916399599773) (lf 1053968771944571042) (lf 3227993)) (node (node (lf 123705863954577) (lf 140746884644876) (lf 123705863954577) (lf 123705863954577)) (lf 98531217821735768159698950) (lf 2056437) (lf 1144046255204073539))) (node (node (node (lf 4764852231) (lf 8265006119719660945432) (lf 4764852231) (lf 4764852231)) (node (lf 3288719375) (lf 8191093037137563779086) (lf 3288719375) (lf 3288719375)) (lf 122609976533143) (lf 70927023841393)) (node (node (lf 10182981059645553180676) (lf 9298023799943902789678) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 9076653869361316282518) (lf 105785658228184424395685918) (lf 3326241)) (node (node (lf 990895282651873420) (lf 13288529990) (lf 990895282651873420) (lf 990895282651873420)) (lf 4228341791) (lf 1108012517094375590) (lf 3391845)) (node (node (lf 29140078338083) (lf 114359544709146) (lf 29140078338083) (lf 29140078338083)) (lf 1925325) (lf 16980582645) (lf 810733704497758236))) (node (node (node (lf 95118293049477) (lf 9371954879332323426328) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678124) (lf 7674638256163890004000) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1549291054145634328) (lf 141304359002353)) (node (node (lf 12349284502) (lf 9150666030031676768320) (lf 12349284502) (lf 12349284502)) (lf 11585104751533025091634) (lf 8657838175) (lf 3424567)) (node (node (lf 105014166282383) (lf 806241099718197260) (lf 105014166282383) (lf 105014166282383)) (lf 70922862567457) (lf 8389533797) (lf 3391859)) (node (node (lf 11745419427) (lf 120957285662756) (lf 11745419427) (lf 11745419427)) (lf 647239) (lf 17249018101) (lf 864793392700719162))) (node (node (node (lf 927837191354318991) (lf 8265006121918684200988) (lf 927837191354318991) (lf 927837191354318991)) (lf 8855301943827363070096) (lf 14967070931) (lf 3195139)) (node (node (lf 18143888236557) (lf 9372026971011221946454) (lf 18143888236557) (lf 18143888236557)) (lf 33539064438813) (lf 141302345490653) (lf 3211591)) (node (node (lf 35736342749213) (lf 846775147242684452) (lf 35736342749213) (lf 35736342749213)) (lf 9445602264933595480224) (lf 925777) (lf 3441023)) (node (node (lf 12550791341) (lf 122059079008326) (lf 12550791341) (lf 12550791341)) (lf 1513271053890756686) (lf 2072701) (lf 1144052853481914492))))) (node (node (node (node (node (lf 90117) (lf 7895909108658213191704) (lf 90117) (lf 90117)) (node (lf 128654538801314) (lf 122060555403356) (lf 128654538801314) (lf 128654538801314)) (lf 123709085524113) (lf 8658067517)) (node (node (lf 97317584773263) (lf 8855211861385427648542) (lf 97317584773263) (lf 97317584773263)) (lf 1532083) (lf 9224371956933029675162) (lf 3195149)) (node (node (lf 6241361947) (lf 9372063014101892137072) (lf 6241361947) (lf 6241361947)) (lf 68723839311925) (lf 141302345474257) (lf 3195211)) (node (node (lf 35736342732825) (lf 999920069864292403) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 8657969201) (lf 1008889885857349643))) (node (node (node (lf 89070240841860) (lf 9371720692151699734552) (lf 89070240841860) (lf 89070240841860)) (node (lf 12685025453) (lf 8191246158425383026700) (lf 12685025453) (lf 12685025453)) (lf 1744981) (lf 8658083935)) (node (node (lf 10403111059) (lf 1008916279237279788) (lf 10403111059) (lf 10403111059)) (lf 1515687) (lf 9298167940976811278492) (lf 3162395)) (node (node (lf 103914654638235) (lf 11006828580) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971885) (lf 1876195) (lf 3244381)) (node (node (lf 8264866511433774596240) (lf 103363622961166) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1035945575462789254) (lf 2056419) (lf 810731505474502680))) (node (node (node (lf 13355835527) (lf 1080973871933161496) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 8117459183229922230286) (lf 11879702671) (lf 11879702671)) (lf 9076798001593970114710) (lf 70927023743073)) (node (node (lf 10671546515) (lf 7896071253637961613364) (lf 10671546515) (lf 10671546515)) (lf 8120639529) (lf 8265145767599913156766) (lf 3457321)) (node (node (lf 52229017165851) (lf 16577593424) (lf 52229017165851) (lf 52229017165851)) (lf 17114341567) (lf 16175112393) (lf 3195245)) (node (node (lf 55528894341157) (lf 96767761055776) (lf 55528894341157) (lf 55528894341157)) (lf 1712333) (lf 16443547829) (lf 810742500590780460))) (node (node (node (lf 1171471) (lf 7084261378811794538524) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 8117360116132747804708) (lf 132503030849705) (lf 132503030849705)) (lf 6376104027) (lf 141304224686305)) (node (node (lf 85231410240267290920763402) (lf 1080980472224153684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685107355) (lf 6510321745) (lf 3506491)) (node (node (lf 122606218076303) (lf 990890333842407438) (lf 122606218076303) (lf 122606218076303)) (lf 141300197744801) (lf 200119438671916) (lf 3408249)) (node (node (lf 10920724719606218145828) (lf 114361021104176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14027448519) (lf 8389615707) (lf 1144019868133081152)))) (node (node (node (node (lf 155655) (lf 9371648634557661675544) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 8117261023746805940236) (lf 1417261) (lf 1417261)) (lf 8265082710607389065360) (lf 114852675792889672658288700)) (node (node (lf 114909770817677) (lf 6862999535715749363752) (lf 114909770817677) (lf 114909770817677)) (lf 3825639461) (lf 12839492374438441861148) (lf 3326221)) (node (node (lf 2214830093) (lf 9396215820) (lf 2214830093) (lf 2214830093)) (lf 33538661785629) (lf 1013431976714698912) (lf 3178833)) (node (node (lf 87046201075363972919820312) (lf 90169349013516) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 125358017413252) (lf 17248952497) (lf 1080958476085461003))) (node (node (node (lf 303109) (lf 8264952076524132401176) (lf 303109) (lf 303109)) (node (lf 12684992653) (lf 6493947546356924235790) (lf 12684992653) (lf 12684992653)) (lf 16443482325) (lf 1153061709118619870)) (node (node (lf 5704491033) (lf 8265105209906579554348) (lf 5704491033) (lf 5704491033)) (lf 1466535) (lf 53332690034719) (lf 3293467)) (node (node (lf 121508719730843) (lf 11812134960) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808194401697964) (lf 16443547813) (lf 3162463)) (node (node (lf 8265006124671490523280) (lf 122055320911886) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14027399367) (lf 1728691) (lf 954846693550620696))) (node (node (node (lf 221195) (lf 8855401009271242670104) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 7305649328194964455450) (lf 12819226767) (lf 12819226767)) (lf 8120967255) (lf 70926889590849)) (node (node (lf 1253401) (lf 9298122882434240004148) (lf 1253401) (lf 1253401)) (lf 16711622837) (lf 9371950412022486253726) (lf 3309873)) (node (node (lf 52231030448159) (lf 14898937907) (lf 52231030448159) (lf 52231030448159)) (lf 12819226783) (lf 16712081609) (lf 3342701)) (node (node (lf 125906229502117) (lf 120957017227296) (lf 125906229502117) (lf 125906229502117)) (lf 1679501) (lf 974951) (lf 963864887921655852))) (node (node (node (lf 81605370723245044522893318) (lf 7084324429206577840156) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751766673) (lf 8117504237917893689392) (lf 106114751766673) (lf 106114751766673)) (lf 6107586587) (lf 141303419248833)) (node (node (lf 837756402579759250) (lf 1117015866312949856) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 53332555735073) (lf 3309885)) (node (node (lf 8191075032088930599054) (lf 1112479278249050138) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 141300197728417) (lf 8523669551) (lf 3187075)) (node (node (lf 11879653543) (lf 108864268189756) (lf 11879653543) (lf 11879653543)) (lf 13893165199) (lf 16980599019) (lf 1080987065535823968)))) (node (node (node (node (lf 548883) (lf 6641602569237720039448) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 6493992581253686394892) (lf 33538393350157) (lf 33538393350157)) (lf 8855446076609772716176) (lf 141304224522429)) (node (node (lf 936836693155233932) (lf 6862999537914772619308) (lf 936836693155233932) (lf 936836693155233932)) (lf 846777897163571364) (lf 139103053766813) (lf 3260687)) (node (node (lf 51129505521677) (lf 10335182874) (lf 51129505521677) (lf 51129505521677)) (lf 95507501207548606221221916) (lf 6913040483) (lf 3293521)) (node (node (lf 106113677910173) (lf 114358605185036) (lf 106113677910173) (lf 106113677910173)) (lf 12027736550504854511682) (lf 811091) (lf 1080987063388209219))) (node (node (node (lf 1105927) (lf 8855274908481676066840) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 6493992582353198022670) (lf 103915460010125) (lf 103915460010125)) (lf 6376054855) (lf 1148555360443547838)) (node (node (lf 10182981046451145162756) (lf 9372026947921477763116) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1368215) (lf 105785658228184424664186958) (lf 3178785)) (node (node (lf 121508719730829) (lf 16577429564) (lf 121508719730829) (lf 121508719730829)) (lf 4362592315) (lf 13208400238163494748198) (lf 3342687)) (node (node (lf 1859747) (lf 96767358402586) (lf 1859747) (lf 1859747)) (lf 1486237360290545674) (lf 8121131061) (lf 1080947483117223960))) (node (node (node (lf 1206988891270258698) (lf 8855446045267516456984) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62125695688745) (lf 9445732849527552720922) (lf 62125695688745) (lf 62125695688745)) (lf 6510256153) (lf 70926620958785)) (node (node (lf 3825475609) (lf 8855446067257749012544) (lf 3825475609) (lf 3825475609)) (lf 12416524441) (lf 70925010329693) (lf 3424565)) (node (node (lf 88521357615247) (lf 17181335680) (lf 88521357615247) (lf 88521357615247)) (lf 70922862583841) (lf 1117024664285675688) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 103365099356196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 663631) (lf 2023655) (lf 864786795630952494))) (node (node (node (lf 783713206245908614) (lf 8855247889082935050268) (lf 783713206245908614) (lf 783713206245908614)) (lf 7084346957107568115856) (lf 14832853203) (lf 9482770504547611443392)) (node (node (lf 981886983952621714) (lf 9371909876321398472788) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504365) (lf 8657838113) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 936836691409895456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197630113) (lf 1648386740366983214) (lf 3359103)) (node (node (lf 12416589993) (lf 140750105870396) (lf 12416589993) (lf 12416589993)) (lf 1513271053890756686) (lf 17114816699) (lf 1144046256412147824)))) (node (node (node (node (lf 1335429) (lf 8412490000317058220056) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 7305703363693911605260) (lf 4094009381) (lf 4094009381)) (lf 14430150867) (lf 1153060609606779068)) (node (node (lf 936845490254913676) (lf 7084387488397454164012) (lf 936845490254913676) (lf 936845490254913676)) (lf 1098981675319574692) (lf 139103053717661) (lf 3195157)) (node (node (lf 6241624093) (lf 10738393120) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 1876069) (lf 3359067)) (node (node (lf 88521223381137) (lf 84671925010446) (lf 88521223381137) (lf 88521223381137)) (lf 127008023044231) (lf 2007251) (lf 702645114417414168))) (node (node (node (lf 4764917767) (lf 8855301930079440338968) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 7305703364793423233038) (lf 3154436111) (lf 3154436111)) (lf 1108007568553951430) (lf 70927023841345)) (node (node (lf 10268893331) (lf 1080973873409556526) (lf 10268893331) (lf 10268893331)) (lf 4362543157) (lf 123710025162911) (lf 3195173)) (node (node (lf 990895282853224588) (lf 16577511494) (lf 990895282853224588) (lf 990895282853224588)) (lf 4228243487) (lf 16175128805) (lf 3408231)) (node (node (lf 55528894275619) (lf 120956614574106) (lf 55528894275619) (lf 55528894275619)) (lf 1794255) (lf 16712114357) (lf 954848892573876252))) (node (node (node (lf 918820095555379332) (lf 8855464059666025971736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11216124835161333661736) (lf 8117414157129253093408) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 12691900407449786155032) (lf 141304359002305)) (node (node (lf 12349341849) (lf 9298239982621621616704) (lf 12349341849) (lf 12349341849)) (lf 94905178124558541550665754) (lf 6510338081) (lf 3473719)) (node (node (lf 122606352326799) (lf 846775145632071692) (lf 122606352326799) (lf 122606352326799)) (lf 70922862469153) (lf 8389533741) (lf 3506547)) (node (node (lf 11745419399) (lf 122056797306916) (lf 11745419399) (lf 11745419399)) (lf 5302181903) (lf 17249018041) (lf 1035933477075992640))) (node (node (node (lf 927837191354310790) (lf 9298023790048298139676) (lf 927837191354310790) (lf 927837191354310790)) (lf 434227) (lf 16846151899) (lf 3227907)) (node (node (lf 33537319477275) (lf 9150666047623862812768) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860077) (lf 123710025212065) (lf 3227975)) (node (node (lf 53328528793629) (lf 891811143516471332) (lf 53328528793629) (lf 53328528793629)) (lf 9445602264933327044768) (lf 925745) (lf 83572547936280)) (node (node (lf 15772016813) (lf 140750776959046) (lf 15772016813) (lf 15772016813)) (lf 1513271053890756686) (lf 8389615709) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 155653) (lf 8264843990133075312664) (lf 155653) (lf 155653)) (node (lf 128655344124076) (lf 140752253354076) (lf 128655344124076) (lf 128655344124076)) (lf 132505178546321) (lf 8389566557)) (node (node (lf 114909770817679) (lf 8265006123018195828766) (lf 114909770817679) (lf 114909770817679)) (lf 1466531) (lf 1810525) (lf 3244301)) (node (node (lf 33537051025421) (lf 9372081028500401651824) (lf 33537051025421) (lf 33537051025421)) (lf 35738221912093) (lf 123709890896033) (lf 3260747)) (node (node (lf 53330676293657) (lf 78074720927756) (lf 53330676293657) (lf 53330676293657)) (lf 15369674953) (lf 7583965233) (lf 1008889885857701912))) (node (node (node (lf 1089541) (lf 8264925054926368129048) (lf 1089541) (lf 1089541)) (node (lf 11879686285) (lf 9445624755439914237964) (lf 11879686285) (lf 11879686285)) (lf 696403) (lf 115457138711704186634616894)) (node (node (lf 14161240211) (lf 1080973873275338796) (lf 14161240211) (lf 14161240211)) (lf 1515671) (lf 9298154428528259072156) (lf 3195163)) (node (node (lf 121506840682651) (lf 16577232932) (lf 121506840682651) (lf 121506840682651)) (lf 139100905971869) (lf 15369789605) (lf 3277149)) (node (node (lf 8265006124671624773784) (lf 108861181181966) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1035945575865442438) (lf 2056403) (lf 837753103238774808))) (node (node (node (lf 891803995751956615) (lf 1117002668952191000) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 97318524477583) (lf 8191345238716696985614) (lf 97318524477583) (lf 97318524477583)) (lf 6510272597) (lf 70927023743041)) (node (node (lf 14429642899) (lf 9298023803242437673012) (lf 14429642899) (lf 14429642899)) (lf 12953526453) (lf 9371954918371161194654) (lf 3178801)) (node (node (lf 18144022421519) (lf 14764703795) (lf 18144022421519) (lf 18144022421519)) (lf 12819325103) (lf 16175112361) (lf 3244397)) (node (node (lf 88255274414894044026257412) (lf 103364830920736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14832771277) (lf 16443416757) (lf 837764098355052588))) (node (node (node (lf 9961593097067773902854) (lf 8264852999531353325596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783057) (lf 8117414159328276348964) (lf 106114751783057) (lf 106114751783057)) (lf 6241869907) (lf 141304224555201)) (node (node (lf 85232590831888008332066826) (lf 1008923977697722454) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16845856923) (lf 8657838173) (lf 3522875)) (node (node (lf 122606218043535) (lf 1153019920428040206) (lf 122606218043535) (lf 122606218043535)) (lf 106115557171377) (lf 200119438573612) (lf 3424633)) (node (node (lf 1333096279248805926) (lf 120958090969136) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 14966989007) (lf 8389615675) (lf 123158725263456)))) (node (node (node (node (lf 548871) (lf 8264852997332330070040) (lf 548871) (lf 548871)) (node (lf 33538393350181) (lf 6936696424625011425292) (lf 33538393350181) (lf 33538393350181)) (lf 8855378520966094717072) (lf 141304224768221)) (node (node (lf 114910844559501) (lf 9297969753449839362088) (lf 114910844559501) (lf 114910844559501)) (lf 4094074917) (lf 12839492372788973043740) (lf 3162383)) (node (node (lf 4093911069) (lf 16577036300) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 1153045214564941984) (lf 3211601)) (node (node (lf 10625756967207516225564) (lf 96766418878476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 125358554284164) (lf 16174948529) (lf 1080958476085649452))) (node (node (node (lf 11074117765) (lf 8855247886883911794712) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 7674539167076483022862) (lf 103915728511141) (lf 103915728511141)) (lf 134155184283858) (lf 1153061709118619838)) (node (node (lf 5704687641) (lf 8855401020266358947884) (lf 5704687641) (lf 5704687641)) (lf 1466519) (lf 53332690001951) (lf 3326235)) (node (node (lf 103914654638221) (lf 16577331248) (lf 103914654638221) (lf 103914654638221)) (lf 9298023808194401697948) (lf 1892455) (lf 3211615)) (node (node (lf 1351843) (lf 140747018862606) (lf 1351843) (lf 1351843)) (lf 1712329) (lf 9224480056518695862450) (lf 963853892805378072))) (node (node (node (lf 1155085) (lf 9298122867041077215256) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 8117306067439661121562) (lf 855780697969049742) (lf 855780697969049742)) (lf 6510272537) (lf 70926889525313)) (node (node (lf 2214797335) (lf 8855446060660679245876) (lf 2214797335) (lf 2214797335)) (lf 12953526441) (lf 1843297) (lf 3326257)) (node (node (lf 52228882915343) (lf 14899634270) (lf 52228882915343) (lf 52228882915343)) (lf 17114325167) (lf 16174882985) (lf 3162479)) (node (node (lf 6641602578041397330052) (lf 122056528871456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832738445) (lf 974935) (lf 1080958478233501740))) (node (node (node (lf 87420906365063) (lf 7084333436405832597532) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607917) (lf 8191345269503022563398) (lf 132504104607917) (lf 132504104607917)) (lf 8255135771) (lf 9482770506747171700928)) (node (node (lf 981871590655615122) (lf 1144037464077221984) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 70925010313249) (lf 3326269)) (node (node (lf 8191210140627843104918) (lf 846775146974248992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288670369) (lf 1648386740367179854) (lf 3219847)) (node (node (lf 101716705222821) (lf 114361826410556) (lf 101716705222821) (lf 101716705222821)) (lf 14966972559) (lf 16980598971) (lf 1144037460319125600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084324427007554584600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042157) (lf 6936714439023520940044) (lf 4094042157) (lf 4094042157)) (lf 6107603027) (lf 139104664395965)) (node (node (lf 936845489248256140) (lf 7084360466799689891884) (lf 936845489248256140) (lf 936845489248256140)) (lf 9002857885867424759972) (lf 139103322218709) (lf 3293455)) (node (node (lf 51131384602653) (lf 12013748250) (lf 51131384602653) (lf 51131384602653)) (lf 95509714816837451367415836) (lf 15504023779) (lf 3342673)) (node (node (lf 123705863954589) (lf 120955675049996) (lf 123705863954589) (lf 123705863954589)) (lf 12027664488512300269574) (lf 811059) (lf 1135030259721961539))) (node (node (node (lf 1543626759) (lf 7822284261949826400280) (lf 1543626759) (lf 1543626759)) (node (lf 846773498580074636) (lf 6936714440123032567822) (lf 846773498580074636) (lf 846773498580074636)) (lf 103367511432038389123694614) (lf 2105473)) (node (node (lf 10182981059645553180690) (lf 9372062976718496792620) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 2023591) (lf 105784551419033653416149022) (lf 3211553)) (node (node (lf 990879889489084556) (lf 13288128563) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362592287) (lf 15504007367) (lf 3514795)) (node (node (lf 1351717) (lf 103364428267546) (lf 1351717) (lf 1351717)) (lf 1695949) (lf 8389566565) (lf 1116976280136253464))) (node (node (node (lf 9887652997285959254020) (lf 9150593950447406153752) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62126769446953) (lf 8117306070738196004896) (lf 62126769446953) (lf 62126769446953)) (lf 8120868889) (lf 70926084087873)) (node (node (lf 10738671766) (lf 9150593972437638709312) (lf 10738671766) (lf 10738671766)) (lf 9150449853405299277976) (lf 53332690051105) (lf 3359031)) (node (node (lf 122606352326811) (lf 17181892736) (lf 122606352326811) (lf 122606352326811)) (lf 35738221944865) (lf 1925347) (lf 3482023)) (node (node (lf 3154452519) (lf 108862657576996) (lf 3154452519) (lf 3154452519)) (lf 5436465167) (lf 2023639) (lf 837768496401563700))) (node (node (node (lf 927828394321764486) (lf 7084387479601361141788) (lf 927828394321764486) (lf 927828394321764486)) (lf 8855301943827497320592) (lf 16846135515) (lf 9482761497348356702400)) (node (node (lf 1286173) (lf 8412724221582542372950) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 70925010214945) (lf 3547567)) (node (node (lf 1318945) (lf 990890335050367008) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 1974385) (lf 3383707)) (node (node (lf 828759099802173604) (lf 114362497499206) (lf 828759099802173604) (lf 828759099802173604)) (lf 184724396580942) (lf 16846119099) (lf 1135043455203901560)))) (node (node (node (node (lf 1204359) (lf 8855211858086892765208) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 7674638245168773726220) (lf 3020201997) (lf 3020201997)) (lf 14295916691) (lf 1139548161054572732)) (node (node (lf 1204243) (lf 9297996777246626889772) (lf 1204243) (lf 1204243)) (lf 93696104730989123072213014) (lf 9298167940976811344076) (lf 3227925)) (node (node (lf 51131384569869) (lf 16577200160) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472885) (lf 6778806309) (lf 3490139)) (node (node (lf 106113677893777) (lf 87970459942926) (lf 106113677893777) (lf 106113677893777)) (lf 1035945575865450695) (lf 2007219) (lf 756688309945958424))) (node (node (node (lf 4765048839) (lf 9298023787849274884120) (lf 4765048839) (lf 4765048839)) (node (lf 4228243471) (lf 7674638246268285353998) (lf 4228243471) (lf 4228243471)) (lf 1108007568553951382) (lf 70927023808625)) (node (node (lf 10671562903) (lf 7084387492795500675124) (lf 10671562903) (lf 10671562903)) (lf 8120639541) (lf 140202833862815) (lf 3227941)) (node (node (lf 1302559) (lf 13959299123) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 16711999717) (lf 3424615)) (node (node (lf 29140078370853) (lf 122056126218266) (lf 29140078370853) (lf 29140078370853)) (lf 1925327) (lf 16980549845) (lf 1008893187614048286))) (node (node (node (lf 918828891648401540) (lf 9298239960631389061144) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783085) (lf 8191345248612301635616) (lf 106114751783085) (lf 106114751783085)) (lf 1549304248285167640) (lf 141304358904033)) (node (node (lf 1269787) (lf 9372026958916594040896) (lf 1269787) (lf 1269787)) (lf 11585104750433446281242) (lf 70925010329681) (lf 3522871)) (node (node (lf 122608365609119) (lf 936847138179645452) (lf 122608365609119) (lf 122608365609119)) (lf 96718788228421268288241712) (lf 8389435437) (lf 3539315)) (node (node (lf 15503581351) (lf 140748495257636) (lf 15503581351) (lf 15503581351)) (lf 778319) (lf 1153058410315284664) (lf 1080969473349779520))) (node (node (node (lf 88520417992845) (lf 8855446047466539712540) (lf 88520417992845) (lf 88520417992845)) (lf 483379) (lf 14967070875) (lf 3416479)) (node (node (lf 51129505521691) (lf 9372026976508780085344) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860061) (lf 141302345490641) (lf 3293511)) (node (node (lf 35736342749209) (lf 936847139790258212) (lf 35736342749209) (lf 35736342749209)) (lf 9445602263833815416992) (lf 8657969233) (lf 123154966773771)) (node (node (lf 15772115117) (lf 120960238452816) (lf 15772115117) (lf 15772115117)) (lf 184725470445649) (lf 8389615677) (lf 6420169582758764707864))))) (node (node (node (node (node (lf 548869) (lf 8855139800492854706200) (lf 548869) (lf 548869)) (node (lf 128655344107682) (lf 140752387571806) (lf 128655344107682) (lf 128655344107682)) (lf 132506252353681) (lf 8389566525)) (node (node (lf 114910844559503) (lf 963880282023968798) (lf 114910844559503) (lf 114910844559503)) (lf 1466515) (lf 12839492374438441861204) (lf 3260685)) (node (node (lf 51129237069837) (lf 9395658764) (lf 51129237069837) (lf 51129237069837)) (lf 68723839311917) (lf 141302345474209) (lf 3293515)) (node (node (lf 10625612834976808796184) (lf 84671790792716) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 125358554317000) (lf 70926083956785) (lf 1080949679992627228))) (node (node (node (lf 106501) (lf 7084360455804573614104) (lf 106501) (lf 106501)) (node (lf 12684992677) (lf 8117504218126684389388) (lf 12684992677) (lf 12684992677)) (lf 761941) (lf 141304358985951)) (node (node (lf 945853788618670227) (lf 8265096202707324796972) (lf 945853788618670227) (lf 945853788618670227)) (lf 2023609) (lf 9298167940976408625308) (lf 3244315)) (node (node (lf 103914386186381) (lf 11811577904) (lf 103914386186381) (lf 103914386186381)) (lf 139100905906333) (lf 2007269) (lf 3293533)) (node (node (lf 8265006124671624773776) (lf 114358739402766) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027399367) (lf 2056371) (lf 864774701003046936))) (node (node (node (lf 106507) (lf 8265105198911463276568) (lf 106507) (lf 106507)) (node (lf 105015240155279) (lf 9445723835731228196878) (lf 105015240155279) (lf 105015240155279)) (lf 8120885333) (lf 70927023611969)) (node (node (lf 14429708439) (lf 8265105214304626065460) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 9371954918371161129118) (lf 3211569)) (node (node (lf 34636831121423) (lf 14765416540) (lf 34636831121423) (lf 34636831121423)) (lf 12819325087) (lf 16711983305) (lf 3260781)) (node (node (lf 88255274414894044227608580) (lf 108862389141536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14027432077) (lf 991351) (lf 864785696119324716))) (node (node (node (lf 9961593105863866925062) (lf 6641602571436743295004) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607919) (lf 8191345250811324891172) (lf 132504104607919) (lf 132504104607919)) (lf 6241869851) (lf 141303956250849)) (node (node (lf 85232590957988797898440714) (lf 1117010368754810966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9224227824150620029082) (lf 6510321697) (lf 3195197)) (node (node (lf 122608365592719) (lf 806232304564568090) (lf 122608365592719) (lf 122608365592719)) (lf 141300197728441) (lf 1639378441600794668) (lf 3449251)) (node (node (lf 97318121824421) (lf 122057602613296) (lf 97318121824421) (lf 97318121824421)) (lf 14027448463) (lf 8523833435) (lf 131954818285680)))) (node (node (node (node (lf 155659) (lf 8855148807692109463576) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 7674566187574735667212) (lf 26941055082509) (lf 26941055082509)) (lf 8855446076609906966672) (lf 139105067049149)) (node (node (lf 114910844690577) (lf 9297996775047603634216) (lf 114910844690577) (lf 114910844690577)) (lf 93091568025198314593337380) (lf 12839492374438441811996) (lf 3211535)) (node (node (lf 6241394717) (lf 12013649934) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 1153045214564843680) (lf 3244369)) (node (node (lf 10625756967207516209176) (lf 103363488743436) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 125358554316932) (lf 141303419117745) (lf 1008923970718318603))) (node (node (node (lf 1155205) (lf 9150395792063801491480) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 6493974567954688507918) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 9445881521099733975230)) (node (node (lf 5704687645) (lf 8855446056262632734764) (lf 5704687645) (lf 5704687645)) (lf 1564839) (lf 69825498701855) (lf 3490077)) (node (node (lf 121506840682637) (lf 12616958003) (lf 121506840682637) (lf 121506840682637)) (lf 9298023808194401632412) (lf 6913024071) (lf 3244383)) (node (node (lf 15235063971) (lf 87971265249306) (lf 15235063971) (lf 15235063971)) (lf 745551) (lf 8389599349) (lf 1008889889079164952))) (node (node (node (lf 1206980094170578948) (lf 9371909843336049639448) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450033) (lf 7305703371390492999706) (lf 1450033) (lf 1450033)) (lf 8120885273) (lf 70926621089889)) (node (node (lf 204823) (lf 9150666023434607001652) (lf 204823) (lf 204823)) (lf 12953526425) (lf 6510338141) (lf 3375413)) (node (node (lf 86441664369572614550765582) (lf 14899142750) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17114325151) (lf 1080990369708572840) (lf 3211631)) (node (node (lf 8412490009117514285188) (lf 140748226822176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5436465223) (lf 2040055) (lf 810743600102408238))) (node (node (node (lf 96216999387271) (lf 6862999529118679597084) (lf 96216999387271) (lf 96216999387271)) (node (lf 132503030833297) (lf 8191345275000580702288) (lf 132503030833297) (lf 132503030833297)) (lf 104576584825608357357961242) (lf 9482770506747171569856)) (node (node (lf 981886983952629915) (lf 1135039060915486832) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 8657838161) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 936836688792412192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197695665) (lf 1648386740367179822) (lf 3375485)) (node (node (lf 11879653541) (lf 120958896275516) (lf 11879653541) (lf 11879653541)) (lf 999913480378695822) (lf 17114816747) (lf 1117024658647875696)))) (node (node (node (node (lf 1106053) (lf 7822194189957278826520) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 7674584201973245181964) (lf 3288702989) (lf 3288702989)) (lf 6107619411) (lf 1153060609606975708)) (node (node (lf 7674638256168252850316) (lf 7896017206044386557996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675520925874) (lf 123709890928797) (lf 3326223)) (node (node (lf 4093878285) (lf 10737836064) (lf 4093878285) (lf 4093878285)) (lf 95509714830349899516968988) (lf 15369789603) (lf 3424599)) (node (node (lf 106113677910161) (lf 122055186694156) (lf 106113677910161) (lf 106113677910161)) (lf 12027736546106338197510) (lf 111830139851395718072385586) (lf 1144037459110920259))) (node (node (node (lf 2617368583) (lf 7896071238244798824472) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 8117306060842591354894) (lf 1433647) (lf 1433647)) (lf 122609976631495) (lf 70927023841401)) (node (node (lf 10182981059645553131524) (lf 9372080991117006307372) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 2023575) (lf 105785658228184424664121374) (lf 3277089)) (node (node (lf 990895282853224602) (lf 13289021510) (lf 990895282853224602) (lf 990895282853224602)) (lf 8523358271) (lf 15503777959) (lf 3375461)) (node (node (lf 55528088969251) (lf 108861986488346) (lf 55528088969251) (lf 55528088969251)) (lf 1794253) (lf 8389566517) (lf 1134990678645768216))) (node (node (node (lf 95118293082253) (lf 9298167903037351002136) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126824) (lf 8191093047033168429088) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8120967193) (lf 141304359002361)) (node (node (lf 101165808427158) (lf 9371954901322555981888) (lf 101165808427158) (lf 101165808427158)) (lf 1531963) (lf 6510338129) (lf 3408183)) (node (node (lf 88521357582479) (lf 806234502648332300) (lf 88521357582479) (lf 88521357582479)) (lf 70922862567473) (lf 2056427) (lf 3359091)) (node (node (lf 6912548903) (lf 114360215797796) (lf 6912548903) (lf 6912548903)) (lf 6375989319) (lf 13872528070710259515448) (lf 864790094165835828))) (node (node (node (lf 927837190414786694) (lf 7822284264148849655836) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497287824) (lf 14832853147) (lf 3162371)) (node (node (lf 2214830107) (lf 8855446079352376918102) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 123710025212113) (lf 3162439)) (node (node (lf 18144022470681) (lf 806241101328810020) (lf 18144022470681) (lf 18144022470681)) (lf 9445602264933595545776) (lf 1056881) (lf 3408255)) (node (node (lf 11745468579) (lf 120959567364166) (lf 11745468579) (lf 11745468579)) (lf 184725470322766) (lf 9372081034554964132026) (lf 1144050654458658936)))) (node (node (node (node (lf 1335431) (lf 9150359763266782461976) (lf 1335431) (lf 1335431)) (node (lf 4094009357) (lf 8117360102938608271372) (lf 4094009357) (lf 4094009357)) (lf 14430134419) (lf 1153060609204125884)) (node (node (lf 221203) (lf 9298023798844391161900) (lf 221203) (lf 221203)) (lf 1515699) (lf 8265136760400524181660) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 11006271524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557073053) (lf 7852564517) (lf 3178845)) (node (node (lf 123705863938193) (lf 90169483231246) (lf 123705863938193) (lf 123705863938193)) (lf 963883583378350214) (lf 2056439) (lf 774702708455473176))) (node (node (node (lf 10134610055) (lf 963880281621315608) (lf 10134610055) (lf 10134610055)) (node (lf 11879702695) (lf 8117360104038119899150) (lf 11879702695) (lf 11879702695)) (lf 1108003719927611542) (lf 70927023808609)) (node (node (lf 10268893319) (lf 9297996781644673400884) (lf 10268893319) (lf 10268893319)) (lf 4362543145) (lf 122610245099679) (lf 3309861)) (node (node (lf 18144022454287) (lf 13960110160) (lf 18144022454287) (lf 18144022454287)) (lf 12953575599) (lf 16175128777) (lf 3457383)) (node (node (lf 55528894308389) (lf 140747824168986) (lf 55528894308389) (lf 55528894308389)) (lf 1925339) (lf 16980549813) (lf 774711504548495400))) (node (node (node (lf 918828892453732493) (lf 9372026936926361485336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318524526737) (lf 6936768495413189017636) (lf 97318524526737) (lf 97318524526737)) (lf 1549304248956256280) (lf 141304358904001)) (node (node (lf 32437673631771) (lf 9298276011418640646208) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957909018) (lf 53332689952801) (lf 3359035)) (node (node (lf 87421577519247) (lf 1153019920293822476) (lf 87421577519247) (lf 87421577519247)) (lf 96718788228421268019740704) (lf 200119438671972) (lf 3252619)) (node (node (lf 1384489) (lf 103365904662576) (lf 1384489) (lf 1384489)) (lf 6375989263) (lf 2056315) (lf 1116998270368809024))) (node (node (node (lf 97316511015053) (lf 6641602572536254922782) (lf 97316511015053) (lf 97316511015053)) (lf 417811) (lf 14698569883) (lf 3383707)) (node (node (lf 1946378253) (lf 9372063005305799114848) (lf 1946378253) (lf 1946378253)) (lf 35738221977645) (lf 123710025113761) (lf 3342663)) (node (node (lf 53328528793625) (lf 990882084149420068) (lf 53328528793625) (lf 53328528793625)) (lf 581699) (lf 7583965233) (lf 131951059927051)) (node (node (lf 15772115119) (lf 122059750096976) (lf 15772115119) (lf 15772115119)) (lf 132505178595473) (lf 8658067573) (lf 6641530511643681980440))))))
set_option maxRecDepth 524288 in
private def p20698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4357472b8ee21d6238ec7710e711b863b886e088df1dd423746eb8e621baa33dc75f0cf51c663af87188df71d7c37d46d98ed61b6233bc76b0ced1c6e3b5874c8e0f1dac39545978eba165a382c75b0b2d11be38d846e8e071c7423743b38e0a0eca380c70307651b6e38383b28db31c041d9429d8db60a7236bc6d9053919e636b829c802b19e400a467b8cf6005233bc67700292a061ed804915012b0620f8ac0954b1744552462b8ba218aa319c5d10c6518b62e8862c8c63174431840a7850e029a2eec5cf0bb90a5e140829683bb174c0ee45398ba614e221dc5d50875110e2ea8442887b175421e44418baa11025bbc0830486054c03c83bd15452dd60418a8580860fac5424769808e03fc04f876900a92dce1108aa2839f07bc0e74b7180620f24215852b071d2d8e23a8b62958f0b942d6436d808e2b1a1b0c08302a6187c0d3801d01460d841b68073048b091415c47538e621d4a5b7c5230a4e16b2173c221048606b41008aa3077a155c173807896db188c2b94acd87da11c427d8acc953f0f240448a9e96d70f2454f468b8d161bbc38a83f696d3049430f4b67878a140c2074b658c12122a541c29d0b2e2a0c36b41f183e20ae20afc15f05712d8e23985ac96c32b542b246dd853a1bd436e46a58eda1a92166c2cd06e91d5e15c8041049201ea390c7570e4117662ec867496bf0f0c1c446838eda1a0a5aec35b0c021f825adc031071529ce1418a7296b311c424f4b57803a01d25aac6090ac52d4e54882588497092c15c4b4d8baa00fc220434786822d340b842e785060d1c1734aff875e182457f4b518c121f825a7c28305cd2d361528374948f180c3048a46887f175421f4b4b8d6e061a5a4c35504b12d1e21585ac968b08a454c4b43845206b4103473d8ece1cf2513c1170236289a366c6ef0d992d0620d85ac95ff2bfc2b147598eb2165a59fc057113d2cf6213848896770d6c27980d1031d2ce62448b37960a1c3259ac51b08460e3a3a1c7430eda1c3234dc76d0d352cce2c483c3075a1022598c031071d2cbe06880b2965b13042ea80c7087d2c0e05b869d8ebe1a7238bc7670e2d2bbe57784c300ea106c58141d1835a0742595c55507812ca62ab8b24964f0f04592c5550b592c8e2c484088d471a8c3b586b29643007c1004abd88e22af235cc6ef0d711d962ea8764831b0d540c64b1f84b2063411b813d00f52c761e2850508152c6e04583c7153d2c5e23e80ee960f00b45834af98eda2be2447c121162e016a373c76d0dcd223644782eb11192c66269848a962f0edc0764b15804e2b6a589c01901e12c461df8208953708a454d4afd805a06b457e4b0f81022a6a3a8c47d01e51ba63a886e8961b14a40e84b0b8dde1a2a584c01f00ed2c1e11480608d6f1d4435b4ae584122b941024b058eda1c82581c03f087d2bce03e8af31603005c03a4aff8e8e2a342454afd8452073257dc471098d2be63a1856289eb13d41fe4af7879600bc294838a95eb1c3427783fc8e4b1c943a8871107f92bce1e6807d025e016a578c2150ac52bbe2ea85d109952bb62ea85d10981059e0b3834d00f52bae09881aa95d30b8c0774ae781f22b2404f87688d531d443544ae5835a08d2571c1ad04112b861138adf835a073a56ec21715b72b440284ad98c12087c08e856314f2014a56bc56315ab1d24393436386c60dc415c4ad3850e0a140114ad194f2158a52ec4e309e22972567c5f90ac51b2e39886ca959b056c2614acb8e2a1ca41fa83af09112b2602380270216013a0abc15702b20ae2563c02700aa2b1653c85608e931cc43a444c9879601821c6c0310719131626483bb09892b0e1de83bf09852b06062843c955717441a48aaa8c5f17443174abf854a0a840b94abd89f6128a384c70907652aee1fa8ab98d161bbc38a47738846127233ec67d0ee52ade3478ab58eda1d0a2dcc5cf0b710b6e13e80df05b52ace13e82da956311a40a680e4955f06741bc476981ca29f43404765883610fa369c7670da51b7e3ba86de8ec717442f4862a8cfb1dd43b042d98cfa1b8416c47558de61d9c3b2429b85020a6a361c6c30eaa1da2368c281058a0a5a0b7c6d10ec505ae0b582b102dd28260818a08955b062434187578eda1ad239fc7550e7d19fe33f87570b2d1b463b886d0955717cc31746c18de61d9c3604aa98ba20d34318429585020a5214cc28105312a9e2f282d984fa0b62552c5e90c592a8e0d68202954302ec06c4817903e114440b469f8ea21a7a30fc47701d90a4e14082928c37187c2cc861a86fb16f430e40db8b32169421640d581b60a9406a437986fa0a841bc48fd91ae23f432888fe92032364480863b12052a7e0978a9d805e016a54dc02d14ed07ce01781f2953300bc1e5805c952f08bc02e4a9580a22a4e12b8a918d061db43634a8f8d0e2a363a887248d7f1cc435f4a8b8472019a544c3e7081901460238050950f023454345b98b721772033c04900cd2a1e1128a76950b090c03b4a838ee21d6237bc76b0ded1b562bd85608d9f0a7436787750da92a0601c806694ff1a04346c76b0d1929f63b586a294f71a943b6868e94f31d24398868894ef0f1c02e4a758d0a1af63af86bc88270f9c03b441188220ed42094a73869217cc17341f387960e2a0eec1dd0a7107ae0f981eb057129c615d82eb06b9) (ReplayFast.packedGroup 6 0xc1418582f911790c06180886910ce0bac435486986020bbc17a8894889f027c013844f01cd0c0643488930602226a308c2830502239a2ecc6110bb10cbe098832e817f02fc44f889905d6227205fc0bf11360bdc44a40bf85e20c0c44940bb817e02ec0114c7187aa019a52fcc71121d23ae09886130941239e098836b0c260cb23e4c2350f91239638583f68ed729f434683df0ed521163548710907f0314011444f8d521a1c02a42998b8a0a62226c21f043a297a0fbc1f70045112e41f844d1082112c422444d889e1134475483f91ca20fc22b88e680d700e41ed806a98f3135c1fdc3d107f5285610b8211042a285240dc821103a156440d4bf38b662fca63bc6df0edd31d601c89e080370efc1db80610036081a639c3d507ed31c62c28c34976b096428a8a8094f72ed453d85d698df15e41fc4c63884e318a636c3d30db131ae2c283f898d304f421784b898cf085c2bd856298cb04f42614c63823230fc630ca8f0911317e55d8ac898bb118c1e88700894f00e41cb44a189420edc2534c5b878e020402d4c5989c60fd2621c6830d1a310c0274c57878e103262ac43308b1314e38f848a98a30f9c2054c4f826608c402f4ad195a20152626c47d02aa130a5ccc4671731312e2138b34989315641d94c4782a601d2622cab907f1310e000806498830ee41db82e301e200841034c3f804e046402741e5857e0792360c2e301e10d7e318862b054216642ee41d980462b4c0ec82b883cb0794360835e987b0f241e04c3b80860fac03b4c398cb20d345524c378b0a1cc261ac3d507ee30640334b1988c62c62600c049029a11a460080649867022402f41cf806206b429481ce8deb00a410e805085cf1bd417344e989d215f41f94c31893e129c23085f9185f1b643a08562952f00b454b4c2d877a2b0c260834f0c590d860928360981711c46054c2b824a30a623b849e984f2c2c5654c258226013a611c10708ce12221d9c3b318432a342434c1f804e03fc04f804f0d021a1437b869d072a2f9c22680b2983b0fb40ad807497db2cd42318bec983700c4294838e98331a5c38a4c17827a131a60ac6d90e15304e09f8064982313ac1fa4c0f8e160fca606c6fb0e1d2cde59b848e98170fb42614c098e62301e55c80508a2f119c38045158d1a1b121d1c5170a2a008c1d183a107d22b02602c68d17ed300e23e817098031a5c3844bff87120e7c214843c97fb108c22c41cb8b86072a5fdc3a915ed05960b2807497d311ec5f44bf98e921b6a5fbc03907b60192541c6971781072e0e58294819b03345414a8b87c22a2a5fac3cd0252016a276c60109da123a5f9c2bd0b8d202e311880a8bd7128c24f85bd0bd616b22f9c09f17950d262f983490c592fc656a8b4e97df04f40c44bdf805e0f2c5ef4bed951a0eca5f5cb4f17821a5c3944be98aae0f025f3c44507292f960948be097bf01fc5ef4be387962c1a5f0c22500c12f7e112805c97bb2c2c02a4bdb818e11025ecc3dd0db1091603a824500ed2f5e059824b8d421ca2124c249049511262248188848b0d2c1224bd5883e10fa5a7c4d5169d2f4e09e84ca97a3009c0274bcf88e21272210c4370841120624085ac8e73050c2348738979b1b942cb4bcb828611a4072415f82c2057a351c467027e039435181889793119c09f8738972f119c09f8b9701c92cbe2138b2e978f052426d8bc59782062435b869297830f7c5e04bc3813e02ca5e0c14900c92efe01c83db027e03e40328a7f009d2ef62b4856097771a0c5644bb989a6121a34fc69f0d0d1a9e34e86a6976f083c02841b383661462577caef016d2eae2dd8baa8e6b053439a4bb587be05340344bb38a0e128a5d8c1b100452ebe2e1829a975b1c04396448189020b940784ba787be2e9a5d5c2cb0bb92ea607f8b8c974f05340324ba58d0601525d1c68100a918ce33a86730bd218ca39fc3490be618ca14ec73f05392e8603a803f05712e7e20d843c973b1aa41d94297858e0a5a5cdc46701cd2d3e2318488966b118c59a441d9616013a1a2c345169d029e20e80a69733027c08180e4972f1aa43498064972b17e42b24b938c02160c2b34b918a360ea40f94b35899e12220e3c02b038e2cd405b4b8f8c02160c2b14b8d813e03925c5c07d16d52e26350874a953b0f2c54e4b8781122e161128a98970714b41d483a097030fac021823700f514ae3a58b0b16fd1496292852b0b592dee53e846716f603925bfc11900a52df653e846701ce2dee00986d896f3109c2474b77842e29c2577c1bb0ced2b9e1f5804300f52ac63418a71804e01423bac0510002019a3b8c0390edb10cc1ca476b829a175c3b4c00b00c91d9e11c85728ebf00e41ca475d87d6010c03a475b847201a23acc23915011d361f68aee8e73012c5734735804e1da2398c3cf07ed1bd61108b768baf012c55845338b9614ca16fc27d05bd10d62e684348b8f171c2eb46258b9218921ccc37f07310b7613e82dc81c7012c07140e78096039a1c9c37f07250e5e1bf839681cb012c0724069809201a2147c27b051d01ae024806a80cb0124032439586fe0e52377c33314e1013e023804e80a7011c0294055808e0152372c6f50dc91b5e3b386d68ddb1bbc37646ad8dde1ab2350c6ef0d411a5e37786968e031db438040158eda005235dc76d0d751c0e39a87028d5f)) (q (ReplayFast.packedGroup 6 0x5ba2c3c5871a69359621984b4969308545a44d6389be29726b0c13d1701357e0b18ae89a970fac6a54b55842a2d525abc3ed02c62d5c0794b8d81ee2e326aec4671ab91c860c78721091d2e4e3938749172530be2bd8c2e8ddb1bb43a54d5d81fa122202dc01d079a04a430f806d00b5356e05e80a30c3d33861e68ce09ab3012c2348b9c9aaf012c2338ccb03e331b438541e983d207c26aacccb0eea1c2a673c70d0e9e31bc2b9862119cd3106086818e896b050c23484b49627355412d4ad7992e182456b401b84560b8c0938c4100362c4c0304d55956a1b1a6a9c47701dd35060258d409aa317ac1e04d4f8e361d02123c24700f20d0413a4a4981fe042c08c8a4882cb00fc0b24d4d86d20cc2122c0410489352e2e985d500860e926a4c15301dd296e08c811714b532561e98c949a8f119c23189bc82b305640f54c07980e0fda6a2c113169d350e4dc85f313fd350623486d89a7f0a1c14180f09a7b04940a98b570c3d0d161038345040534ee07f804e87f7137c1fd4d398e1a3292651cc45009d30061f6815b00f12e860ab8ba0972f175406382b881c703fc0714b6d87ba2db22d0c21f19450e8e2d083a296fb0f7c6004b7b81fa2e5a351c0fd0d4521a60258b7c8eeb012c5bd474d8eba1d3237fc3d50ee90f6e1ed86fe860b0c14434473588d21cd2227c0ff089d13a61e984e88ecf15ec3b34ad9808e2b620b7c2bd02dd33ee1e38cfa82bb14040ae477187b61dc2226c21708990b9e04182e699ef0f0c688488f80fa223a663c33719ed129e1ed84a69927089c64948eb8a0e23aa627c3cd189d073e11081ce82cf0fb40b345b9879a331a18ec31d0b7130a60178c2891630f2c45841b38aaa06ca14cc2c905312b0606087648ff3175456047f78fee1f8c32587f89a6f11dc09284a29a6b0d6c12c489b89e2226a699c57b0ae134c623184b4973704f4079427d84fe09f45cd4d2f84fe09ec0138119016d34b623884fb093d2c0e58186849a571a8438a44c9805e1322694c5030811349e23b812b09490b8611182e104820802692c4f7081d348e10b8ccb157233a2690c3d518b1347e5dd889e9a3b13c465f48459a0221142f94a7b847229ea68dc3e90781346607683bb00e9345e1e884d107e934061e88d008edf19fc305c76f0c15345623b83c08be703dc2f94d1381ee2f0a688c3e3074e1032687cab50ac12d6e1d68b5a9a1b0874685c0511a131a0c3868d0787a615e41fb4b5b8a522d6a682c37f08c60f5c36c4d038a360e1a055ca8d0155309e2718c3f0232109c6134abb879a2aea680c4df07e933fe1ea8c1099fb0f942074cc3883610ea5ecc46317b12f160a48bc48b670f94661416f8b6605bc5f9476d87ae1db267dc5090116103a330c119022e27ba2dfc5e50c1516c62d882c30b8d16ce2d9828e8b730b1414ac5bf05290b4633082d10b7133e60988cf299ef18ec312c5e10c4912f606d84bc99eb1a340068064996b0f8465a4a7594ea07120d2c4fb034933ce30984a299e333c407245bb806a00dc36b42cb859616ec14a4cf1875e0192368c5c50da1223e0a98121111e016c00e83b500e90b3e085805481af0b3c06b4a9184b62a44029415d8c5205742634cef8d2e1cca676c31f06f133ae034851504b133a6089805299cf133426342bf84ae0afc12c4ce58456219a671c20d1691331e0998cc699c304a40304bb780522eda66fc68d0e1631f2360c4770d81335e23883e519ad2ba623b812b15d133760428b1c99b70b8c0754cd98086008a66bc4f7098d33560428c50950708345414cd38a2a095a668c08b199f08ac02f4cc7805a331a666c3c70116016a665c4eb07f13326016823300b9331e1198060998b0fac021875d073e04f421784b4998713fc205429385920a4a660c10b197f03440c44cbd8e261d4c2b64cb5996a019a65dc4f107e532e638c870e996f00d40a2806497772eec38647e98c461fa265ac6950ea615ca659c201196300840784caf81e600841004a939526014a575c36915d50546051815101d92a8e1138aa2995b2a3c0294cab988a30fa654c19f032a1d72653c07b033201da652c4d107f5328e3048ad09943075c289853298df0f4c6374c9f85c608123afc3db0ebd2d6e1e18b5a993b0f4c1fb4c9b8ef21892541c35504b51bfe3b8803915061bfa64cc46701fa039264bc11509aa118c5b24c9589de0fd2632c3c3074e0e1a3afc6f70d1a00e43af8065085e3192649c1ad05c6081a648c4f70815323e10b8050906b0d6c41a41a980ea06a401f804106c532361e183a70711322e245841d883a1ca2644c08f082131866308054990f01f41b2c15b0eb909e61b281ed04f13216630805299070ea45ad4c2987960e2255dc129185122c6017838e914f0f641ca487791621154453483589e6063a055c71107e902a643b8835015602a2460cabb009d02a605488c0906b20d44004c81851a1ffa41ac827015e20d25e9c62117a531fe02183eb073d09861308200913f0f4c44f4c7d87a615fc1fb4c7b87920e3a135c26b06f1239e1e7889f89e20fd244ec2ed0fad1eee21787b987b61d7a056c79b0f7202b43dd4877900221c4056887691370f541fa48998452017244ac1171127086402a486b87920e1a2dec3e700e912f624a85bd0c2d0d3e25e834f0c61219e1e6813300c10c2e2928b30860b) (q (ReplayFast.packedGroup 6 0xc4309829a8ddb14a430341bd837e06f46d546dd848619e61118cb28cef00a460446738e86374a30fcc5d1a7100ee5ef803a8c0f00c41e4838a8bff374c4c744e989d632aa01dc1cf0076275c1ec89c118be262a235c4e90e8637221f9c1430be611a46f94353821a0a3410d86030dd906ee0b18de883732d8c1e484f9093a19c421486270b5900f6111881c80770d4c01d85ff1312241c485803d1329062e1718c9f04020ef4584403d89d6043c2bc802b07b2034421383f30e1a1c2c3878b050d361bdc38c848f091202cc05c845f0c0a17ec300846500160a2c1cb85c70a5e35b201dc3c90bfe2624303898f0af200ac1ec837f09e203441f9870d0e161c5434d86a50d7200ec1058e050486012c07b809f0be602c44cb81b907da19dc0198bef00f500ee1ec857909e20fcc38787190e1a2ad4068898f1216241c2428dad0bf200ec4c38d27084611642198d5f132d00ee1ec857909e20fcc3868ab51b56147c28e8dad0e2a1ae434d870b01a200ac1bf804b01ee027c63680b10bc611ac14581bb0ede1cac33b803d0076062c33c46079216241c242821b0af20f641bf84f11a560fcc005800f0e1a1c2c55a8d590dee36b46d585e30eda181c28e80a08bff00a46ec442585ae03ca1a9c9c91326042c0148047127a25041ec837f043a0b3c34486810d0a1a1c3a48d750d3a1adc2308b21090a0f2406a80d1178627b430f8acf095228042bb867309e60db42fc85ff0bc6147405080b101660a2c0dd8423084a19dc6938597007a00ec4dc86dd03170d4c0a0818a9787087416786850d3a1a0437b802907b236cc50080d11bf2002c04f83950eda26e421789ff02c63772590c9931392087416786890dd61a04085804713fa2f6423389ff13720fb40b18bc30486088c1718b2100f52f0e4f6813b0c120a3458b82d706292b3e30984f9093a367c2118bc31371187e068837f07222b3c4ff812b0866200c5ed87f90c3d29d610e82cf0d0a1a740858029051a37e405c8011084629d428d886a9bb315e410e8c0885271f0c149879e97bb2f743a54dc18c023702376cdd90dda159a161cbd90e3d078e16181e29c13046c703c609091d38164c38243196711dc0958cb29c0715dc311885e84e7088413942cf804e0b3a695c4f101a20fcc6958df8896b12d42f948e795921a0c38688e69c0304645bf8a8f951e312a25cc3d90c46136421984b8912700a444947118e223292399c02917451ab604f8df8896b12d435687329bff1dd438f4dfd8792128a6fdc5a50c3137e6015810d051a02c20e2c28d0389317e2788c5e94eb045c1468a7500a937ae3a18daa8e5f10cc0a184b508d203ec396872f0d4a1bec6f580e49bef2a34625416587da05926fac62311f137ce352872d096d36e61218db88fdb188c3f640e3813e038a101c223040537c662280509bdf045c07f89b4982f188460b4769827e1da464c4ded88ce12326f5c00b0ed907660ec81db057137860858de099670b8c6594de985c603ca592c13d15d1185623b813105c60cbc078860f0c2a00840528b25040d08fe09e823e945b050c5164b5989ee2d6264acdd30e8632526f3c281050a07326f2c5770fcd1b0609586c09bc72a042b484a69bc3045c4e2427988321dba123c279048e0ae2658c2e3193e08041df8cb09a4b0f146924ddf899a10426eec4f91815376e37b86809a03090c5734bbb977634026ecc60306b20c5a27ac58109e9375e6c8870a9bab0a0c14282089ba7180c3394dd18ea6373e3898d069b9b020c6e5c243180109ce04182e706d2090c1394dc98c0219ca6e3ca8d091937163fc839e9b8714d40d9423f846e01aa0f3c1e7047e09ca6e0c5770abd36fe28283c5094536f6231848683e307c46834dbb85020a0c1944db9844609ca6d9c5771b6536de2c08db09b6b13fc2084db38c062b6a339c5770ac517462e785d10ce536c61ea8c068357055409182e3162d02f60d580bd034d36be2c7808f1b5136b62bc85629b5715e42b04da98a1210426d3c6910df61dc22d0c11d0b413696021839e96cf16245b34da390861ea420388409b4317242e5856c9b3f11dc09584a296470f142818b22979f0f1427b8bce974703fc6c88ba29acb0f7425a444989b63592222c4450891367607c81889a93049423b8d489b3704643008ad09b330f5c6a04d9782be2b9a0d7c1af004534d62c18d34979703e45e54d9587a615c2050c0a1013e1c0a6c9c52d0ae1128609884a08aaf155c10140ef82a603ba68cc68b14e1223e68c888e9b230f746a04c9387da056c03d40ef99260b8c09183bf01dd363e56a85669b1b10bc09e8d309a33005c00c807d02a6048468c4d8b89c635ac607c57907a6303a60acc1518f1362663c8d87981a1db26c2c74307e5360e2ea85d10989360610a86090acd1d3e23487010e9d2b1e0d98ac69aff1824084848a8cb7196c5524d7d82a62da26bdc4d70fd535e63a18566867f0cfc1bb4d778a9a2b7a390c6090e410b6616c86789aeb0f6436c4d5987b21c02620c0d118812b3e4ff89b91ab2350a382c2150c1230ba318c7dd0fe60d0c3184061879a04a423b8061159e1292381c7030e092b3e1058ace9ae700245ec4d7181f6063a6b5c04b1ad535be26889cc95bf00b41148ade852306b4113829103a535b633f87609ad7119c6364d6986820c7c1ba4d6786b6) (ReplayFast.packedGroup 6 0x3145ea497180da25c2577c02b15dd31761ee8cbc8bd70efc2f54c598bde0f02621c12119992f1e0688bc6986f139c6424b3d89c62cf2619c70d18b130360a980830eb923fe1e788ff0eb12b3e1ea8ace95a7135c5694c0987be012434686d9001a2f02602c5791b29300e27e89f097ff0f746994bfd86fe35d2597c10f165d238638688e10e152fe609f886497df04bc5834beb97f21b5255bc6d5156e1d625e1c35b13e52e7e0178a86973b08742bb8d9a963b0f8c1d38b1c972b14141e28b83875a33523adc3e10eb52d2e5a5869281e7031c0794b5787ce021469e44bb89762e7a482c5891b51237e0148050869b0d3431646398b5610fa31bc6391202236c31b46398c7a191431c88de91b7194432089048c6f18f431b88da920b192c4824b43855a16ac21e4b2199a6019a588c4db197d2a3e61f8119151d1ca66a2811317d61ca40008b0b18492c3611584c89613118c26b8c628edf03fc3b74ad39b0e0fd2567c4d707ea30343b84ab18a3622c23ddccb50d22188437d87bb09811be634186f894eb11f468d48ff8afe1a343858cca91c31a9434687688df31a3c37c870d1bc631ca46bc22b153123560968cce90eb15ec5aa487187ca3242437c585199619563868ab516a9193e10b8ce90d121d245c74365810a0d92182c13f17ed0bd6402883105ea20aa180c301060a193c43782ed10e1193e17f82f310e9190e327864311aa191447f46438c861954470464f8ca2193c31e88d681d318dc3f040a7818603a4053497b8b0227ca4bac57f151630641fe434b80ee0d2c03a4967844a30ca4b0c3e7081d21fe0148db0850f243c43f857912420a1c11b86dd850a0a0c1108200850f00c4639870b0d1a0f5414282870dba019a0f7c03103de227a43fc579005208746d8890e90f3010c1f583a08faf0a141438cd88cdb049433640eb8416090c100406d81d601b410b87d715621c323ebcc7d01d501b603689088f8300c40e94785986a00046d843af875e332a3c1c22902fd196602e83b9168501b61f880eb049e196403646f181ee347232cc22b0de105fe15582a9050a0a0c126820082ef19640bf817710f1196641c817b100105a614182810fae1f6417b87e080db03ac48c824f05520a7c1ba8169126203ac1df824f07e21bc411481fb01d60d5412783f100da02643e98239121d01b62c2835501f2093c1f885a905560a0c14080430a7201b43e987d70fb21f743ed82f70b2215ac3f086590fc501b61aa80f9008624dc1bf83d305060a1c036805701e61e0c4b48c37009603ec38688750f0a218a3c1c3550502245407d828d10e11bc607c828505062a64100806f013105a60758919049e0aa414f837512620a141418209046e2d0c07c8033049e0aac14f81f502d216145a486c50d961a343898c3712f6010c638896082d30d541428283041208dc019858516921b1c3628ab50d1a05a4638890e82d30a0c142820704160824140806f02d236aa28ac515169105a63e081bf0fad03ae494878301d6246207cc02f15a503ae48783d502d203ac09f80f911361c34621870a81d724540b483d5009203ac07a8ac90d021a1c34686b70de2003443f813d1a3921fe141828701e6118436c46f185060a1c37842618af213a20b4c90904c20f54142828702d221fc019802f004521fe346828505060a1c0328067027a08dc58880f282d305a448a426184c21c2c67f8946838b00ac0e24861846204da130c90902d21d4448a416982d20982132c9670e1633fa130c13f07aa012404f894708ce2dec64c800d173908be1ea80490a2d05a615482ad01ba05a448483cd04ca04fc1178a97050224c4490822510fd08be07b813f050a0a0c430822f005a09846f348618502218402b8931124221fe146821b10fd2186140886112620a344904265850a0a0c1408c4f026608c419482650401259e3468a7d0ed103ae15482ad05060a1c0758c031a7d242e60286808de32f0403286f1129923060148d0c913f0a141408b0c8f071e0c48c483b81ea046407f89750cda259a3c1c9290f062f7c494478581c21c023c1c3f102bd1dbe01388c08ea304a4336472b88fa2d5a378c13d0ea11b7e095866c8dbb00cc01146758bca1bc436f8ab301ba04d2336c4771a7d18a602b881288b703f46aa43b180120034636436f8a362e5424e42d5822a381a161c1631a010ae633a86710bb618a415c4161843e374a0afc03b02c2057c68f899082bf05842bc815f01aa347c06882d509e2010c1f58b8305850b5607b82d502c6261a0f5c3a90dd9057e0b080d51a3e13c44cb80d102be2654285810f03d5057e0b08d1f01aa265c44f870d0d4a17cc4c387130ea60344278890900860fac6a5857907a60ea41d0852d0ada0b0c310862305aa057c4cc42d58eba2b9c1348265101e05e441d42c38af231bc38987150d721d4c0c48d611b2907ae62587850f060b0a0b0c03b132627d4013810b07520fac5648da50d0a1a1c217869d0e322a340b089fd01a2109c27384890172116c24783b10c121804590816e82c300ec4fa8ac90d0a1c6434e868114fa1a243a483eb07523694217810b004e0f2437689d7043a034453a89ed02c211c45678a010aee13cc2b0851b17fa21aa0b0c6dd1a85057e2c583c900860fac1d483a10a6e36940b0815f018e07ac2ed836f087a2ffc16a866d0b36)))) (q (q (ReplayFast.packedGroup 6 0xa040b98915029a221a142c3c303ea01641f18cf708120e7c04784cd0066246441d80d117890a064a6890f03ea00e42198281123220ec5e34281968625341d685a70b3a0aa42d58daf0cda254c3178947085a109c31188f284b7119c631424d89fe33f2100c3c300b207be1d6820081d724a412d8285050603ac49481f503de0934685893e84cf14b4602425b925207d4143893e849b00a44904201810e2a220fac1f5121200bc543893e83eb24245c3806c82ff090c36e40718e92373a02fc3c51201016602c820b00e2080412681f512ee087410d895913be0f1c02f817e849b01c4100824d03ea25da126c20100e2260403680590416087410d895913be04b46dd836b0b21080610081f500e2016410582850506084410a895712f205fc10383b900be25f4036812d0991017e03880590416169c2ce82a9053e0a0c14085890102017c099812d0c2e0dec1954201842e01620fac05904160a14140889f0a8a1f02038c58d00e20164105858b040209340fa806d12fa08744ae42018b160164105820104b601b2100c07100b2082c2d3859d050a0a0c140897d043627b4100826704d20cac6278616849b093410e821f12f1096e0448a98849b255c10d895a83eb0da41bb407180b2082c142828303e9016602c80710b1a162c15485a70c5a093412d8375127d0dde2d3859d05060a0419583290262185a1bac93712a60dfc235894700da2a7c3368263121224844a687331229098e1f684fb02b62bea12dc05900e21634542807f0106057c4b841f58062096a038c07103ea24fa126c03100b20a14141824d04b7379c1318200849b088402c41f58b1a0162038c059050e01b402c8b870aea01642c5895f15ea01b41418281156a36b46e985f912b60da4111832a80b30e342c48929049a0e3402c81f504b6101c4a9829f05520dec2d3862d0b520aac48c835b0fc60b3c34486cb1a6a08dc61d853900e1096e0fa8059125215d44a98919059e1a24327835b050a0a0c3a486cb18ce058436a8d3504b617e411b8dd50402251c49883b9077e128c24e86df044e03d421189151242014c01481bf013e2c0a0fac953071a016449481f50a0a251c128c6010a56319a0fac24d071a0eb404283e70786102a0c9c3ad18a105a65b68d4f1b91016602c890880e315ac3ed4059871a093404088d7071a09340408a99071a09340408a9d071a093414f8081078e0f9c2d382a90b560ab402c87d700e201e40fd83c102d20dd41bb888f0a1204bc32f8483087e13120b4c169071a093449480810b12282a0b4c5a70b3a124c30e4071871a09344948081153603e4155829f03ea0f1c2d3859d00e2064c2c4861902d2094444589f312da06545c1425185060a0412886ed126105a60b489308e3b0e9c43c424d92520e342c4824c86af04b4668424d921e08e415582a9049a05fc2ba895306ae08ac1138909124200a456d88df0d121b2c3a982590c761d9a1abc9530b4e1674154829f12620ddc30c83568ddb1f3c17587d086af0d5c30188b88a9b08e41f08b20871b0aac38e829f0a8a15340fa86ed071a16ac2ce842c866f0f4c3a0871b1b421d2c366868d04721d9c545806904b20afc19b83b1096216ec2f38c9a8bc30f4c6d0868d04721d9c545806904b20afc2f08337076212c42dd8c9a8e3b24fc494857519fe243c11c878514be242401980f88a273284289873b0e3a148267fc93f1252227c67f8921121200ac6854cff87a601b4447807d122a012c5c580f91532251c115804308ce24c449b860906fe30ba66cc35704b122360138ad091170a0c140888d05060a041788303111525b61ab835b12d9334e1d381f29417254c505893097f30f3c68c4bb1825a2a72505c35702d128264f2811913190ad652482b5141603dc508469f8d1a1a622dfc0fd17f10ad60878a0883b7009c2df41b1976206c40ed8200848b0ad412245bf823230fc34f80b885b70ce416d42c78bca0b1c2df4a5d8042082232cc4d714b900b601686588683046c4f6416d868205b24bdc03b138d16f64bd89ec808301042de47ed89b21fb2359ca7d0d662c4261cc3a7191a125c2054c1f89fa2cca58cc60116312e46637870d156a2e446d54bd58bf236b25bdcb2b0bd529fe60f876e8e9b29fc5e0422f89ee11c4042815b17aa300466b874d18722f3a032c3d5027e2dec0328013045e1a3a14ac1490eb507260e482948cb308a432c4ccf8bde18aa185c525061616b42e281d298db0ee42aa85ea969b1d745a680748beb17d41a2472f87ae1cba45ecdc70e8d11061f183c087371fe4011839b01921102157c2af054207d2132c3d504c90d361f284ff02b602140b28079117a0d3421f43fd89c60ff2623c085188d303e6368c0e999b08dc6024cbf827a37a265ec3ad10e1327e28d8c779bd631ba559c1491621240627b83e5081116ce1e385b291b7034468948bf866a1d521a6c5a508f20d3426348bd8986131423d834c858f31dc5594295858e0a5217dc30d05f622f23aac35d0eaa2fca176c2ed060e0bfc45f46378c6e240446d88dc99332a64097809898332f0460c83fa9923010c61d8c93013518de3108636990b009c69d41e78442079a639c37f1b31064e0c98d6898bf05d46b1476787c21d9a41dc10b1075227e018889e90e30f144384bd587ca349202dc01700b512ee06384ba818b) (ReplayFast.packedGroup 6 0x271410a83cb0afe24740368c7d0e1a1c2c55a869b0dee36b46d5851b071e108c215888b05362734661802b051a1db426b8433001623244638897016e09ac18488c284db0dfc683857f0e1a1c2c55a8d6b16aa26bc00d89c484d31c8c34e800484bf08c4433425d96e216e40178529052d060608e8b6482fb18242b18aff1b0905e61e48125094905de0bb818102fa05e440241e38b822d020e5c07d176102e630085810172108c2b187470e922a3438983af090d02e62c088b10a3635e427a40b58c7619043fa40058172001405a41c98b1213f415c411f821613c465140df900a037c0e4811f106217b40f18856839311d413481c90396214c23a825d0c1e37f212ec9f30b06277a0e4c1cb10a611d412e825f078a128c2f4860f0c1a0b1442c89f30392215212fc25d0396214c136825f10ae183c2de425f8396214c06f825f0ab6206212ec0df100a047c41885ed04ba215a136c47504d318346fe425d86220c2440c825d1071097e12f87ae83c70c440fc8818839709b430681cb0f5e0ffc2c841cb81be09a43d740df81be072c2a5884081bf072c2d2859f0b46169c1dc8805090a177c42a826d0bd217b4307860d10b220c408f89f30c8220e4138883106f205d4572804d01be078c406427184e21eba136c4751bf9072e0e5885310aa0b141368856858b17a42f6860f0c1a2164418863d023e27ca136c4750bf237f20e5c47504da21640e588310bda37f2136c4750bd237f20f1c1970f5d072e429811f05ae16942cf85a30b4e0ee423a86210bee183c30689f3039319141688838823f0b5c2d2859f0b46169c1dc880505d20bbc17e82f905ea20e442b8819063a072416281cb0bd218340da881110a2216408f825d04da209442981e305a221520f1c63d03c61b0c2d8411f867e2b8a06fc0df023e1abc16d43ff8b4616642d385a50b3e0f141ff862e8caf195c552488b87920fb431b475f804e1d7a443c3c507ca13dc1e08b2b15da0ee23afc26f00a9099e0218c3b07d608dc13383a48cb70f1432d83e50c6d120e10d84828b5f0dd42b042c18b5e0b0233ec3cf0ebe23922e3c76713c90b0616085c70cfa331a430ccc913bd1c261df8c2c8a7304c4384430789f214e217dc30705f511261eb84488fb7009c3ed483f87ca307a169c32705a520ee2948c82902f0f9c623465b878a2d622d9c08b0b650d0e1a1865a8ceb15e467342f785ee19d215cc5d105711f8e0138ba2814309fc050466d8af2355a30ac66d0c2917ae0138d9a87730ee42f5415f82ea057a3edc21f1b651f461bf8d5886c319b41b047cf829a26ba2e2c5c5053516ae27585aa8c6f11c421584290c6d166e2cd8dfa8f83119c0818b3c8f0b055458b472f89b61cba25bccdf0eb1126625b810d093103c652e80f08ec3090c039474d985207cc211851b1b1e12323a1c57b042e153411c800115291cee3a68ac88e670f3c22c8cb907e908ce11984c8866f15ec19b8dac896f296c24c811b1421114e40b845308ae22a224cc4990216043c510449994b62832142c2bb037e0a121becbad096d0b4e24c86630c35036624d837c81770b4c05d80d883930c8c0e446e388e2128a345c68b00a509ae0d0866b04d51abe35786e28ddb316431646cf8ec22fca34fc3050d3e344a338c029112918de5f48b268b570f5447083f887bf0d540888a90865f02144b042a187aa37c2137c0f5021603fc4d782a107be37bc4dc802704de26cc19785f90b0a2b72197c3c9157a26f426b83d10d9d09be13785f90c2626fc2c0873315b509be1b4826f04460cba137c3c9157a0da413789bf0a0e162c39f867084df0f2455e8635155609bc5d586ec84df160439983c9157a26f41b486370c4616ac13787f68e6708740e789b08e13141c67946ed8446353236fcc45176d1b765628c8e8d9f323c55c8c6a87bf04641ef42a182320a841efc0ff13750a8608580ff135e03d46f782a1172a266a150c3c5004e011c03182a1157a36fc4de846107be1b3c4d98c8f0d021b6634686d9001a2a2a367c505011e0da457581a7017a2afc06c42a180c60f1428285f90c26183c4df857715ba26cc047836915d6069c05e80d9163a0a8455f862d08e20f945ac8ac109811a8e06c844a8c5f2d8c6a8461d8baa174c1ce46198b1a0eb464445ad885216b45b78dc28a330f24239847516de0e1c21583bb077e2d8c29a8519003e0e8230bc57f042e301a2d5c8b71142192c45a45a984360a340158dab171202da14bc229035a0a5c56f42cd88c618045dc42af855e0b32129c127046213220f1c1d504a6078a2a7c3a9085221aa039c0831afa054c00e80728767118c1ee83b28a8b0f0c1c3453988e233e20f7c3c30b1a07ba295c4231a05124e10b86d50e821d2c3468b0b1516000464744838422277a235c4d119550a5e14b81d2871b22ec55488f086f716242a7437798421d1a1bac2390b0a1d043a58749066e1c6c36687130ece09643238c6e866b1d0c63e432b9532218454e430387860eb41c5428f8c12322a0d7c1af0b5909ee13d83350d9e0a162db8303051d0326064883e850318246d6407f80fe2a5a100c423156107d604f86a282e70f8438440eb81d624a410083ad078607d402c817307ca24042068409128e023c27e8119084e30fc48c89530d0e2a342764173855a243c1d682a9129a2d0c14289370866)) (q (ReplayFast.packedGroup 6 0xc161f88071079614a45988c5f0a16280c661843301aa034442341c180e209fc01d81c1079e0dfc1f8815f0cda263403883f102be21bc04d8987131e0bd6171872a84ff00ec4ca81c18796070403842798c12157a0e0c1b5079e14a4598842309e20fd4386870f0e2a1a6c38c86b9038205be27883cf07ea1c3458282d50e1e1c6408780d109da05bc18e41c189e22cc4211807f036a279406882db08be27bc11980f5031e359c002416f82de117a032c50f0f5d00ee0388065002a262c01d83db132e0f3c27883f50e1a01243e884610e161a34540823717ee04f4182803912ea018c1f8898d0126261c23a898f01aa086c22b80d10f5e13e44cc403b80e20fc40e082790076261213cc98d00e20f3c27883f50e2a1ae4385837f07e2265c04d80d501a20b6c2198d41131e1eb44c380c50d8107064c2857909e20fc40af805b8136035406887af0f6613e42c8401580ca1214038805b0382005444d870b0d1a0c1401780d504f203441128ce519c226d410d828d038e0a6c40941c1805e00e41e684f1113625d4385868d060a27445f289b0831b082c433848280b701c402d802f00da0fc406a818d01a209e401d81c704be268c14d821b038109e6068802f038e33944ef848305360706146810d0ffe18a43d1418d89e231bc38a86b90e1a2ad401782110daa146c458842301a21ccc21982db031a33944d1418d805e3394499888b13e1016e038802f06fe0fc44cf80d509e200ec0688c6f13a21c2c38a86b900b626c46c880f70de20bd44ed818f13a60d441ad813302ee13e44ee405b89e231bc38986cb0e1a2ad42bc83cd025211dc02d8ce100c2082c2118dad0e6617e421984a313b613e41f6816313ba063403d40158af200e4024837f042208e43ac81e10a9a2adc65a868f0d2a070428e851f036e172455a87d10d9600546d685e71a6a09fc13c42ef81aa0bba1ffc0d110390fbe0ea89e906b2277a177c0d10f5101961ff807107de01944c583cf0af2332c3868ab511fe0a04177447584460b8c65744578ce613d2177c3cf18221c5435c870f0e321c3458284eb021e0344213831d1a3a063c22f84ed05dd105e23183b11b110ffe032898500e20fbc03283f1007626341f8809b09d60f3c1bf886f18d6263c385866d130e0b8c39589970a161df45ec43ef80ca2652145c60919962be438640cd827e33aa05cc0110389019603880cd09d602e403288ff18de1c34385870f0e2a2c1455a868d0e321ae45fb81470502043c14543b987de0f021d7c609005e0f2c614838b0846146c5b082d4872b094c093809915390a2e21380d1063a117c276818f05161d5218ec4eb084e034456586a10009019601c84eb079e01944d8831d13a2094c4e9833b8c1215e4637870d160a2ad416a82010abd02e603880cd09d60f3c1bf866d18de1c3455a833b01720e544d0899b04a6268c140c21b05010e5655a83f1007626cc00d838f89060a044ef40b980e213ac637870d156a0f3c1bf866d042221bc6d5851d0a3e02e419fc99b0036268a05cc07109d631bc3868ab51b56146c45884231b5a17ec2fc80b9079e15e438987531b421c5435c870f0e321a6c582837f0cda035419f801b125e043c59e80d108ca001422f867f0d9d0cfe27589bf136a043c59e80d11a3a08ac2308d4708b2206409e881b07da10bc32e84ca86770f3c1bf866d07e2267c4d8803b13a20c76437801b13a50c462e585cd07250be606a80d1100d033603880cd13b20be401c8579183225144a48049079e0dfc683870d0e162ad4380868d0dee0c1445383971376105c297825313de086c6d58dad0a3e17f438142fd898e2e5c26042f980c60fc404c89e50b0a2a6411589ef03c31d6411c8514819b0fc44ec80cd007626a2066c3cf00e227942c28cbb00e21c3455a82111b56146c45884230a3e147434d8585019a002c0f080d11bf20be2066c4f11162108c38a86b90e161bdc38986cb0e1a1b9c34d894512920f3c1ca843103c2033417cc01b13dd0bd61aa8d7085df0a2c45f42db86aa31020f0c9bb0056236a0eac3551785063611b8586819b08341aa810d051a2a0c671818d0626063c18b81e103aa0cec2f280cc83cb012c28b40e18afe2792038c9c701c20fc44bd8071131215e40e789c1043a079216bc5d30b9e15420f2c99d10fe2702070c1e501c2270a168c57f0ced09ae10b857f1a310796038898881c3161410b8bf880e301c45c2826b133a271c25b89c280e30b4403880e1046204cc26440e181c227120e3c42b0a4e22c2070c071079a0b444e3826b133a00e4024824f005e08945f08ce101ea26bc04f85791a0e30d4386870b047608f455a869b0d4a1aec37387d10d1a073c67889c101c2086c14683131ba607940e34071938e09ac4ce89cb00e2006c4d7846707aa01243e88c3280e30b444e589c50c1215e40e789c1043601c42b142d184d60fc404c42c58e1a2c143e042b9842216ba14bc2150c121d32138c5f5040d09ae5ef826a84db00bc672426b84d62a64114822b005e082c1e989c3138e16141bf826d13962fd44d7804b138a2704146891d00da035464a89cf04e227342348c1484e3222c27c88b11852149c2a385430536233c4168457119909ae4e189c7005e09b44e58ce5138a085463e826b0e1a2dc455a8dab0a360a5a135c9c1005e271c13689cb19ca) (q (ReplayFast.packedGroup 6 0x2ce465242798e1a2c1413c4281998610ec23984a484e7119c0838c60849327f408789c8844305243e7420d88462bba102c35b163d05e60898c3681c30a2418b405b933e08344d1403b8522092455140159a0e08141e4805b00c600540708287007600c41c8870d0e161a0c3468a8117ee08dc09e8027159229c402781ad04422dcc038821f04de155c0bc855516d224cc052830a840b081468340e19a0e038402d8015079e1c3438586830d1a2a0411b826b14e23214105816f196626ca070c3cf040a1cc41fa84e301c10816386868300b600540138a71009e082c0bc86608407135c4d5405b840a342400a805b14e205be10f821713bd016e00a816f14e2005401d8391042e016c4d04179802a009c386870b0d061a340278a8101ea05e20f2c369035a090c170827303ce080c0f683bd174105be5e8801481df2a8c539405b821609bc0778070802b081400a8579007600c40b781e507e214a463d84231a0e1c3c38c84f100b6034462a899680b705d402d416f872207940ba816e84f313446de425d88ce35fa0f2c1e5040b073c01d41e5872201c40f28015040a26120f2c25d007614a401d803118f610a45b88015121224340f2888b132d079600a890d1212341c38586f7079e10cc0f28393130e14b45638d4884bb0dfc00a803b0af2341c3868ab5132a26346c58b55130e03bc4c74205896e26320dcc68316ed05e611b8cb104dd018604f8101016d00ee01d801500c2262a01dc1790722018401d801506fe06e4683870d156a08144ca83b904ba265a102c083002a1d841218987180207944cb41b98722018401d8179002a2614567899704f2265423884fb007200542bc8d07186a19f4386870b046e0ef455a868d0dee2fdc3dc84a7027a10bc26281b913320d24102820b044617fa0dcc52d079213ec486824f01d6162c1b985d9060e263c10d8bbd1b5a146c2fc81b3037109e600a8acf132e0dfc690870d156a09766c5828104b9018647388c100c22b3c01c839100e20f3c13c821f13b6274c53f81ab136109e637c8a7080c305e41c88071118209e416880610106372c4ed42d1872201c413c83b913b109e613c83cf124a267c4ed808309f630741b0803314fe26c213cc99f03ca1d844d8423380321b02107c28d022e00120f2c3cf06fe135c6eb83f482f305e40f28015131907960bc88c113a105e60bc81e5041e0b420f2c1790afe327438586f70e261d4c3868ab5008e0f3c1bf82170c2e07c46d58dad1b4200042f185b5114e0e5c218852f0a421cdc48f867e82f30794119839100760844683870d0e162ad43468dab1b5a1d6428d85f907920054484890d130a05e44cb847109f6222c24e4179802a24344848d070e161bdc1e7843304f231cc1c983b1130e14b42308d7d1a9205e40d980a505ca2d1a0f2c3910076079400a899483cb16141e784e307ea1c3400a837f077207944cb43b9879e138c1fa870b06fe35cc13c41e5956a07945aa825d930e06ac4c74233802a262a030cc27146d017610b85850d15005602e8061005e0f345f2801480c3018412e805c80c301741dc806104662682030c05d002a04a41e68b0700ba01841dccb8b08ad0186119805d002a04a454e83f10132017400a81290992082c017875108ee0f341e783f1072216141fb870d12222ad40e38dad00c217e42148abd16520ee220bc60d094508ce02e8015025211dc03183f1153a0264264820b079a05f425b89df1a0e1c3455a8dad1ba617e45d989e880bb01341c8816f00ba04845f18015009a0e440b7888f082e08cc4d443db82420f6a20bc233009a0e440b78015111e03744cf8d070e1a0cfc55a8280846701341c8816f002a048411983db81122a72119c015096e27444f28d070e1a006c55a838e802b105c119805d009a0e4454f801484670f6c11989b287b70f6c22a4457809a0e4400a445580ba0f341c88071025e259c02e839100e208cc22a8b8b1341115602e839100e204bc264820b007208cc1e6837f1a0e2df438689e7156a2f5455e43db82ea0f6a20bc25d00b90f6e02e8391009a097401d423380ba09741c88233009a0052119c05d171608cc09783cd160e04bc5c5817d079e16141fb870d0d3612dc4cf89a30056027c080828d016e071c211829b116230a42a1887280bb01341c8816f170e01744dd805d07b60f3c4f289d90b0a08a41fb8a990e1601f4346875913510f6e0be802b036a027c1e789e513de1614080828d07ee1c3434d80b70162108c4588c290a4e150c2a3829b08aa233a02ec04d072205bc5c3805c846712dc4cd412d825a08ca055c4eb00e1017602e80ab13650c764ef817d825a2c3202ec04d072205bc25b80ab133601f40e5802f079601741058a9d01ea26d4271858502f902ae1e780aa860b170c45840ab89c602ac3e0427f80fa2d1213cc3cf15a5070630489f282df00ec038816f0382261413c88ff039e263213cc9850af200e461a8239039e287a100c27904020b520e0c3cf00e20fc41e585291662108c0e0827f09d630443868b0505aa23fc0e7809910c109fe01c85791a0e30d4389870b0ea61bdc253856b039e171a0e0c52907962cc421183cf00e20fc44d484eb18221c3458282d50382073c04c41c1879633244d1416f807601c40e0816f04fe13ac2bc8c6f0e16105c4cb416f80e20c140da842702dd) (ReplayFast.packedGroup 6 0x2d320cfc79101931e4c0f8404587a209aa011c2db004e2e9435a4021825a0f2c0188229160e06b40c08a99115e04840c8807d110612b425788ad116600840648a73036201140114181879608a4583819f153102b608e8cad030102a619482fa8013025c05683cb00120ea40f98c2901520cdc09784291402250c49f85070726105c5b74337875230a421181f30a360f2c41d89d713fa08442bd85610e8e2a341c2817d13d909266a583eb0fae0e4c26540a9875207cc28d8c29079620ec01789d71392084426d857b015203540688853092e0922054c3dd0af6272426d850b13fa1e4c3c8846317d50026056809701520f2c2948b3108460cdc09689ed079627d40048bef13f9002623184cf0c12121c38f86f70eda002468243378a520cda1c2c463099e1824243433787962cc4661842313ea27241bf83d708660cdc2dc89ed01aa043439780d1137204a440143379392136c28589fd11ee118c25b40a9815a025c05489f513ae10cc19b89fd1716269c01c87590d221bec453433782fa27b4015842702360a34625871f0e46341434e800f016d02a605680a9012d0c8e0868c808493201c0868ce513d902a650089d70492071c4e484db13ea10cc1eb83cb01aa034425a89b9064602a466183851092212c4238559092a2132054c47702522aec25286130cca27b414d835501510c8e6148cc30af6212a124c9c909b6084428589c901aa092406887af1032015c40240ad812e02b419b899303d60c8a1cdc3a918fe0e6c43c4323842e0c8a223c46302f10cde4c98447015a0ea404b8a01128624fc19b89fd07920e4c2bd83fc866f0cdc7004447815a026c1d4857b0fcd0c8e70089fc85ff15ec3c08bd8815b02b404b8a01132627d4023821704aa27f41e4850714e21a24340874917fa11a44dc8c6705df17e469b4255842e3802056c0970136272405680d504aa142c057c4db015d0956294803118f6330c4fa843301a21eb2056c0971392026c05684d5090a142c12a428182d60bfc3de425581aa02be06887ae815b026c04b80d513fa272406880ad19861eb421989f4815b0cdc04d80d5139203443cf82350f660f2417782550f561ec42ac87b706460c9c3d180af015909564e480d5066e026c2a48547140203443d587b30f3e1ed43ce8235088e095430987ad0f4e0c7c14042ef85de2722275c10d1621132e59483c0896f23d43c78c4888e733bc698445f9bb61bd20d0c0270db9008601081a0866f084410b8a16806b1a2434086cb0ea61a3401a4097812e279a15fc5790fcd025e4ff8015066e025c15f8b8b13f20ea40f581f30a3611ca15fc9ff08be02542c282be88eb0f24308853906d617441c9445f93fe025c19b8015079227e41d48d4b03d631fc5a18393140e16141fe4431846a22921fec539046a285445243378862025c4ff845f07fa0cda239c585129626ac15c89da87fb0ea40f9851b079620ec2c283fd1306291415c8a6687fb07cc28d858507fa1c340be8ab51b0227c222fc33708ab00bc1d487d703e630a463f833d8a460cf2218c43113fe16141d4845508af02543f34455875231fc43c839b08aa265a1cdc031073511561e9845509c6280a22ac5850dbe276a218c33713fd075e38981d70e15025e4f3809713990f7e28d81f2812f27fc04b80990b0a0d9e06a80d10f650d2e04c850b0cb21faa04bc09713fe0d2c03681c7066e352c1f583a9072630a461e842916510d2e4ff809700da0cdc1f583a9185207cc02183a10a6a31fc19ec0db03c50cde00a89f883f7084463b409793ce025c50341d7866e1b2c3a983de812f27fc2c281d703f6025c15fc01513f20a761d487e683f71614036809b002a27e40f58d4b07d630ec1c98c3d03f61f341088217143107a65948c3c83af27fc2c2829d13fe005404d858500da0afc1d48d4b07d6010c63f88790eba0d2c29b80c7172e176c19e81d70a5207a42a9433d836a08443e6823506ce142c31942bf8b0a0f4c0388a6d1a46288a14ec50b0cb210c20ebc58514ae299c50c83d31a4500d610b857b04720f84249874315161d9c3ac875b057e15c40eb8ca1006a0cf414e424b816e092c246439b835a0e6a229c02711b5110e34b81728877333c31585f1078110861f580430c460f4426e870b0842317438382370a5a2b9c63483a48863025c3f544218afa1c4c3a98b6c883f00544f0430188a60c02176c64305da107c32986471205107e176864311ba18fc46c43bf9a96365a160c471110d068600c81a083c717540f14271877e09c2155c64105810916155824487ef11e421043df8af61782185c03106150f3e1e986748773012436c43b1879218da1cbc21307bd09ee15d827a87270ea428c4173809205ca122c2b304890d361b2834c8343107c0648442833b06740d084a2860321dc40c42ff844228b451842e585ca0bfc32686510fe90bfe3ef86490fc10bee18089ec85e7289c4f642e58fe21fbc32587dc81d30bcc17240b58fee02d407487de85e70bec179889c85f71f5417f87d885db190c47e88fb0c82234a05fc2ed017e0bec46282f311a10bb61a882ed017d09e613c8d168693026428586590fc90c5e54c84c902420262175c4eb1add0b963e187c505d61f1a168c13f0b7e015c44041db851a109c06881da84cb29a41328a4e85230524675428989ae0a82143c4d108c6))))) (q (q (q (ReplayFast.packedGroup 6 0x117c0d589ea84b700544c84249802a264458489f8846308c45ef823116ea092427183f10586096c0af89ae8587057c4c4424984620d74161823116ea0f4c17583f10486088c65880f50af2057c124898886bb2dd41f8857902be271456c8988850f1d4c3898c6e8477266c39287c084630a1c1f8835d05d20b541188395099203d42bc84e307a60fe43868b050916138c1e983f90e261d4c6d087150d721c2c346870d0d362c1423a85ab122608ea245c7c1133511d63e089ae86bb0a1c01783cb090a0d745c3813717c10b161fc870d160a2ad410082c486bb0a1c1e983db09c611d42bc83f906ba1c344d1848b133911d608d810f13890d761e983f90e1a1c4c3858715160a1a6c3a9868d0d72368423a892f138a08ee1e98cb701a2109c68e8005031e13b40a382bb06ba1bcc2dd86d7047631c223ac3d307f21c34582860916f10b1612e89ae850f309c162422184420a1a19bc337133d0b1623a898709c60b14637447587e212bc4c2857907a611d4049898919961c345828989021e0a74213858b09da266223ac57908ea06ac4cb42f785ee1bba23ac0490c3e3294006870b18321a344c48ba718e2261c11b8474895f309c4c7811b0c12138c2138b3718dd12b627180470af20f4c60780071945116e22d814107010b560448bb08317020c1218223031509a6087826905a9122e5828ab504010e0e3ae813d17321aa4388438188ce0f4c6378c0f0e1a1c2c1c18381160a21a42458aa70c0a17ec5e6449588c6302223ac123044632c222fc57915b1115e2bc85a08887224443680570fa5105e2bd887504721d2c3668b4883c315ec0f0419f86fe118c0cf43fd88be1dc21fdca9904161d321fac3e917d10eee20d849c876b0a3408b80b086ef18241bb8b548737291c520438d806a2dda0ccc3d5194a118c0cc438584262d4c029436f8c460e321b3c74b16162dda1a5c4e50c021bd43438a8d02322de2128c21704a10d2626c88e8861300d4647430789ba31aa078c47715d204f41718069046e03c217fc479087d0b461e4836f18f50a061e4830684cb047410b826500a509e611c857b04261a3c34a8ab50d96319c184825884cb1a243a488748493009c65140c9813e040453d40979216014a022c43309690026022802f0796002404b80c913c6107c0e383a9185210a412440c9812e011400482ff08aa107a04bc045005e0324004809704ca278c13c8a2f01322fd44228a2a84f3278c13c8149005e226c38a86b919ca13ac4ef427989ae0f44017809907ea2a745fa870b01ea1dac4d742658012279400480c90502011404b826507520d22132c015147601c413c89df00360992140c0c9008a002404b8a5914d628f426a846304f205244f6850b003629440b5828101fa0b443b588890ab6314a194c01b13bd09e62318c9718121c7a064c045001227a404b89e304f20f2c4f284d70a0e04bc5c584c91342082c0248c6f01921c342308ab517aa128a13cc097001201144f18329075230a421182790c120c72194c41f13c50116004898d008a025c17f80091776270a064c57901910116004898d0652011400489e90696141c23a434b85fe025c0048b0913c90cde6378ab90de90ca617f80090652025c17f83d1008a00244f483370c26141c1e48d37002a293c26b876e866f00545848a688653005450d430f843a380217fc00913c50afe1da83bb0a71011600489e9012e01144f182bf013626340b7841f03d60ea43e442bf808a278c4ef801507920bfc50d82bf043620ec50942bf802a286c28382be85ff141c0b7841f057f07ac1d4823509ae228a0d1c507024a054c6be81a3034e0dc455040ad8d061c346374045815a0bfc50f84d108c6277c00a8a1b057e0e6c02242bf802a286c1d48095057d011650982350af2086c02242ff815a277c17f89e4815b28740b789df14d6118c26780ac85ff05bc23184d101590bee3ad84b107710a1e4ce8143133507c60a1845a833f110c3ac40458f1a1e2c6074021850e0ee2004c045005e00242c2809703e2067c010807109be0fec00a87150d72339416d89ea804316141e8812f0992082c00a84d718d61c3455a89fb0a0e05f401089eb038e05f414d812f0992082c43e88cd061e36b20cfc1f10012025c17d801513ee01c426f84630b0a142c0cf42fb812e002402281f1002a135c4fb83d118d61c3455a80150b0a2d540be89ea83e3011401783cb0012161404b81f105f60ea40e38c290852092404c8a9d092e35ea17dc04503e2002404b812f0992082c1d481f30a36135c63b42878ece12c43ad41f18012161417d834b05f607c40228097001205f41d481f30a36135c14381fb05fd0a1e614842303e6146c2c2828701ea13241058c7685ff161451b897f14ca08542d742b9928a0ae44ec42fb88aa01120f8cbfb008906661dc870a808b00240cc8015008a07c44c8429d86ce26220f8c09b0b0a0a720ccc009012e07c400a804503322892022c097008a00220f8c009012e07c42c28015008a2424486899109ae31e41d487130e161d4c17d899507920e4c1fe42fb8e0e00544c8858505f602543bf82fe85f70ea41e8887904d614b466641998752161426b8c790e261f9c4748753012a066443c8ae70a5a08dc5ff426b98fe363457341f18012025c00a81f1008a26420f8c58507520e6c22b41b197b6) (ReplayFast.packedGroup 6 0x2ad44d48875067e03740c04001800203e4096800b921224340ab400181f204b44ca84e3130a003412480f9025a26141ea800d18de1c34385869b0d1a0ee454584670002002c4c381ab165e26220c8c4e3135106060068585047504b61e5800d0b0a09f4096812f157a13242fc820b066a158a096c27d0796003412783f103f604b43c18229160e06040d68a99062e0644138825a850f374c0eb41fb84fa05f40068585075207cc28d81fb09c60ae44d441fb801a07ec10a8c7683f700340fd89d284fb003412783f101320f2c1f483f500da00342c283a903e630a4291829c84c3135c27889cc8283138c27889ca823f0f4c025827d070205043ba40f9875221e46a583eb001a093c1f880f9023e24244cb83d30512002429d8261132a0f241c9854f10d60f042158b2884c321e4296800d0b0a329426887130e161d4c38382611809047e08f845481f321e4296800d049e0fc407c89091922079c11b8995180a138c14340f998fe0fac021802f079603e40f98c2907462fa40f1412d879604b404c8cc8856b026446b42ab90460aac40f42a18a9e10ac08b411f805e1f5c08f429d83c60e7429d87e6851700342c2865518d50a261e9858508420c1a135c47d0781099e6f7868a826b0ad409a879a84c308dc135425b835a0fa41fa8d8309862cac21b830a823f00bc08f41c5838a27aa124c907132a263c10a860906ea36b2120c01b137507960b1875c838b006c4db417187aa05c20c6c4e3048105c61e889aa82d704f41e7414d803626ca008c3a50a7e0e7a006c011083e004400689e503d6004420f8011001a27940b5802f13a206340a68b8b138613c45c8414d802205ac00689e507e2019400889d1001a27940b5802f002a27844d0892d01d606340f389e7029a135c4d98c770252146c12d416b802200544f0800d13ca0f2441d801113a2004400a89e1131a00344f280eb0af21bd434181e70e1a31e44f3411f87520fac1e4838b0712149c2148117875218741c981e880cb0f2c58382291931013e0988d2c80230034008804f00ca2f7c54f802f04be005403889a513d613c463780d50e2a043406886b91a3a063c0a4813f06a20d644fc89b713f604a427c817680cb004403240a3810607941734065839e00544c888c113a9013e00a89f68023013c075800d00ca07ac1d481f30a3630a45ef8011005e097c1188a9f01aa0f2c11281e717c233840b5849b092e028c4cd88451355028e27880d118ee20ac4068857061a05244f84011805e097c54f89c1138a0ea410d8579005e0f2c0f98c290a36108c2b087450d7a07140088be101ea16a2032cbfb17be2e1c4ec89cb13520fc4278806518de27bc38a83950d7226ec09f86f080cb086c5c8404f81d60034124804f022e028c0f5811f07a615e41d48c7f03ce01943fc8de10d8209ba08fc99d09e20cda08bc0a316ea07ac488833709ae055c4d540a3930a0fc45ba82c280cb009c08f8ca2809f03ac0068249022e01942bc83d500c6013c013811f194609846f0826f035a1b0457482e1014605c2027c3e903d6009c1e484710af209842668aed0762127c07a8d09009d047e26b811e84c3009c1ea8ca30542042c10e89c0823f009c08f89cc80cb15e408b80eb13120fc4031809303ce265c26f898901aa0a74068858b00c9045e075826103d60f541e4857904ce0a241458925004e135c0838ca3022e274a145c029043a0a8456d84cd05dd0a260f381eb12a2276c12e8027043a36dc503426783ce07ac2bc8267051205344d842898052087414442679182276a130c1eb131603ac0f38997121a135c0a68987024a041c4c7821b193e096a12ec12504b6149c28380c284b70ea41e4854f10d6370c1c5842b003212020a6c14d08d2135c2bc83d5009231e46078cf50e1509264ca88c1039e2762120c4d7140508c614d842b060908065c4800483fb0a34409415982b2069a083c369020d03ce3fc80f3087907c66e8826683db2bb41d841e787d20ea40c5c61d02af0ea41e483e907622fa41c4886b00320fdc5b740ab95d21b0412080aa82430bbc56d410784461852061c3930792128c24f860d0b5902ae0618170801b02ac0c5800d07a624ac493801513c2041c4d9804b0af204844f38c871386138c0ab4121802a278409081f11385048603e8382820f223c4e184e30af231bc3868b05156a0804194400d934200344d985790b56270c271812118dd003600a89e1001a279c1e983f1062e082c083857913860e5414589de801b118c26889a100920fc46078c6f001a1c343858ab50d1a2e9c4d9801b062e0e3c11489d0831702ac4c683d30af2117c4ef818b03ce09844d941e7835613a44e1418b8af20f4c23589e682af0b1407e845a81db1fe421e847f01d904863868b0504ba0c72083c121079629d40fe8784815708c40558bdf002a264405583f1031626dc12d8107015603ac124857906d2020c49d8243044636e413a82d513aa2a8c0f381ed077a055c03c42d58052087456886010b1627ea124c9eb05ce2754014845683170fc4124818b04b7057c03842499322117c4f540ab802a096c12489a5136e2e1404480ab0af231bc2d5870d00e22c1416a825d13d5096e124801507b602ac03883f1072a0cec4f542498492096c00a89b704c3119c08384ac84930f4c12d824904c201c2124c249002a)) (q (ReplayFast.packedGroup 6 0x2a645fa8133041607ec096835504720f842bd80cd0321051e068832281af00bc12f81fb038e05d411280d505360a22069c12902ea034408687fd0886356c06b406786aa08e41f0857b042a078412c8ceb0d8e1b143648149027e051c0a28ab50dce1a3438d87190ace019c3b38da10ae2180c2fe8625006e1ddc3bc86e10e7a1c5c16f85330b26165421a85bb01a6117422c82bd02f60c4a07dc355027e03ec5a5875a851303c410d81fd81a207f211fc23f13290a1e28d8302847f01c45ad823e84fb10ec3f44269827a335a11fc07100da05d411f8091130a0f844c6898b042215ec11c826907c60eac5b388711332265c1ad829084d308e42bd821113222ed41d6835b10e209a42c48998847f26141e2823f04fa0f8c2c683ab1646265c4cc85770c4605d406a80d10876217a140c58f1a5109f611f858d04d305d406a8991132e10cc0a484db01a209a42bb89990a0620345ed884684d3212c5ed880e847f163406cc3ad00bd03262c4850311ed02a6574823f0cf101b600589cb001609a40b8808b00da2a6c0548a3f146e258c04583c7075a00bc54e830316be2ec42d98523175e036c06c8a41148a15ec0f1828d04f2290c21988c9119616241cd40a981162a6c04583ad005e2ec42d98c430192022c1d6802f16be108c54e80f5188616cc5d880a9140509e61f18d110a760e72054c02b13de26ec146809f015103265318a6714ca0324526406d801609a4036817084d3002c4ca41b7955223e2005c00b131206dc0a083ab07c6071c61484291232045a0dbc989036e2674138814104d2035402f805907ca0f3423883c109ee2bb461481f3085215045b7844b0bde1d940638cd684d3270c4e38269139909c61d6814084cf030c66184110a82112a0dbc989028204be2c6808d075a1044061cc29092e2a72044c58916460afc218400b80162c6c04a81b7037a2dac044812d047215ec134818d0752030c283816b0b220dba061c3a90476080c061816b0b220d22061c12f038e030a0dbc23b036e079c0c641b7879a04bc55e85f916d60224096857b047213ec024837f00721d6465a868f0d2a1a443108ab50d961bec3dc842f098a05540c8809f15e207ec2dc80f10056084433d8567036e095a005c07104ce26140478505078a2634005899704d226441f183ab1646266431184d9087623b2134cda70eb1002e1f28471131a1414134800b132109a62bd823900721eec3ac426784ce32f44c28997131a14141d68b1d082226442c4877113321bf431187530ecd099e28286188153018435385d680030004054426180020bca12dc0010681092e0008d428493000449e423b800224fa101c001128507ee00089ec83e300044b741eb800225ca0f2c001141d075e0008a6e837b00044ff4199800229620c8c0011371063600089f482e300044fe416b800228020a0c001139104b600089e2823f00044a040f980022982078c00113ad02b60008a1c812b00044d340718002264a036c08b170901961e283e3005e30e454e405d884e382202dc28d08ce027c1254051827e367200dc10b15650056213828d01a209a2008c12b01e100061e98000801b253c4d5894b07190006008800d0002005410b801b126a24e44d2803514e1006e03283f100020134006824f0022025402d82170b0a01b41e4805d09de002402c8591075207ac1018743092608e40ef851b05ae21ac1c583930856009429c805115b608d414d86890b6a1f0c3a486cb0ea606f400d405d80b6133400680010b0a0172036c00d042e06340c883e90e86124c11c81df0a3601b437a805100a61bfc01284e304f2276457089ee80db003411c86810d061a341dc875b08c205aa032c05b099a0034000858504c2050402ec06501ea0172032c3c9042e1b8c2fc8b1480bb0174000401187a6016c0068001002a085c2c280650022135c27184ef13f227dc4fd8acd050203146be82668023016c0328001001a093c1f8804307d6352c036818d09de00241e480590b2200441c985390ff235f46f7805c80db003400083eb00ca013412783f102b6324411b805d16ee09bc341847d079d0196266801504c2019427889c680cb0fb40368001009a003412783f10136352c3ae81f103ca12fc21b805d01ea29241e48b7b1879017602e800c80b700340008217015a29c200dc00d002a085c2c282570a263012000c001002a26441e58015126a00342c2801b13ee016c266806500e22e2c09789a50992082c1ba85630bf21b8c26b89f880cb13c402dc015003627dc1e9802f126a0034635870d0e2a2ad435c8ce513d608546e981d7134a2e2c16d89c68037138c00a83d312720034635828b0e1a1c2c4f586a502fa006c4e389b701fa047a000c0f90002016c4cb8985001a05c42c28c790e261c2c3a9802080b704b4006824f07e2016c2668261025e13bc00480590b220ea40e381f30a82030c2ea82b7054e1a8a02dc05b005e04b40b8800d18d61c4c385875319ca0194010c68d004101963868ab5001a252c4f88215050d016e096800d0b0a26ac63c84d70e1a1c5455a86b9005e2444487800d049e0fc40328ce51346016c6e982db135a26740e38507025e030a096c18d02e2003412783f118d61c4c38587530d1a04b40c0819914060bec2e34199801a1614145819913e106060be82b4825b00340b88c6b0e1a) (q (ReplayFast.packedGroup 6 0x13404480630126063437a821d00722efc3408685012e064434686f70d3a052405481bd03f6035406887db041e05ac5f384f90f5d09761d383c3191a0cf41c5411f82aa0134031811e8493206441085110cc620720e0c4850276126430d8807101215dc0e04245848a210c42984030f6509162ba8da3080210143d7417d821e03441f0804902fa2fb44cc84fd132d086660189f281af018c06b817083870f945f4417f81fa04fc6ff8d5c82ab073c0aa817f173e02244c4810f01a2109c4c5802b07c201240be8999107e265c5f68b3500262f5a0bfc155011203c4038814101a2139c0bf801503f505fe0a08063072a07d40c8417d821e15dc30084ed0e4e1c8c3a4869d1b92157c0e1800482ab018c11f80d7173e05c2083c41d16690226031817501120134036848502fa0f1c0458155005e2ec454e8a99188603d410583ad060630a428d8527084610b420d817f120a0f84024821917da0dfc08342258a0a0f14204420d884e083210cc9f10c1215943a38a8d091e1234272846714a507b610b85ea82fb07b40318175011201340368155037a118c267817d0af60f8402483770e0a108c1bf8c29075206320aac08903fa0552106c8750c1222f20aac20d011205540bec17d03f5055603181750112013403688750e821d1c346871b151a1d9c310815507d21d640c641558c12109c08d805d091a13342308467098e05540c8420d811207b40fec3ad0b6507b60448b87025902260ba8063011105fe1d58278814705fc05141e7854609120f0c47103d902260448b5b001505a63b1862b0be21272044c0890192047e0e7800a8113002c5ad8070806b15ec2138463099e0dda005c00b006a022408f816913950756688840b02e71624286416982d20c3c4e6416994aa2a3c52b40898016022401a811f138220fc4e58029173a273a08fc989006b047c044800b02e605a40ea81e1006a2a3c0a34035976e252c4a7803483c3276c54789d883ab0224005811f02e605a40e3c9e7151e27920b4c23f1316263411c819f07c606ac4cb8999042215ec0b4419f932e067c4c841ab8a122cca0b9c0890786047c00584ff07ca0eb441f840902e606ac0948021805215d41d683e1038e08e45db86890d021d4c3468a8b0eb200cc0108d930741071e0148b9d13d104a64e88129004a0a1c24941ab82e60f9427f883f13160f844c6899904222e3c3a0868d0e360ee43ad876708c2305a0b9c23f13b2051e014813393ca25244a28308823f047c044800b0265041e4fd810713f104ce1e1808f028e16341d68d11049a36bc644813302e505ee2bb85ea8267109c1878133140d05ce02489db13aa277408c846316322ff438f4147811e16341d68daf1bca2812083c1071b81047e044823f011e01241e1858d075a34446448db51b5e133408f41338aee180447184bd11dd047e4c889971332109c1bf86010765041e56a82cc814337b40c840898282002c0388089004e05c461f86850d3a109c697812d023e0c22044c071004e002c07880a100c2088c10e8e0116fe02245858107025f06f40d58190820f119c3c4817281132dfc3408e0100920ea40c681bd17fa06ac233819080c3109c08c81fb0112086414686890d0a3804375869d00c202dc0c8809d037a11f43048155084a0c52050c00b02e10226130889303f500864f08939126a0c22008cc8f0d121a043a980208017002c0138107014204a400889c31236245c18440118a0a0f141f0821d0dea1a2434087530d1a1bdc0108929125a0224098865b13ce1cd44d98c2b002210a463640218d1a0f843b380210eb61884134800c811314141d683e113be1f6c4f4883f166602244f383e313c231d42198a810ad20e62083c0a100160326013811f04920c2409640a18016032405040eb843219c434486850d7e1a7405cc20f0a5602e2064c58d075a037c4e0858d075a017c06f89cd07c2087439a89af0dea1a2434087490d1a032400880a90d820ef44e3801d1b89032637b868d139a0eb41f08049138a37843ed89cf0a062ccc1f189c70072025c2198bfd15020e642558bbd0ad2146c0648cc30a89037e2828c888143002c12780eb01e205040978107014102e605c80de820f087410181bd020e1cd412e8190825f079c050c3c9014206341fe81bc820f087410181bd02d61cd43ed8191020e07ea050c21d0dea1a2434086850e921a740c686f70d1a13ec23884a9090a0f84024837f00722ff425383111502378c2978bbd0ac6147c2fc85e301422af424e80f5041904a64e88923123e0c2207dc3c50501037e01483b481af01b4066823e81a72c8c4f440cd82ea00bc06680d501ae1d440948ce10416034c09783ad185210a40178303038e0f8467282c1053603ec11c814713e215ec0a484db126633ac5b780d103aa140c06f40fb828e277a069c02f01ae04bc1d68c290852034467081290ea205d406a8ce5058227444e9823906aa082c0948175021a034c40081f9068e354a06bc17501aa035c09783ad185200bc1818523038e10a4211802f079a339407d89d3126226d44998b6316520344015869f088227aa07dc02f19ca0a6c214813301f5015e02b81fc826700bc672814700ae120c0fe40fb879a274406880fb12d225ac0f08b631652110452540d7875a30a4017830300ca21c413340cd805e05d406b8099153a) (ReplayFast.packedGroup 6 0x2762067c0cf0781035e2bb8352819f1c2406784c08127093c0ba84850c360de41f78b5d0125019e0338aaf167d033e23d8c58819b2ec44ef40cb8f2e1d8c3ca40c98aee188c03040b1806202c205bc05314f2319a059c3e3074e062a052c415083202ca051c57716d902862f1846f0c15018631887f306a21d8c1af82e4806f02540b8803717be00dc0af8037028237340388203037a028c700821d01e100de0b8812d00c215ec05080d50282034401b822b09ce02dc10880f101aa028411580b7099200bc0d680a50a52216c0e9855d064a217205bc819103a0924288850b0cd6197433384a90556205201bc09b016e0bd401b40b7813604d201bc09b006d028609681fb005a0502030c17100c202840e58070814301840ba812d042e38040de815b025e085c5bf86850d3a1a0453e86890d96380408c857b06da009c5688427008e119c04f844f17322ff405980b7067206340678ae7029e08dc358825704b21b4c142406180c202840b840ad820a039c07282f1027a2e041c240a18192028413f80ac814307ec30488750e8e2a34038888f084e046c05040c9825a09940fd40b18a520742030c06102e207ec038888f04b603c40c8802b8c1200aa030c171009a0984013844d03f60154344874910ea018407c40ab8452029406a83fe814b2bdc2948d76813321d4304835501321d1c0ef86e901c22bf204cc57b10ea0d54589409784222e4c276409396a227ca044c1fb0906085407c406b842a3362033c3790c3621ea031cb291a29016e1e38356805700ac213805a801315d42c18008807305dc3fd88630196061401c402d822a139c06884270059012627984e7140900e640688850306219201bc50b0f5e136c27381d6806713dc2388b2d19ad00b61aa872080372b542764011955a014a006c48509ce04ec0c483191735002e044801b001a018c008806d009a002a008c011011200345ad814080230224006801b138608e40a08919002212141f0804913820844017802d138e0dfc1d683031852146c29180db0daa2fac0f1874108c2118c346871b139a01ac3b383e517a500b60178cd307c60e9c12e851b073a1b5429687410e3634ca008c08900360034031800b80162d6c0f2819903d607c41c6400d81120354008802d001a00bc0318b5b075a0c0c0668c290a3617042168423083600cc4ec857b00ce00ac06889ef006e27dc34f8240806f0f8c1ce853b108500ce0068011075a30a401783030b82018c5ad80cd085a106c211851b005a00cc27380d103ea043c11c83e10af6019c0e280390eb232d434786950d261724582869b1a1e1d4c35b848f000a08446998189031e14c40a2827a806708e41f083e3073a0e7c296803315161a543a98d32805b0034068802f00360f840318b5b075a0c0c06689d11852146c4f2842309ce02940bf814c8023032411c800d009a006c0448063013203540688a990f4207e40168181012e035a006c0ab003602240318091001a004411f8b5b075a04a443881468023003404480d50036018c04880ab09ce004406884270ef61ebc0be802196b6262a008c3e50786006c5ad83ad107e04a4010840c801b006c031803701562d6c006823f025200a40088132801b02ac1d6801b00c602240488037090a024c0cf80630162003201bc01b0112018c04880ab16b6006c044898d124e24ac4e880d50dea0874068810b006e1e7c3cd89b3046a0c9c190831f063204ac3db87a30f4e1e944f2860106660bda055c01b0155032600d812c8163044c2738149052a1ca405886930d6e1112058c3e1029211cc14a40ab819201c2054c3e504d502964ef84830c12046c14682010ac902762bd8244812f105c0fd409387860f8c0ea406989ce0354068824480bb04ac360805d014a0b0202ec0ab0cf101461d383e30542151201ec0d109b6091200dc1cf02aa047c00d805d0126055408f86f50d0e1adc342869d0d0212541a580291792139c089858d009a0224028803d01a2076c6318b2f031201a44f8403d81aa139c41f847d01a22cbc0c4803d03810146028883f137d024e0898c3f084e2a3c34389db151a20fc27689dc8037006c02e83ad0786055408f89d90dea1a1c35b86850d3a1a2435f821d0b1a022408580d501a202e44f78223103a15dc502883f1566280a02ec01b01e205c40aa811f00523094340868d07c229f43b481910d0e2a3435b86850d3a044c24a805d037901a604e8461197d017623e84e701a20174597818903f600f604e8cbe8037024c034801b075616341f18b2300be055408f808901aa00f437a811f0292055434386b702162c4201eca07043a03443ed8577007a27c2028c6f50d0e1adc028826f156501464de80d100a1006e0aa811f0b1a036405886f5078a0eb434086870d1a1adc04b801b13f1025e01c80a91782025a058c0d900521bd4340868d016205246048bf708d226da058c9f9177e26f204bc9f101a203aa034c0930b1a0f1408f8155011201a41d583e300be03ec21d89db13ba03540688e0280d316344ea8039075a1cec02f89da806f042c1f086810d1a32dc34386b70d0a1a7453e8029027e027c6098b8d00d2061c0718df9016200dc236823d05760b62049c155023e03c4044809707920134031809301aa034410e83a901d61e7c11181fa812f055408f810b02aa0f8408f80f10052)))) (q (q (ReplayFast.packedGroup 6 0xeb441f8589009a00e4206406580ca26f201cc07f0276021c4d98987004e02644de8175191e085c34386b701aa136c0688a8f016e2c4441a818f137626d409e814b137e0d4430985030072215c40c8321063220ac41885b7058d02a654789bb01a2136c0ba80d500fe1ebc28189bf106a06e435a4065815226cc4da835500fe04ec04080d109b60f9c0ba80d5153a04dc03281b1136e10cc42388370a060de2054c07f0276020446b409b86fe0f5c5f6409984de03dc4c34097828602d2022c9e707ba26cc02289e0812705d408582f8811b0f9c66e4069811a09c404580970282272c0348989078e03e462883e702e61032046c08b012e050407c83e7078a0234049840f0b1205040458097078a03e41f389cd139e10ec3f640938116025c4e681410802140c06489ce811b05041e2808b139a03e41f38c510a0609f44e7408b828203e40458081131201a44e580871386247448c888b0cb62f3c07a814681170504045898900d232f44e5408b953a235c07c814100f204dc65e814080f30f1c1f381630e5602a40ff807880d301a40a080f907ce247448c808b139e02342bb834b02ca094456c89c1138627140f3858d045a091a034c14101f2021c4e18217012603e40a08087138601a412889ce811701a40454097828203e40408989012e022c4e54097828203e41f38097139e140c5994097828203e404389c3010226244e683dd0c4605041e182170af603e41f3891d12322d6c1d689c10dea1a243a487530ac215b428d852d070e06cc215842916c607a2045c08b1386085c049ce01139902364e6808b1386085c23183dd090a011c31a86010c46134c617850d0195022e0a081ef01f101a641f814080cf2eb4259404d87ce020462b402b812a004e1d683df0056013403383ad0422004c36a8747151a043c6148423012e2d3c071883f01c9019e5cf800a809b00ac009804d00ce15ec015817500d2004a033c48502ea019c5ad812e80cf0234129832a809b01345ad8b9f025d01360268b5b02090136009802b0af6093c0ba8485022a18241aa821515ae0264070883f0126186c033402b805600bc62180f88057004c015804d090a02c4045809b1762022c5c289de816303ac046832a8137004c084860908ce022c036ca99041600bc1d68303015630a428d85750846377c04d404d973e04fa015c01316b601342bd806d023e04ec0098103005502ae1d6874c80db04d4082810908ce0eb414b404d80b603e2009c01316b603ea009cb9f009a01b40ba806b001600bc181857b0a36035400980e301ae339408f401381a2140c2c4883f10a6136c072400f8026003c5ec409b96c2121a00dc01b1b9101fe04a814d00af04b402b816b00fe01c410b80ab00a61a1c35b8b3a80af05d405580d501a2015c0fd80370c2604b403f8071042e05d404d83c90f36014c09586810d0a064453e869d004e092c689847109f21dca055c07f021601c203fc03700ae09b40fd405780ae03c401b83c9012a02ac03f815e8157015c07880370792306c096857b042a015c0788175015605d406a80d1025a15ec1aa805701e20ba4038809b072e1e9c0ef86d10161015e01b814f025a15ec068811102920a340ba821b036a0ba406a8231021a015c3ff414982ea02540a78111005e04b41aa8203047606d41748bf501a203541188191051a0524413882d0d320de4335866914fa20ac417824b08a2222c414411182ea053c0968355043606d41748071013608d4088802900aa1f1c34482af0e921b543df81bf01a20a4a0a7c095029b2f7c0af414981a21ab20a3c5f900e902b653e84691b22004c056414589e6160c102400b8016268209fc00b145504ee005899a826b002c514413380162692097c00b146504a600589a8823f002c4d14105801628d207dc00b133d03e6005899c81d7002c51740e780162612072c00b1355038e00589ac81c3002c51c40db8016243a04ac00b012903660058964816f084c26d8022816b1acc2f9401589ce0052053c62307ba13841f940778222224a01bc00b006d01d610b80b680d7002c03589e5135207bc0b8406b8af6002c0b88077132a0f1c4d4808107ce0364127802f153a2a6405383ad06061b1c628840d0a8201d4169858900d6281411b8079032a0d3c67680b4814f002c0b889a9010229dc55a83c707ce0eb4181840d0a3616242b38a050456180c4f7406b801626a403b899502e2005c0408a77078e0f9c1d6840d0b122814115806b13dd01d600589a902e20f9c03b8995010201d4209802f153a2a641d68b5f014e07da03bc00b02e226a406c80e113b21bd401486890d0e2b6c3a486cb0ea61adc36a851b075a0c0c2a2801700ee31fc07184bb15ce08dc06d825881c7002c0b883ad078626a41f38cd51666272c502810b0092081203bc00b01c2276437a86890e92036436a851b02e20c0c00b86870d6e26a41f380e500ee038c0428b33139628140858b3a81cb002c07089d90dea1a244d4817107ce1d241e18681008e27dc5fe846116560f641d680d90daa146c3a986cb00522b6c11b81dd04b2095c2b9863b03be0dec50240e3801613344d4817107ce01ec653813d1982272a070cb5b02e1036e0058351135205c41d588790a6e14b463f85f9128e2ffc2b78a030c7610e40e48a0481b3002c0b889a90416085c1088995161e) (q (ReplayFast.packedGroup 6 0x64211817904e611840dd8038801b0004045807f07ca0054009840900be1334035811319d21a2434387490d6e37244f4857b0daa146c18185450032009421180d502f209cc068809308c200e4006881c80570a9415882b30dda0bf200bc001011620fc03f4015802e00540f78036802b005c121801500d201fc2c68030802b00c400b808300e630ec2c68191031a00540de83d706fe11a40098071008e00fc0b580170106188c5fe87d10e821cb40b081fb02620da425c813d034e1334015403f8b1600c600b8015006201fc0de8069010600fc0d183730322090c03f80690106004c0388c3b04ea0634105837f0fc500fe018816b002601c403f80690792005c0418047002a06f41ee86230aee00fc0c683eb1876303421d823703221e643a780a2807f00c40b58015037a0f7400b807f00d2020c0098071008e08ec101837f007e0d840c884691b221b6c3a0875302c2028c0fd823702620da405e815904ed00fe1bf803102d615dc00a81bd0c460f7403f8069002601c40238017099a10cc033846108d20644092815300e6054407681b6806706fc4ed403183de005a016c00717b100ae2198066802f0054072801301ce036c04a858d002e00b4015812901be01a45ad80fb043a00a408580550d0229f42f9805d007100be034801301ce011c01c822108d20df2016c3ad012900ae00980e7012a00540728b5b061e03ea00bc01501ca004c073811f002e03ec014802b0252118c08e84cf051d00ae04a858d005601a41d680de805702541e2801701f6004c073811f043e01dc34486850d7e1a741d680d10171005e5ad8094802b0004045807f107e0054000808b00fe038c2bb8017025213dc06a84f301a216344294017802a038c00980e70002022c00b821d01f6007e5ad807e802f004c0bd80e6802b000404c808a802700ac5ef801700d600ac017803718b603d40408013003e279c231801500d20334304806c802b004c00f89e7002e01ac015803701022a64105802f18b6135401689b3024e00541d683ae805b005c0358013003e279c26a83dd005600dc0178c5b01ea03740a187750e3e2d3c2118c8d0089007e009801700d600ac01b80810002022c03c80390096119c00f871f17fa11544f0401f8002022c00b806b005600dc04084e700f200e42138d5c802f00ac5c5806900fe020400f401597be277a009c02b0026093c040807d002d004e016801316d600da009c02d00020054009888f1536016c4ed89b113a611a4080820d16d601aa016c06900fe2a6c01888d700d200544ec802d13a500c6034807f0026007e1d68030802b00ac00f801500630f345c580c300d2314403f401f805600541278b8b075a005e02b8068802b01ac46b8015003e084400b8069006e0f1c54e80f503260eb461481f30846146c00d86d517e2086200ac017002a01a200fc013006d005e01b83c7002e00c400f88d5023d007e000888f1a8e0f9c1088033136a040c00f89f30b0618040554033878e2352018c017006e0f1c46a89ee802f00dc00b806a803f162467d4017802600044478d4702360832000c0170002007c0fe80e6803f005c0188001001615ec10b801f0bd620fc0714031802e0f0c018401f803e20fc00b401f802e000427f806b078a070c00f829f0552167402c80d90bba18b412682ed032e335a00fc4ff078a0f9423880cf03862bb432d81310166007c21f8033056218b201dc7db01cd00c6047858d0499007e2cd83ba802f0254000c01700020d3200bc01700020fb401b847109f62b3461e83c90bde18b41588167008610fc3b2849d009e166a00bc263006d000600f823b002e056c2808d8307da007c018803708e22bcc0ae8dcd007608d40448001059600fc2e28300807f03041648756800300fc00b801f07da056c01b8af31b9a00ec044823503f611c40ae850115f600045398d7d003a324c0ff8c3c800300dc00080e8807f007c1f6815b006e11c40ae850115f6360c1b883430eae05941e4819c8003000405f819b0cae126c180403b82b6007c01b8031002e04c4309836b11d6069414c8ac106620cb40fc8ae68063007c0ad8501181600da00fc5010b120f0c197401782b614046c183ed007600c41b280850082059431c81a906c6069c17f815d010a307400f8017003a30040b2822f03b202ec54d82c9039a07e4113872b027100c601d806f02b614046c183ed006200dc57d8b710c4e00fc3eb81e0807f106c0628765055a00fc0d7406f806e0f2460d403b82b61404605803b183a021401b403b8a02056c1f684c3076e1314054801f08f211ec5618c0b189a360c01d80ef041100ee01f801f002e01bc0588207068a0a0c292803a8163089c01b832f0cbe04e40d340a9802e01f444c408781c6188c07240658a363192026c00b0aea01fc1e1804d01ca0f94438840b025213f423380fd01c6193c30083fb01cd013603f87390026039a01cc07f02760194040803900fe04ec0328081130e09bc02689bf010e26cc1ad8175015226ec27b80d5042e13cc0688819107233b440240a980fe04ec0328081130e021c4d9804d0c9e26fa032c04d137e05d405889b306b601944dd864f0c02261c54c8a9d19da05d406a813701a20c9c41e406580ca32f403f4065816226cc4de8065130e09bc05440b1827602660f7807e809b01fc1e1813b07ce) (ReplayFast.packedGroup 6 0x2f7436a400f800e006a006c0150002071a004c007001a01ac007800113e20024700400f801201ac7008001002a09944f3400d80d6000400a8013132e263401a898e801300540b74007800e001400a80130012263410880208013001400a8217043a00fa003c005078a0f9c001800716ae01a4004810b001e00341b6400f800a00542bd8577075a034a004c007002a004c4c6857b0002004c4cb800516ae01a406a803c800f001c0098987002a26340008997000a000c2bd83dd00121aac35287490ea61cb40078c65074e1c7428d8c7f011a14b429e8567085e01a42b8856d0bf2359405382370c4213344cc8ae70cde031c0b6400f802600044cb8991001e1124034400f972a0012004c013130e00044cb80050be6007a003c005078a011c3af86890d021d240078011002e00240034017800a000c00a89b317fa1b5403289b6802300141e28003002a118423489b30072319c03485f90a0a1272007c0050006000400a89e70daa003628d83ad070d001e002809f14fa011c1f380031752001c09e8bcb00d214140428b0105a1002604f875f0d0229f43448749008e001423080071796007a003c0050006000400a89e717fa1b5403289f8800b00dc00a80950792004c038812d042e01fc0348001001206f40018005185606443f180ff0ebe0dfc340818d111a17e425080ad03f500160028191002a00dc03f80690a0e16440098071025a085c0008009037a02543f180ff06fe1e1c654818c800b00040de803700fe01a4283816b0c4600542c880950792004c038812d042e002400184771a92049439f84a50fb622cc18d81fa8007000400a800700060034007839106fe001404a807f037a00240348217198610cc1e480270fc606446a4873f0242141c2c88df502d500161d68003001e00340238485000e108c000801101ca023410b857b004e01a408580d1059e2b6c1b686810d0a1a1c2da851b17fa1a7435b8607014a236c002883513b60a340504011800e15ec0068007042e000c1e2800f06fe00440348505011a009c3f18121027500460068007042e004428d81a08023001c00682170002003c1c8800319860f1400a80130c0e0e2c00c8025191e1a046398039002208d426d8433115a22ac20387ca80231b04001400f801a000c0038001002e27e410b800f00d2136c08580d10046025c00889eb164a00e2007c017031a003c0994017802e000c04a842908560fac11d8116802f005c03483a7001a001c001808d042e0f8c112857501b62ddc34487490ac2146c028401787c6003400384230002005c07280430af6085c1d38c7f083610f4063810b16ee034403d836d0d0a08dc34e8a9316b600cc002401780060f141f183a70c3a10a42158007001a108c0008217005231fc5a18b291a2a005a014c003085210ac00680db0e72018c01c400d801a01a4009807101ce003e5ca8002801b0004009899709b605d41ee800300e20f1407383e7121210a406880d5001a26441d38c7f085e10f425a82a50566261c1df84771a2a07fc079400d8006004c03883c501ce0f9c0008997072210cc66188470a06266421d8623109d000e009800d084601ac01480690002265c26a8463021e122438f8723001e1a745978003005900a6009800d0002265c1ee806b08c6001c2bd803701ce108c04284cf06ee263c014898702460072014c0010026265c267846301ce012c081848901361c7c0148990801b003400dc06b022601a413780f5006e006c330801d902e054c00e8cda801b001c015857b042e01ac03480530d121d242b08687151a00dc0008423088e2b644f8894f129601d430285fb0c9e003427381791846351c232803113b614742cb858905c61b9406a82dd01a220ca018cb5b006d00ae003821700d600dc211802700aa1a1c5468b35042e15ec56886010002039450383e70355006e009811901cd001e2118001002a279c1ee801b00d600540098a09000d00a638383a71989001e0098015131a011c00089e717da001c083401b802a002c096801b003f2e54034401b802a04b41e2800b07ce004c4c6800113ce05d4068810b01aa006c28184970876202c4f4401b82ea03540098015131a042c068800113ce136c214842b025a002c1f38929125a201424881e8802f09bc01c80530d0a1a74229400d8002281c2238a0480030004045807f16b6004c00a800d131a262c1088001011601fc00d899509ee2424486801713320d6c06a80d109e620e440c8ced0cb5006e000808b00fe139c0068013002a263406a80d1013900360068217002a0004045821d003e2742006c001011601fc1d68001011601fc41f8001011601fc00a8013001a002c04880e310e2193c094400d8002022c03f83c30002022c03f800d0aea00a4015803100d6044c300801b15a2108c0128b5e80630004045807f002a00c437a803f96b62742018c001011601fc27b80150d121a143a4869d0ac605842fc89df179e367c2118453007100ae000808b00fe01642ba83e50c9e01ac27b8471019e00ac5bb86890d0e1d2436586b70ac617e45e786e30eca03d402181448053003400a89e900520d9c000808b00fe0f94006805908e213dc01580cf002a27a463385f9179e1d944aa815680530004045801513d201fc2ba804900d633a456c868913e61d245ad86d513ba146c01483030a8a))) (q (ReplayFast.packedGroup 3 0x8cc09d4011800e00540058583002607b4073400f8002001c07283dd010e038c00980e7002a002c10b8047001e004409484630c02032c6174011801e000400380e507ba021c00283c3001a047c00a800b01c6160c00980e7042e011c00181690f2e30c40958131005d003e000800701ca1364071400d800e038c003801300750026003801301ce0004072801504aa002a003c00f01ea004c003800d132a0024002810f020601a400e8986801f004c0068007132a003c5ad8004801f004c00a898d0002265c0028003131608441d685450a361b546fb8746801b001c006800f042e00141e18003075a15141c4851b004a) (q (ReplayFast.packedGroup 2 0x4c0018069012203540574003800a00340048503078a000c6158013000e039c00a800b042e1d7c34487490d020004072813b08d2011c00280030daa2ff428d8c6502650026003800902510036003800d023e005400580e30b06004c002800300020f0c043800f002204a4282806901220184200804d0712) (ReplayFast.packedGroup 0 0x1400680090a060054003800101ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20698 : (runProg 6 (evenMask 217) (s20698,get4 s20698 0) p20698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h4 h8 h10 h36 h38 h44 h54 h55 h68 h74 h85 h98 h108 h116 h119
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4910,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6862 u4 4) u68 68),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2054,(R u54 Z3172 54)⟩,⟨⟨Z383,Z5215,Z383,Z383⟩,(R u121 (R u91 Z1284 91) 121),(R u101 Z2322 101),Z3372⟩,⟨⟨(R u10 Z677 10),Z5869,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1512,Z2471,Z3661⟩,⟨⟨Z787,Z6462,Z787,Z787⟩,(R u37 (R u1 Z1677 1) 37),(R u54 Z2873 54),(R Z4035 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4964,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1122 85),Z6986,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2112 u97 97),Z3211⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5463,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u91 Z1379 91),Z2378,Z3420⟩,⟨⟨Z699,(R (R Z5974 u4 4) u68 68),Z699,Z699⟩,Z1543,(R (R Z2565 u34 34) u52 52),Z3743⟩,⟨⟨Z823,(R (R Z6736 u4 4) u68 68),Z823,Z823⟩,(R Z1814 u97 97),(R u121 Z2936 121),(R Z4737 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5014 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1176 85),Z7122,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2221 u108 108),Z3271⟩,⟨⟨(R u91 Z548 91),Z5599,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1401 27),Z2429,Z3510⟩,⟨⟨Z727,(R (R Z5999 u4 4) u68 68),Z727,Z727⟩,(R u91 Z1585 91),(R u116 Z2684 116),Z3810⟩,⟨⟨Z899,(R (R Z6779 u4 4) u68 68),Z899,Z899⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2980 121),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5060,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1233,Z7504,Z1233,Z1233⟩,Z2276,Z3303⟩,⟨⟨Z634,Z5751,Z634,Z634⟩,(R u85 Z1475 85),Z2445,Z3591⟩,⟨⟨Z764,Z6114,Z764,Z764⟩,Z1640,(R u54 (R (R Z2776 u38 38) u53 53) 54),Z3858⟩,⟨⟨Z1000,(R (R Z6820 u4 4) u68 68),Z1000,Z1000⟩,(R u55 (R u37 Z1974 37) 55),(R u57 Z3106 57),(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4919,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6917,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2058,(R u54 Z3178 54)⟩,⟨⟨Z393,Z5294,Z393,Z393⟩,Z1307,(R Z2351 u38 38),Z3378⟩,⟨⟨Z681,(R (R Z5954 u4 4) u68 68),Z681,Z681⟩,Z1516,Z2481,Z3670⟩,⟨⟨(R Z799 u8 8),(R (R Z6716 u4 4) u68 68),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u98 (R Z1760 u97 97) 98),(R u116 Z2902 116),(R Z4331 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1127 85),Z7054,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u98 Z2148 98),Z3247⟩,⟨⟨(R u10 Z471 10),Z5478,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u91 Z1383 91),Z2382,Z3446⟩,⟨⟨Z706,(R (R Z5982 u4 4) u68 68),Z706,Z706⟩,Z1547,(R u116 (R u98 Z2583 98) 116),Z3749⟩,⟨⟨Z828,(R (R Z6742 u4 4) u68 68),Z828,Z828⟩,(R u116 (R u98 Z1847 98) 116),(R u121 Z2943 121),(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5030,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),Z7301,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u44 Z2227 44),Z3275⟩,⟨⟨(R u91 Z558 91),Z5628,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1423 91),Z2433,Z3547⟩,⟨⟨Z733,(R (R Z6007 u4 4) u68 68),Z733,Z733⟩,(R u91 Z1592 91),(R u116 Z2689 116),Z3816⟩,⟨⟨Z920,(R (R Z6785 u4 4) u68 68),Z920,Z920⟩,(R u101 (R u98 Z1936 98) 101),(R u57 (R u27 Z3012 27) 57),(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5090,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1237,Z7654,Z1237,Z1237⟩,(R u37 Z2291 37),Z3308⟩,⟨⟨Z645,(R Z5770 u36 36),Z645,Z645⟩,Z1500,Z2449,Z3602⟩,⟨⟨Z771,Z6238,Z771,Z771⟩,Z1646,(R u55 Z2813 55),Z3862⟩,⟨⟨(R u116 Z1019 116),(R (R Z6828 u4 4) u68 68),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1995 101),(R u121 Z3132 121),(R (R Z4867 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4945,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u54 Z1108 54),Z6940,(R u54 Z1108 54),(R u54 Z1108 54)⟩,Z2062,Z3196⟩,⟨⟨(R Z400 u68 68),Z5420,(R Z400 u68 68),(R Z400 u68 68)⟩,Z1344,Z2362,Z3385⟩,⟨⟨Z685,(R (R Z5960 u4 4) u68 68),Z685,Z685⟩,Z1520,(R Z2487 u108 108),Z3692⟩,⟨⟨Z805,(R (R Z6722 u4 4) u68 68),Z805,Z805⟩,Z1765,(R (R Z2909 u118 118) u119 119),Z4657⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4995,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1135,Z7074,Z1135,Z1135⟩,(R u44 Z2172 44),(R Z3262 u119 119)⟩,⟨⟨(R u10 Z480 10),Z5491,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u91 Z1388 91),Z2398,Z3463⟩,⟨⟨Z713,(R (R Z5986 u4 4) u68 68),Z713,Z713⟩,Z1552,(R u55 Z2613 55),Z3756⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6765 u4 4) u68 68),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1882 37),(R u57 Z2948 57),(R Z4745 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5036,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1206,Z7335,Z1206,Z1206⟩,(R u44 Z2235 44),Z3282⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5661,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R u91 Z1427 91),Z2437,Z3564⟩,⟨⟨Z751,(R (R Z6012 u4 4) u68 68),Z751,Z751⟩,Z1606,(R u116 Z2697 116),Z3823⟩,⟨⟨Z933,(R (R Z6794 u4 4) u68 68),Z933,Z933⟩,(R u37 Z1960 37),(R u121 (R u91 Z3038 91) 121),(R Z4814 u8 8)⟩⟩,⟨⟨⟨Z343,Z5116,Z343,Z343⟩,Z1247,(R u101 Z2304 101),Z3314⟩,⟨⟨(R Z669 u69 69),(R Z5785 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,(R u44 Z2453 44),Z3614⟩,⟨⟨Z775,Z6318,Z775,Z775⟩,Z1651,(R u55 (R Z2829 u53 53) 55),Z3875⟩,⟨⟨(R u116 Z1030 116),(R (R Z6834 u4 4) u68 68),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2011,(R u121 Z3143 121),(R Z4899 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4959,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,Z6954,Z1112,Z1112⟩,(R u57 Z2083 57),(R Z3206 u118 118)⟩,⟨⟨(R Z404 u68 68),Z5441,(R Z404 u68 68),(R Z404 u68 68)⟩,(R Z1357 u74 74),Z2371,Z3412⟩,⟨⟨(R u10 Z689 10),(R (R Z5970 u4 4) u68 68),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1534,(R Z2537 u97 97),Z3727⟩,⟨⟨Z812,(R (R Z6730 u4 4) u68 68),Z812,Z812⟩,Z1791,(R u121 Z2931 121),Z4719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5005,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u55 Z1158 55),Z7090,(R u55 Z1158 55),(R u55 Z1158 55)⟩,Z2214,Z3266⟩,⟨⟨(R u10 Z485 10),Z5540,(R u10 Z485 10),(R u10 Z485 10)⟩,(R u91 Z1393 91),Z2407,Z3475⟩,⟨⟨(R Z722 u74 74),(R (R Z5995 u4 4) u68 68),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u27 Z1565 27),(R Z2646 u119 119),Z3776⟩,⟨⟨Z888,(R (R Z6771 u4 4) u68 68),Z888,Z888⟩,(R u101 Z1892 101),(R u121 Z2973 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨Z290,Z5041,Z290,Z290⟩,⟨(R Z1225 u8 8),Z7426,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 (R Z2245 u36 36) 44),Z3292⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z5747,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,(R Z1469 u21 21),(R u44 Z2441 44),Z3575⟩,⟨⟨Z758,Z6054,Z758,Z758⟩,Z1622,(R u54 Z2764 54),Z3835⟩,⟨⟨(R u91 Z973 91),(R (R Z6800 u4 4) u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u55 (R u37 Z1970 37) 55),(R u116 Z3089 116),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5141,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1253,(R u101 Z2313 101),Z3319⟩,⟨⟨Z673,Z5834,Z673,Z673⟩,Z1508,Z2464,Z3644⟩,⟨⟨Z780,Z6358,Z780,Z780⟩,Z1656,(R u55 (R u54 Z2862 54) 55),Z3883⟩,⟨⟨(R u85 Z1070 85),(R (R Z6851 u4 4) u68 68),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R Z2035 u8 8) u38 38),Z3158,(R Z4903 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4913,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6869 u4 4) u68 68),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2055,(R u54 Z3173 54)⟩,⟨⟨Z387,Z5218,Z387,Z387⟩,(R u121 (R u91 Z1293 91) 121),Z2325,Z3373⟩,⟨⟨(R u10 Z678 10),Z5870,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1513,Z2475,Z3663⟩,⟨⟨Z789,Z6653,Z789,Z789⟩,(R u37 (R u1 Z1678 1) 37),(R u54 Z2874 54),Z4093⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4965,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1123 85),Z7004,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2117,(R u55 Z3219 55)⟩,⟨⟨(R u65 Z443 65),(R Z5466 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1380 91),Z2379,Z3441⟩,⟨⟨Z700,(R (R Z5975 u4 4) u68 68),Z700,Z700⟩,Z1544,(R u116 (R u98 Z2570 98) 116),Z3745⟩,⟨⟨Z825,(R (R Z6737 u4 4) u68 68),Z825,Z825⟩,(R Z1815 u97 97),(R u121 Z2939 121),(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5017 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1177 85),Z7139,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2222,Z3272⟩,⟨⟨(R u91 Z550 91),Z5600,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1403 27),Z2430,Z3512⟩,⟨⟨Z728,(R (R Z6000 u4 4) u68 68),Z728,Z728⟩,(R u91 Z1586 91),(R u116 Z2685 116),Z3811⟩,⟨⟨Z901,(R (R Z6781 u4 4) u68 68),Z901,Z901⟩,(R u101 (R u98 Z1932 98) 101),(R u121 Z2981 121),(R Z4800 u8 8)⟩⟩,⟨⟨⟨Z300,Z5062,Z300,Z300⟩,⟨Z1234,Z7506,Z1234,Z1234⟩,(R u37 Z2278 37),Z3304⟩,⟨⟨Z639,(R Z5757 u36 36),Z639,Z639⟩,(R u85 Z1481 85),(R u44 Z2446 44),Z3595⟩,⟨⟨Z765,Z6146,Z765,Z765⟩,Z1642,(R u54 (R (R Z2777 u38 38) u53 53) 54),Z3859⟩,⟨⟨(R Z1011 u52 52),(R (R Z6821 u4 4) u68 68),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1985 101),(R u57 Z3111 57),(R Z4858 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4920,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z6926,Z1095,Z1095⟩,Z2059,Z3181⟩,⟨⟨Z394,Z5340,Z394,Z394⟩,(R u10 Z1321 10),(R Z2353 u38 38),Z3380⟩,⟨⟨(R u10 Z682 10),(R (R Z5955 u4 4) u68 68),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1517,(R Z2483 u108 108),Z3689⟩,⟨⟨Z800,(R (R Z6717 u4 4) u68 68),Z800,Z800⟩,(R u98 (R Z1761 u97 97) 98),(R u116 Z2903 116),Z4353⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4984,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1129 85),Z7056,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u98 Z2160 98),(R Z3258 u119 119)⟩,⟨⟨(R u10 Z472 10),Z5481,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u91 Z1384 91),Z2386,Z3447⟩,⟨⟨Z707,(R (R Z5983 u4 4) u68 68),Z707,Z707⟩,Z1548,(R u98 Z2587 98),Z3750⟩,⟨⟨Z829,(R (R Z6743 u4 4) u68 68),Z829,Z829⟩,(R u116 Z1850 116),(R u121 Z2944 121),(R Z4742 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5032,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z7311,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u44 Z2229 44),Z3277⟩,⟨⟨Z565,Z5630,Z565,Z565⟩,(R u91 Z1424 91),Z2434,Z3550⟩,⟨⟨Z734,(R (R Z6009 u4 4) u68 68),Z734,Z734⟩,(R u91 Z1596 91),(R u116 Z2690 116),Z3817⟩,⟨⟨Z927,(R (R Z6787 u4 4) u68 68),Z927,Z927⟩,(R u101 (R u98 Z1938 98) 101),(R u57 (R u27 Z3014 27) 57),(R Z4805 u8 8)⟩⟩,⟨⟨⟨Z326,Z5091,Z326,Z326⟩,⟨Z1241,Z7661,Z1241,Z1241⟩,(R u37 Z2294 37),Z3310⟩,⟨⟨(R Z665 u69 69),(R Z5771 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1501,Z2450,Z3603⟩,⟨⟨Z772,Z6240,Z772,Z772⟩,Z1648,(R u55 Z2824 55),Z3866⟩,⟨⟨(R u116 Z1022 116),(R (R Z6830 u4 4) u68 68),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1997 101),(R u121 Z3136 121),(R Z4885 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4953,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1109,Z6947,Z1109,Z1109⟩,Z2063,Z3200⟩,⟨⟨(R Z401 u68 68),Z5431,(R Z401 u68 68),(R Z401 u68 68)⟩,(R Z1354 u74 74),Z2365,Z3386⟩,⟨⟨Z686,(R (R Z5965 u4 4) u68 68),Z686,Z686⟩,Z1521,(R u57 Z2490 57),Z3694⟩,⟨⟨Z806,(R (R Z6723 u4 4) u68 68),Z806,Z806⟩,(R Z1786 u36 36),(R u57 Z2926 57),Z4659⟩⟩,⟨⟨⟨Z88,Z4998,Z88,Z88⟩,⟨Z1138,Z7083,Z1138,Z1138⟩,(R u44 Z2175 44),(R Z3263 u119 119)⟩,⟨⟨(R u10 Z481 10),Z5505,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u91 Z1390 91),Z2403,Z3469⟩,⟨⟨Z717,(R (R Z5988 u4 4) u68 68),Z717,Z717⟩,(R u27 Z1554 27),(R Z2618 u52 52),Z3757⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6767 u4 4) u68 68),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R (R u37 Z1888 37) u38 38) u53 53),(R u57 Z2950 57),(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5038,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1208,Z7391,Z1208,Z1208⟩,(R u44 Z2236 44),Z3283⟩,⟨⟨(R u44 Z584 44),Z5734,(R u44 Z584 44),(R u44 Z584 44)⟩,(R u91 Z1428 91),Z2438,Z3566⟩,⟨⟨Z752,(R (R Z6026 u4 4) u68 68),Z752,Z752⟩,Z1616,(R u116 Z2699 116),Z3824⟩,⟨⟨Z934,(R (R Z6795 u4 4) u68 68),Z934,Z934⟩,(R u55 (R u37 Z1961 37) 55),(R u121 (R u91 Z3040 91) 121),(R Z4815 u8 8)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5123,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1248,(R u101 Z2307 101),Z3315⟩,⟨⟨(R Z670 u69 69),Z5795,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1505,(R u44 Z2454 44),Z3616⟩,⟨⟨Z776,Z6319,Z776,Z776⟩,Z1652,(R u55 (R Z2830 u53 53) 55),Z3880⟩,⟨⟨(R u116 Z1033 116),(R (R Z6838 u4 4) u68 68),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z3144 121),(R Z4900 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4960,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1113 54),Z6973,(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R u121 Z2093 121),(R Z3208 u118 118)⟩,⟨⟨(R Z405 u68 68),Z5443,(R Z405 u68 68),(R Z405 u68 68)⟩,(R Z1358 u74 74),Z2374,Z3413⟩,⟨⟨(R u10 Z690 10),(R (R Z5971 u4 4) u68 68),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1535,Z2541,Z3733⟩,⟨⟨Z814,(R (R Z6732 u4 4) u68 68),Z814,Z814⟩,Z1811,(R u121 Z2933 121),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5008,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u55 Z1167 55),Z7109,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R Z2217 u108 108),Z3268⟩,⟨⟨(R u91 Z541 91),(R Z5547 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u27 Z1395 27),Z2415,Z3489⟩,⟨⟨(R Z723 u74 74),(R (R Z5996 u4 4) u68 68),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u27 Z1570 27),(R u116 Z2674 116),Z3786⟩,⟨⟨Z892,(R (R Z6773 u4 4) u68 68),Z892,Z892⟩,(R u101 Z1895 101),(R u121 Z2976 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5043,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1227 u8 8),Z7438,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u44 Z2246 44),Z3294⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z5748,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,Z1470,(R u44 Z2442 44),Z3577⟩,⟨⟨Z759,Z6058,Z759,Z759⟩,Z1626,(R u54 Z2768 54),Z3840⟩,⟨⟨(R u91 Z979 91),(R (R Z6801 u4 4) u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1971 37),(R u116 Z3096 116),(R Z4854 u8 8)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5146,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 (R u27 Z1258 27) 57),(R u101 Z2316 101),Z3321⟩,⟨⟨Z674,Z5847,Z674,Z674⟩,Z1509,Z2465,Z3645⟩,⟨⟨Z781,Z6366,Z781,Z781⟩,Z1657,(R u55 (R u54 Z2863 54) 55),(R Z3975 u8 8)⟩,⟨⟨(R u85 Z1072 85),(R (R Z6855 u4 4) u68 68),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R (R Z2036 u8 8) u36 36),(R u54 Z3166 54),Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4914,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6873 u4 4) u68 68),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2056,(R u54 Z3175 54)⟩,⟨⟨Z388,Z5261,Z388,Z388⟩,(R u121 (R u91 Z1295 91) 121),Z2329,Z3375⟩,⟨⟨Z679,Z5871,Z679,Z679⟩,Z1514,Z2476,Z3666⟩,⟨⟨Z796,(R (R Z6713 u4 4) u68 68),Z796,Z796⟩,(R u98 Z1752 98),(R u54 Z2875 54),Z4095⟩⟩,⟨⟨⟨Z35,Z4972,Z35,Z35⟩,⟨(R u85 Z1124 85),Z7008,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u44 (R u10 Z2121 10) 44),Z3234⟩,⟨⟨(R u65 Z450 65),(R Z5469 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1381 91),Z2380,Z3443⟩,⟨⟨Z701,(R (R Z5976 u4 4) u68 68),Z701,Z701⟩,Z1545,(R u98 Z2577 98),Z3746⟩,⟨⟨Z826,(R (R Z6739 u4 4) u68 68),Z826,Z826⟩,(R Z1817 u97 97),(R u121 Z2940 121),(R Z4739 u8 8)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5018 u36 36),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1180,Z7158,Z1180,Z1180⟩,(R u44 Z2224 44),Z3273⟩,⟨⟨(R u91 Z554 91),Z5606,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1421 91),Z2431,Z3545⟩,⟨⟨Z729,(R (R Z6005 u4 4) u68 68),Z729,Z729⟩,(R u91 Z1590 91),(R u116 Z2686 116),Z3813⟩,⟨⟨Z908,(R (R Z6782 u4 4) u68 68),Z908,Z908⟩,(R u101 Z1933 101),(R u121 Z2982 121),(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5066,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1235,Z7516,Z1235,Z1235⟩,(R u37 Z2281 37),Z3306⟩,⟨⟨Z640,(R Z5761 u36 36),Z640,Z640⟩,(R u85 Z1493 85),(R u44 Z2447 44),Z3596⟩,⟨⟨Z768,Z6166,Z768,Z768⟩,Z1643,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3860⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z6823 u4 4) u68 68),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u101 Z1986 101),(R u57 Z3112 57),(R (R Z4861 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4930,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1106,Z6935,Z1106,Z1106⟩,Z2060,Z3187⟩,⟨⟨Z395,Z5350,Z395,Z395⟩,(R u10 Z1324 10),(R Z2354 u38 38),Z3382⟩,⟨⟨(R u10 Z683 10),(R (R Z5956 u4 4) u68 68),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1518,(R Z2484 u108 108),Z3690⟩,⟨⟨(R Z801 u8 8),(R (R Z6719 u4 4) u68 68),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u98 (R Z1762 u97 97) 98),(R u116 Z2904 116),Z4355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4987,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,Z7060,Z1132,Z1132⟩,(R (R Z2166 u74 74) u108 108),(R Z3259 u119 119)⟩,⟨⟨(R u10 Z475 10),Z5484,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u91 Z1385 91),Z2389,Z3449⟩,⟨⟨Z711,(R (R Z5984 u4 4) u68 68),Z711,Z711⟩,Z1549,Z2594,Z3752⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6747 u4 4) u68 68),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u116 (R u98 Z1856 98) 116),(R u121 Z2945 121),(R Z4743 u8 8)⟩⟩,⟨⟨⟨Z247,Z5034,Z247,Z247⟩,⟨(R Z1199 u119 119),Z7314,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u44 Z2230 44),Z3279⟩,⟨⟨(R u10 Z566 10),Z5634,(R u10 Z566 10),(R u10 Z566 10)⟩,(R u91 Z1425 91),Z2435,Z3551⟩,⟨⟨Z739,(R (R Z6010 u4 4) u68 68),Z739,Z739⟩,(R u91 Z1597 91),(R u116 Z2692 116),Z3818⟩,⟨⟨Z930,(R (R Z6788 u4 4) u68 68),Z930,Z930⟩,(R u101 Z1940 101),(R u57 (R u27 Z3015 27) 57),(R Z4809 u8 8)⟩⟩,⟨⟨⟨Z331,Z5104,Z331,Z331⟩,⟨Z1242,Z7782,Z1242,Z1242⟩,(R u37 Z2296 37),Z3312⟩,⟨⟨(R Z666 u69 69),(R Z5773 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1502,Z2451,Z3604⟩,⟨⟨Z773,Z6306,Z773,Z773⟩,Z1649,(R u55 (R Z2827 u53 53) 55),Z3868⟩,⟨⟨Z1026,(R (R Z6831 u4 4) u68 68),Z1026,Z1026⟩,(R u101 Z1999 101),(R u121 Z3138 121),(R Z4888 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4955,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u54 Z1110 54),Z6948,(R u54 Z1110 54),(R u54 Z1110 54)⟩,(R u57 Z2070 57),Z3203⟩,⟨⟨(R Z402 u68 68),Z5432,(R Z402 u68 68),(R Z402 u68 68)⟩,Z1355,Z2367,Z3388⟩,⟨⟨Z687,(R (R Z5966 u4 4) u68 68),Z687,Z687⟩,Z1525,(R u121 Z2516 121),Z3696⟩,⟨⟨Z807,(R (R Z6725 u4 4) u68 68),Z807,Z807⟩,(R Z1787 u36 36),(R u57 Z2927 57),Z4667⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5003,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u118 118),Z7084,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2196,Z3264⟩,⟨⟨(R u10 Z482 10),Z5507,(R u10 Z482 10),(R u10 Z482 10)⟩,(R u91 Z1391 91),Z2404,Z3470⟩,⟨⟨(R Z719 u74 74),(R (R Z5993 u4 4) u68 68),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u27 Z1559 27),(R u116 Z2623 116),Z3763⟩,⟨⟨Z883,(R (R Z6768 u4 4) u68 68),Z883,Z883⟩,(R u101 Z1889 101),(R u57 Z2951 57),(R Z4748 u8 8)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5039,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1219,Z7405,Z1219,Z1219⟩,(R u44 Z2239 44),Z3284⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z5735,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,Z1446,Z2439,Z3572⟩,⟨⟨Z754,(R (R Z6028 u4 4) u68 68),Z754,Z754⟩,Z1620,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨⟨(R u27 Z941 27),(R (R Z6797 u4 4) u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3041 91) 121),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5127,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1251,(R u101 Z2310 101),Z3316⟩,⟨⟨Z671,Z5817,Z671,Z671⟩,Z1506,Z2455,Z3620⟩,⟨⟨Z777,Z6326,Z777,Z777⟩,Z1653,Z2859,Z3881⟩,⟨⟨(R Z1036 u68 68),(R (R Z6848 u4 4) u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z3150 121),(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4962,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1114 54),Z6974,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u121 Z2100 121),(R Z3209 u118 118)⟩,⟨⟨Z406,Z5452,Z406,Z406⟩,(R u27 Z1377 27),Z2376,Z3415⟩,⟨⟨Z691,(R (R Z5972 u4 4) u68 68),Z691,Z691⟩,Z1539,(R u54 Z2548 54),Z3739⟩,⟨⟨Z817,(R (R Z6733 u4 4) u68 68),Z817,Z817⟩,(R Z1812 u97 97),(R u121 Z2934 121),(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5010,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u55 Z1168 55),Z7110,(R u55 Z1168 55),(R u55 Z1168 55)⟩,(R Z2219 u108 108),Z3269⟩,⟨⟨(R u91 Z544 91),Z5587,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1398 27),Z2418,Z3491⟩,⟨⟨Z724,(R (R Z5997 u4 4) u68 68),Z724,Z724⟩,(R u27 Z1572 27),(R u116 Z2675 116),Z3787⟩,⟨⟨Z894,(R (R Z6774 u4 4) u68 68),Z894,Z894⟩,(R u101 Z1896 101),(R u121 Z2978 121),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5052,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1229,Z7474,Z1229,Z1229⟩,(R u44 (R Z2247 u36 36) 44),Z3298⟩,⟨⟨Z618,Z5749,Z618,Z618⟩,(R Z1472 u21 21),Z2443,Z3579⟩,⟨⟨Z760,Z6070,Z760,Z760⟩,Z1628,(R u54 Z2771 54),Z3841⟩,⟨⟨(R u91 Z980 91),(R (R Z6805 u4 4) u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u55 (R u37 Z1972 37) 55),(R Z3101 u108 108),(R Z4855 u8 8)⟩⟩,⟨⟨⟨Z381,Z5174,Z381,Z381⟩,(R u57 (R u27 Z1267 27) 57),(R u101 Z2317 101),Z3331⟩,⟨⟨Z675,Z5849,Z675,Z675⟩,Z1510,Z2469,Z3649⟩,⟨⟨Z783,Z6370,Z783,Z783⟩,Z1658,(R u55 Z2867 55),(R Z4021 u8 8)⟩,⟨⟨(R u85 Z1077 85),(R (R Z6857 u4 4) u68 68),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u54 Z3167 54),Z4907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4917,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6877 u4 4) u68 68),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2057,(R u54 Z3176 54)⟩,⟨⟨Z389,(R Z5269 u36 36),Z389,Z389⟩,(R u121 (R u91 Z1296 91) 121),(R Z2350 u38 38),Z3376⟩,⟨⟨Z680,(R (R Z5953 u4 4) u68 68),Z680,Z680⟩,Z1515,Z2477,Z3668⟩,⟨⟨(R Z798 u8 8),(R (R Z6715 u4 4) u68 68),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u98 (R Z1759 u97 97) 98),Z2879,Z4175⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4980,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1126 85),Z7010,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 (R u10 Z2130 10) 44),Z3240⟩,⟨⟨(R Z455 u74 74),Z5474,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1382 91),Z2381,Z3445⟩,⟨⟨Z705,(R (R Z5981 u4 4) u68 68),Z705,Z705⟩,Z1546,(R u116 (R u98 Z2581 98) 116),Z3747⟩,⟨⟨Z827,(R (R Z6740 u4 4) u68 68),Z827,Z827⟩,(R u98 Z1845 98),(R u121 Z2941 121),(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5029,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,Z7162,Z1182,Z1182⟩,(R u44 Z2226 44),Z3274⟩,⟨⟨(R u91 Z557 91),Z5625,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1422 91),Z2432,Z3546⟩,⟨⟨Z732,(R (R Z6006 u4 4) u68 68),Z732,Z732⟩,(R u91 Z1591 91),(R u116 Z2687 116),Z3814⟩,⟨⟨Z909,(R (R Z6784 u4 4) u68 68),Z909,Z909⟩,(R u101 Z1935 101),(R u57 (R u27 Z3003 27) 57),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5089,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1236,Z7552,Z1236,Z1236⟩,(R u37 Z2285 37),Z3307⟩,⟨⟨Z643,(R Z5765 u36 36),Z643,Z643⟩,Z1496,(R u44 Z2448 44),Z3599⟩,⟨⟨Z770,Z6234,Z770,Z770⟩,Z1645,(R u54 (R Z2779 u38 38) 54),Z3861⟩,⟨⟨Z1016,(R (R Z6824 u4 4) u68 68),Z1016,Z1016⟩,(R u101 Z1988 101),(R u57 Z3117 57),(R (R Z4864 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4933,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,Z6938,Z1107,Z1107⟩,Z2061,Z3194⟩,⟨⟨Z399,Z5361,Z399,Z399⟩,Z1329,(R Z2355 u38 38),Z3384⟩,⟨⟨(R u10 Z684 10),(R (R Z5958 u4 4) u68 68),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1519,(R Z2486 u108 108),Z3691⟩,⟨⟨(R Z803 u8 8),(R (R Z6720 u4 4) u68 68),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u98 (R Z1763 u97 97) 98),Z2905,Z4621⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4988,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1133,Z7070,Z1133,Z1133⟩,Z2170,Z3260⟩,⟨⟨(R u10 Z478 10),Z5490,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u91 Z1387 91),Z2392,Z3456⟩,⟨⟨Z712,(R (R Z5985 u4 4) u68 68),Z712,Z712⟩,Z1550,(R u55 Z2606 55),Z3753⟩,⟨⟨(R u65 Z866 65),(R (R Z6764 u4 4) u68 68),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1879 37),(R u57 Z2947 57),(R Z4744 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5035,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1201,Z7334,Z1201,Z1201⟩,(R u44 Z2233 44),Z3281⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5647,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,(R u91 Z1426 91),(R u44 Z2436 44),Z3563⟩,⟨⟨Z749,(R (R Z6011 u4 4) u68 68),Z749,Z749⟩,(R u91 Z1598 91),(R u116 Z2696 116),Z3820⟩,⟨⟨Z932,(R (R Z6792 u4 4) u68 68),Z932,Z932⟩,(R u37 Z1959 37),(R u121 (R u91 Z3029 91) 121),(R Z4813 u8 8)⟩⟩,⟨⟨⟨Z332,Z5115,Z332,Z332⟩,⟨Z1243,Z7803,Z1243,Z1243⟩,Z2299,Z3313⟩,⟨⟨(R Z668 u69 69),(R Z5784 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1503,(R u44 Z2452 44),Z3613⟩,⟨⟨Z774,Z6317,Z774,Z774⟩,Z1650,(R u55 (R Z2828 u53 53) 55),Z3873⟩,⟨⟨(R u116 Z1028 116),(R (R Z6833 u4 4) u68 68),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z2009 u119 119),(R u121 Z3142 121),(R Z4898 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4957,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1111 54),Z6951,(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R u57 Z2076 57),(R Z3205 u118 118)⟩,⟨⟨Z403,Z5435,Z403,Z403⟩,(R Z1356 u74 74),Z2368,Z3390⟩,⟨⟨(R u10 Z688 10),(R (R Z5969 u4 4) u68 68),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1526,(R u121 Z2523 121),Z3719⟩,⟨⟨Z811,(R (R Z6726 u4 4) u68 68),Z811,Z811⟩,(R Z1788 u36 36),(R u57 Z2929 57),Z4671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5004,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z7089,Z1148,Z1148⟩,Z2207,Z3265⟩,⟨⟨(R u10 Z484 10),Z5508,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1392 91),Z2406,Z3472⟩,⟨⟨(R Z720 u74 74),(R (R Z5994 u4 4) u68 68),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u27 Z1560 27),(R u116 Z2630 116),Z3775⟩,⟨⟨Z887,(R (R Z6770 u4 4) u68 68),Z887,Z887⟩,(R u101 Z1891 101),(R u57 Z2953 57),(R Z4749 u8 8)⟩⟩,⟨⟨⟨Z287,Z5040,Z287,Z287⟩,⟨(R Z1224 u8 8),Z7406,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2242 44),Z3291⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5737,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1447,(R u44 Z2440 44),Z3574⟩,⟨⟨Z755,Z6046,Z755,Z755⟩,Z1621,(R u101 (R u85 Z2746 85) 101),Z3833⟩,⟨⟨(R u27 Z945 27),(R (R Z6798 u4 4) u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1969 37),(R Z3074 u52 52),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5139,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1252,(R u101 Z2311 101),Z3317⟩,⟨⟨(R u10 Z672 10),Z5819,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1507,Z2463,Z3642⟩,⟨⟨Z778,Z6354,Z778,Z778⟩,Z1654,(R u55 (R u54 Z2861 54) 55),Z3882⟩,⟨⟨(R u85 Z1069 85),(R (R Z6850 u4 4) u68 68),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3155,(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4963,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u54 Z1115 54),Z6976,(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R u121 Z2106 121),(R Z3210 u118 118)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5462,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1378 91),Z2377,Z3417⟩,⟨⟨Z695,(R (R Z5973 u4 4) u68 68),Z695,Z695⟩,Z1540,(R u54 Z2559 54),Z3742⟩,⟨⟨Z818,(R (R Z6734 u4 4) u68 68),Z818,Z818⟩,(R Z1813 u97 97),(R u121 Z2935 121),(R Z4736 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5013 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1175 85),Z7112,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2220 u108 108),Z3270⟩,⟨⟨(R u91 Z546 91),Z5596,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1399 27),Z2421,Z3495⟩,⟨⟨Z726,(R (R Z5998 u4 4) u68 68),Z726,Z726⟩,(R u91 Z1584 91),(R u116 Z2679 116),Z3789⟩,⟨⟨Z898,(R (R Z6778 u4 4) u68 68),Z898,Z898⟩,(R u101 Z1901 101),(R u121 Z2979 121),(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5053,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1230,Z7501,Z1230,Z1230⟩,(R u44 (R Z2249 u36 36) 44),Z3299⟩,⟨⟨Z621,Z5750,Z621,Z621⟩,(R Z1473 u21 21),Z2444,Z3589⟩,⟨⟨Z761,Z6098,Z761,Z761⟩,Z1631,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3854⟩,⟨⟨Z989,(R (R Z6818 u4 4) u68 68),Z989,Z989⟩,(R u37 Z1973 37),Z3105,(R Z4856 u8 8)⟩⟩,⟨⟨⟨Z382,Z5209,Z382,Z382⟩,(R u57 (R u27 Z1270 27) 57),(R u101 Z2320 101),Z3341⟩,⟨⟨(R u10 Z676 10),Z5851,(R u10 Z676 10),(R u10 Z676 10)⟩,Z1511,Z2470,Z3651⟩,⟨⟨Z784,Z6377,Z784,Z784⟩,(R u37 (R u1 Z1672 1) 37),(R u55 Z2869 55),(R Z4033 u8 8)⟩,⟨⟨(R u85 Z1083 85),(R (R Z6858 u4 4) u68 68),(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2047,(R u54 Z3169 54),Z4908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20698 ok20698)
