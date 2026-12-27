import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s25996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 163834346553378) (lf 1144037464077221984) (lf 163834346553378) (lf 163834346553378)) (node (lf 7449731087) (lf 7674566187574735667212) (lf 7449731087) (lf 7449731087)) (lf 9372026984762365821102)) (node (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 33538930286629) (lf 1152998479011700748) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853203) (lf 7674737325460087685134) (lf 14832853203) (lf 14832853203)) (lf 2089207)) (node (node (lf 8043618172539944263818) (lf 139654889193596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399599773) (lf 1112503470458011718) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338081) (lf 122059750096976) (lf 6510338081) (lf 6510338081)) (lf 70927023841345)) (node (node (lf 123705863954585) (lf 864786797510000686) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369674957) (lf 8191075019440519381000) (lf 15369674957) (lf 15369674957)) (node (lf 16175128805) (lf 8117360116132747804708) (lf 16175128805) (lf 16175128805)) (lf 3178789))) (node (node (node (lf 1204363) (lf 10604339230) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 9372063014101892137072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513271053890756686) (lf 1062946278478315532) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17248952557)) (node (node (lf 9961593105864873598982) (lf 16107536496) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564851) (lf 12013830180) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 96767358402586) (lf 123709890977949) (lf 123709890977949)) (lf 17114816731)) (node (node (lf 121506840682651) (lf 8265006119719660945432) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592315) (lf 1153042462899437660) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 7305649328194964455450) (lf 141302345490641) (lf 141302345490641)) (lf 141304359002361)) (node (node (lf 1351717) (lf 1117009267364134996) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 9445624753240890982408) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117019166727536808) (lf 9445804912619148918820) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 1117024658312331376) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 1112510063367127048) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380739747986) (lf 1062970467734487052) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007267)) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 2023660) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 130852622024736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719037)) (node (node (lf 52229017165851) (lf 9150666008041444212760) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 1062926487000285192) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 9445669799132769419290) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 6912598055) (lf 1008916279774150708) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 5682236762817187397644) (lf 876611) (lf 876611)) (node (lf 139104127639725) (lf 8781641074365243818044) (lf 139104127639725) (lf 139104127639725)) (lf 3162443))) (node (node (node (lf 9740061028098481635332) (lf 138548666662936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030849709) (lf 1112485874379390988) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167513) (lf 130851414065166) (lf 5839167513) (lf 5839167513)) (lf 7852564565)) (node (node (lf 101165808427158) (lf 17047289982) (lf 101165808427158) (lf 101165808427158)) (node (lf 1126003273486450842) (lf 792723697793630244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245099679) (lf 15839133744) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634747966)) (node (node (lf 122608365592719) (lf 7822257242551085383708) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728433) (lf 103363220307976) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007269) (lf 9445624766435030515744) (lf 2007269) (lf 2007269)) (lf 3244303)) (node (node (lf 97318121824393) (lf 1144024269400817728) (lf 97318121824393) (lf 97318121824393)) (node (lf 1810637) (lf 114358605185036) (lf 1810637) (lf 1810637)) (node (lf 69826572574823) (lf 8781650092559614853200) (lf 69826572574823) (lf 69826572574823)) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 130304007577765) (lf 8855446079352376918102) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448463) (lf 9445453618654073847820) (lf 14027448463) (lf 14027448463)) (lf 70926084202545)) (node (node (lf 17985404941) (lf 102265856147496) (lf 17985404941) (lf 17985404941)) (node (lf 846777897163571364) (lf 806234502782550030) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846151899) (lf 9445624756539425865742) (lf 16846151899) (lf 16846151899)) (lf 13872528070710259515448)) (node (node (lf 18143888236557) (lf 900805697581842456) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557073053) (lf 999907980940656710) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 122060555403356) (lf 8657838173) (lf 8657838173)) (lf 70927023743073)) (node (node (lf 123708011454617) (lf 864790096044884020) (lf 123708011454617) (lf 123708011454617)) (node (lf 116561924391044) (lf 8117306057544056471560) (lf 116561924391044) (lf 116561924391044)) (node (lf 16711999689) (lf 1062958374717014052) (lf 16711999689) (lf 16711999689)) (lf 3408169))) (node (node (node (lf 1089541) (lf 12886040640) (lf 1089541) (lf 1089541)) (node (lf 3288719375) (lf 1112466082901360648) (lf 3288719375) (lf 3288719375)) (node (lf 132506252353737) (lf 8781496932788888633356) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347121)) (node (node (lf 927837191354310794) (lf 13423198254) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564823) (lf 16577331248) (lf 1564823) (lf 1564823)) (node (lf 123709890928845) (lf 120956614574106) (lf 123709890928845) (lf 123709890928845)) (lf 2072701)) (node (node (lf 103914654638221) (lf 1080973871933161496) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228243487) (lf 135805659873390) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 7305703371390492999706) (lf 123709890896033) (lf 123709890896033)) (lf 141304358772929)) (node (node (lf 95119098552483) (lf 1144037462198173792) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646791) (lf 8781587002582412951560) (lf 1646791) (lf 1646791)) (node (lf 909419) (lf 8191246178216592326704) (lf 909419) (lf 909419)) (lf 3277117))) (node (node (node (lf 4765048839) (lf 92369177608216) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176731410574) (lf 1112519958971924488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134155184283858) (lf 9445732841830971326476) (lf 134155184283858) (lf 134155184283858)) (lf 2023635)) (node (node (lf 10671546515) (lf 123158187999296) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 17181335680) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 108862657576996) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527069)) (node (node (lf 88521357615247) (lf 8855193845887406506012) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862469153) (lf 6051171642093026263048) (lf 70922862469153) (lf 70922862469153)) (node (lf 195720855199842) (lf 6493992592248802672672) (lf 195720855199842) (lf 195720855199842)) (lf 3211529)) (node (node (lf 15503515811) (lf 9372026952319524274228) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 7305550241306580729868) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 8781587036667273412678) (lf 139104127590573) (lf 139104127590573)) (lf 3342667))) (node (node (node (lf 1188972293469052934) (lf 11544002588) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 864788446912544936) (lf 990890333708189708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967253) (lf 8117288046444081840142) (lf 8120967253) (lf 8120967253)) (lf 16712114389)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 990890335318802468) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 114361826410556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358756543)) (node (node (lf 8191210140627843104910) (lf 8265006121918684200988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 122054918258696) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676901) (lf 8781587015776552484896) (lf 15906676901) (lf 15906676901)) (lf 3162395)) (node (node (lf 97318121808009) (lf 9371954901322555981888) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 130851279847436) (lf 14832738445) (lf 14832738445)) (node (lf 61030076833839) (lf 9445804936808404729936) (lf 61030076833839) (lf 61030076833839)) (lf 3293535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915460010125) (lf 9371972933313251541088) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 8117306059743079727116) (lf 16040845519) (lf 16040845519)) (lf 16175194349)) (node (node (lf 918820095354028164) (lf 123156577386536) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675319574692) (lf 990890333842407438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956933029675162) (lf 9445723835731228196878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315)) (node (node (lf 51129237069837) (lf 1008900884732313624) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 129756332187728) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313249) (lf 130856782774366) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 1008911880453079192) (lf 1080969475228827712) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 7674638242969750470664) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 8191291207615796346916) (lf 16175112361) (lf 16175112361)) (lf 3260715))) (node (node (node (lf 9463472261) (lf 94568604327966) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 16577003528) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898670284) (lf 1062958373106401292) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16174948529)) (node (node (lf 5570256915) (lf 102266661453876) (lf 5570256915) (lf 5570256915)) (node (lf 2023575) (lf 13960110160) (lf 2023575) (lf 2023575)) (node (lf 123709890863261) (lf 90170691190816) (lf 123709890863261) (lf 123709890863261)) (lf 14020088513050675216444)) (node (node (lf 846764701413228684) (lf 7896161310237346398232) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 5682227753418909384712) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 8781496940485470027802) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141303956119745)) (node (node (lf 99517413499013) (lf 1144050656337707128) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 9445723832432693313544) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 8191345257408394657840) (lf 15906726115) (lf 15906726115)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 12013633548) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 90169483231246) (lf 122609976533143) (lf 122609976533143)) (lf 1859763)) (node (node (lf 14429642887) (lf 138551351017536) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 990890334647713818) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 15839035428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131228)) (node (node (lf 105014166282383) (lf 109962706780188) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 8190993954647226564616) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676963) (lf 7674638256163890004000) (lf 15906676963) (lf 15906676963)) (lf 3178765)) (node (node (lf 1384489) (lf 9298167921729048674362) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 8781289767206029213708) (lf 1695883) (lf 1695883)) (node (lf 8855504637150434525356) (lf 8781641079862801956934) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260753))) (node (node (node (lf 756688309476966532) (lf 13423050780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080969475564880040) (lf 129754385711116) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1549291054145634328) (lf 1062939681542668302) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980549813)) (node (node (lf 10404369013426366930962) (lf 136354475212896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 1153019921904435236) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 130854501072956) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 35736342732825) (lf 9371954881531346681884) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 7305604282303086018568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012121219110) (lf 8781641058972081029152) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326235)) (node (node (lf 101716705222793) (lf 9298276011418640646208) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 6493947545257412608012) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 1071986468451106908) (lf 131407411994799) (lf 131407411994799)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 9298276029010826690656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192783) (lf 9445471633052583362572) (lf 62128917192783) (lf 62128917192783)) (lf 17248952559)) (node (node (lf 1171471) (lf 12886310976) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 1153019920428040206) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 1071986463216615438) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980599019)) (node (node (lf 51131384602653) (lf 900818891721572376) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697948) (lf 129757136781363) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 140753461313646) (lf 70925010214945) (lf 70925010214945)) (lf 70926621089857)) (node (node (lf 11208532131) (lf 117661167353942) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8117414143935113560072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711753897) (lf 1062970469345099812) (lf 16711753897) (lf 16711753897)) (lf 3440943))) (node (node (node (lf 1155205) (lf 1080969473014235200) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 806241099449761800) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 1062963870664622092) (lf 14698586323) (lf 14698586323)) (lf 958563)) (node (node (lf 2080579607) (lf 131953475846196) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 14765416540) (lf 3825541145) (lf 3825541145)) (node (lf 139103053652125) (lf 114359947362336) (lf 139103053652125) (lf 139103053652125)) (lf 141304224768189)) (node (node (lf 990895282651873420) (lf 9150548914451132366872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 7305541231908302716936) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214430625952) (lf 1062958374045925402) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482770504547611443392)) (node (node (lf 8412526037914533249156) (lf 9371954891426951331886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399305) (lf 1071986462813962248) (lf 14027399305) (lf 14027399305)) (node (lf 1126030764565946594) (lf 1071986465498316848) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (node (lf 1369155862660497448) (lf 806234502648332300) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553853078) (lf 114358739402766) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131109)) (node (node (lf 88520954929289) (lf 15302459492) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001394393243) (lf 806234503990509600) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 108863462883376) (lf 123710025162911) (lf 123710025162911)) (lf 9335178535360133824700)) (node (node (lf 105014032031887) (lf 6862999529118679597084) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744801) (lf 84671522357256) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789605) (lf 8781442900588476366880) (lf 15369789605) (lf 15369789605)) (lf 3293453)) (node (node (lf 10920724719606218145828) (lf 1008916280579457088) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712333) (lf 90169349013516) (lf 1712333) (lf 1712333)) (node (lf 1957999) (lf 8191345275000580702288) (lf 1957999) (lf 1957999)) (lf 3277145))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1482931) (lf 1071933685114978316) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 8191147080333092323342) (lf 6376104027) (lf 6376104027)) (lf 991351)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658900736126696767516) (lf 891816092325429308) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010329693) (lf 122059079008326) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516209176) (lf 1117002670025932840) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 581699) (lf 1062934183581794312) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1071986464424575008) (lf 16040911015) (lf 16040911015)) (lf 3244321)) (node (node (lf 6789194545579406164104) (lf 1117010368754810966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 8117261023746805940236) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 1153052362329292910) (lf 140203773255855) (lf 140203773255855)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1342130966965370914) (lf 8265105231896812109908) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027448519) (lf 8117288045344570212364) (lf 14027448519) (lf 14027448519)) (lf 9372026984762097385646)) (node (node (lf 1155085) (lf 123155906297886) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 1153057303689166860) (lf 64325524299813) (lf 64325524299813)) (node (lf 16846135515) (lf 8117459183229922230286) (lf 16846135515) (lf 16846135515)) (lf 2023655)) (node (node (lf 8043618171440365453450) (lf 774704908015468568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021037) (lf 990900775847247923) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 15839395920) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808625)) (node (node (lf 106113677893785) (lf 109962841129006) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369609349) (lf 9445453616455050592264) (lf 15369609349) (lf 15369609349)) (node (lf 15504023753) (lf 1062946280088928292) (lf 15504023753) (lf 15504023753)) (lf 3195173))) (node (node (node (lf 1335435) (lf 11678081070) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 8781442889593360089100) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175177937)) (node (node (lf 783713206178758790) (lf 16644407416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466535) (lf 16577232932) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 103364428267546) (lf 139103053766869) (lf 139103053766869)) (lf 17114816699)) (node (node (lf 103914386186381) (lf 9298023787849274884120) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 129757271711838) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 7674584209669826576410) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002353)) (node (node (lf 55528894308389) (lf 1008923975818674262) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575462789254) (lf 8117504215927661133832) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117024664419893416) (lf 7305757426680649449520) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 1135039056821846128) (lf 2617319431) (lf 2617319431)) (node (lf 855780697969049742) (lf 999897532694511624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 8781641047976964751372) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 10671562903) (lf 131953878499386) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 15972810803) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 140748226822176) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 52229017165839) (lf 900806797361922076) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 8781280757807751200776) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007331) (lf 8781641055673546145818) (lf 15504007331) (lf 15504007331)) (lf 3326211)) (node (node (lf 11745435815) (lf 1135017069340753972) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 6051171644292049518604) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 8117504250012521594950) (lf 139104396091621) (lf 139104396091621)) (lf 3195211))) (node (node (node (lf 1188963496369373188) (lf 139648178307096) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 132503030849705) (lf 846775145632071692) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967255) (lf 140747018862606) (lf 8120967255) (lf 8120967255)) (lf 7852564533)) (node (node (lf 101165338640520) (lf 136353669906516) (lf 101165338640520) (lf 101165338640520)) (node (lf 1126004372998078618) (lf 792723702357032996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612319) (lf 130853695766576) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985951)) (node (node (lf 7010483411371519295630) (lf 8264979100320919928860) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197728417) (lf 108860778528776) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876133) (lf 8117504229121800667168) (lf 1876133) (lf 1876133)) (lf 3260687)) (node (node (lf 11879653543) (lf 8855446067257749012544) (lf 11879653543) (lf 11879653543)) (node (lf 1941709) (lf 120955675049996) (lf 1941709) (lf 1941709)) (node (lf 62129856897071) (lf 9445732879214366670928) (lf 62129856897071) (lf 62129856897071)) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 9150593984532266614870) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 6493992581253686394892) (lf 14966972615) (lf 14966972615)) (lf 62129856716849)) (node (node (lf 147336437276676) (lf 105564391079976) (lf 147336437276676) (lf 147336437276676)) (node (lf 9002857885867424759972) (lf 1112479277443743758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 8191345238716696985614) (lf 14967070875) (lf 14967070875)) (lf 17249018101)) (node (node (lf 33537319477275) (lf 900806797093486616) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472877) (lf 1071965574978715718) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321697) (lf 15839494236) (lf 6510321697) (lf 6510321697)) (lf 70927023743041)) (node (node (lf 864779649745649816) (lf 1135006073687605300) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125358017413252) (lf 1062939681140015112) (lf 125358017413252) (lf 125358017413252)) (node (lf 16711999657) (lf 8781541981979301953572) (lf 16711999657) (lf 16711999657)) (lf 3162411))) (node (node (node (lf 872488965) (lf 1638467) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 806222407751811080) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966728) (lf 7674737324360576057356) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507057660081)) (node (node (lf 7600842271574514024582) (lf 125356003328046) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023615) (lf 12617932860) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 122056126218266) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469)) (node (node (lf 121506840682637) (lf 1117002668952191000) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341871) (lf 1153052358504087662) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 7674638252865355120666) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751841)) (node (node (lf 99517413499043) (lf 1117024660526923888) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512009) (lf 8191345235418162102280) (lf 13490512009) (lf 13490512009)) (node (lf 876643) (lf 1062958375522320432) (lf 876643) (lf 876643)) (lf 3309885))) (node (node (node (lf 9597689991) (lf 11543969816) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1153019920025387016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1071986463082397708) (lf 1761367) (lf 1761367)) (lf 2056403)) (node (node (lf 14429642899) (lf 125357211287616) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 806234503587856410) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 114360215797796) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527037)) (node (node (lf 105014166282395) (lf 810742501396086812) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241712) (lf 6493893499862860808200) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1603345245797105700) (lf 1062939682750627872) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3227913)) (node (node (lf 11745419399) (lf 8265006138411358617658) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 8117206980551277395980) (lf 1925325) (lf 1925325)) (node (lf 139104127393965) (lf 9445669823322025230406) (lf 139104127393965) (lf 139104127393965)) (lf 3178833))) (node (node (node (lf 1188972293469052932) (lf 98966515908636) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8855301943827497320616) (lf 1112510063635562508) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510256153) (lf 6493992582353198022670) (lf 6510256153) (lf 6510256153)) (lf 16712114357)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 999897534573559844) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 120958896275516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578824415)) (node (node (lf 8191210140627843072142) (lf 8855301932278463594524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 15838806024) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443547813) (lf 9445669802431304302624) (lf 16443547813) (lf 16443547813)) (lf 3195163)) (node (node (lf 11879653541) (lf 9150666030031676768320) (lf 11879653541) (lf 11879653541)) (node (lf 15906480269) (lf 140746884644876) (lf 15906480269) (lf 15906480269)) (node (lf 110620845065368920025317422) (lf 1062971572614840412) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 9150666047623862812768) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 8191093036038052151308) (lf 14966972559) (lf 14966972559)) (lf 141303419363565)) (node (node (lf 918828891447050372) (lf 131952670539816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 466983) (lf 999897533097164814) (lf 466983) (lf 466983)) (node (lf 1810525) (lf 1062971567380348942) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 51131384569883) (lf 1116987275789402136) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 1112519963803762768) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838161) (lf 140752387571806) (lf 8657838161) (lf 8657838161)) (lf 70926889525345)) (node (node (lf 1008911880453062808) (lf 1116998272247857216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736550504854511682) (lf 8117360100739585015816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16711983273) (lf 1062963872275234852) (lf 16711983273) (lf 16711983273)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 837761898996252712) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585039) (lf 806229004821676040) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080987069898670280) (lf 8781541968785162420236) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419117745)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 13959618640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 96767761055776) (lf 139103322218653) (lf 139103322218653)) (lf 14020102025498824769596)) (node (node (lf 990879889489084556) (lf 8265096191712208519192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114341567) (lf 6051162634893771505672) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 7674737332057157451802) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171700960)) (node (node (lf 6641602578041397330052) (lf 1144052855360962684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712329) (lf 1062971566977695752) (lf 1712329) (lf 1712329)) (node (lf 16846266603) (lf 1062970470150406192) (lf 16846266603) (lf 16846266603)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 13423018008) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688745) (lf 16577036300) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 96766553096206) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1728691)) (node (node (lf 1253401) (lf 139650862661696) (lf 1253401) (lf 1253401)) (node (lf 4094124059) (lf 999897533902471194) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862875) (lf 130852890460196) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131196)) (node (node (lf 122606352326799) (lf 1135001674567352348) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744829) (lf 1062927586511929352) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876195) (lf 8117360113933724549152) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 26940786663433) (lf 9371954898024021098554) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 9445372553860781031436) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 1062971571138445382) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293521))) (node (node (node (lf 900803497552822404) (lf 116558702215196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564863656) (lf 135805524869132) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1549304248956272664) (lf 7305703364793423233038) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16443547861)) (node (node (lf 10404369013426501148690) (lf 138553498501216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311925) (lf 891811144321777712) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 140750105870396) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 10625756950164884652056) (lf 9372026939125384740892) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933595480224) (lf 7674539163777948139528) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911075) (lf 9445723845626832846880) (lf 16040911075) (lf 16040911075)) (lf 3440927)) (node (node (lf 12416589993) (lf 9372062987713613070400) (lf 12416589993) (lf 12416589993)) (node (lf 7449747535) (lf 6936669403027247153164) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 1153051261743923292) (lf 140203773485231) (lf 140203773485231)) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 10201686040) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025444) (lf 9372063005305799114848) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1513271053890756686) (lf 7305703363693911605260) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175194321)) (node (node (lf 1216014782356905990) (lf 1638572) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515687) (lf 12013748250) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 1153051256509431822) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980599003)) (node (node (lf 51131384569869) (lf 8264952076524132401176) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 129757137002588) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212113) (lf 6936696432321592819738) (lf 123710025212113) (lf 123710025212113)) (lf 70926620958785)) (node (node (lf 15235063971) (lf 123158725492832) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 8781496930589865377800) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664420122824) (lf 8781641061171104284708) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3178801))) (node (node (node (lf 1351813) (lf 1116998270033264704) (lf 1351813) (lf 1351813)) (node (lf 131404458762415) (lf 1112485874110955528) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 8781587004781436207116) (lf 14295916691) (lf 14295916691)) (lf 111830139851395718072385586)) (node (node (lf 1677910023) (lf 138550545711156) (lf 1677910023) (lf 1677910023)) (node (lf 8120639529) (lf 14764925020) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 120957017227296) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139105067180253)) (node (node (lf 990895282853224588) (lf 8855446045267516456984) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 7674476113383164837896) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 8781541976481743814682) (lf 6913040483) (lf 6913040483)) (lf 9482761497348356702400)) (node (node (lf 8412526040113556504708) (lf 9372026949020989390894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 1153051256106778632) (lf 745551) (lf 745551)) (node (lf 132507057873125) (lf 8117459208518689669180) (lf 132507057873125) (lf 132507057873125)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667154990) (lf 792710503654096908) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076798001593970114710) (lf 120955809267726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061)) (node (node (lf 101715631349897) (lf 16107765872) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 1112503467907874848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862863) (lf 114361021104176) (lf 140202833862863) (lf 140202833862863)) (lf 9445872510601273245884)) (node (node (lf 122606218076303) (lf 7084360458003596869660) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557171377) (lf 87970057289736) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 7305757417884556427296) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 10920724715757726105608) (lf 1035937878343729216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832771277) (lf 96766418878476) (lf 14832771277) (lf 14832771277)) (node (lf 62129856929895) (lf 8781641085360360095824) (lf 62129856929895) (lf 62129856929895)) (lf 3195229))) (node (node (node (lf 900812294652502148) (lf 136349911810076) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1532083) (lf 1112519959240359948) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 1062946278612533262) (lf 6241869851) (lf 6241869851)) (lf 1040503)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557187741) (lf 990895284127760444) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 15839313990) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 88521357631641) (lf 1135017068535447592) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867593) (lf 9445426594857286320136) (lf 14295867593) (lf 14295867593)) (node (lf 15503777959) (lf 9445804910420125663264) (lf 15503777959) (lf 15503777959)) (lf 3277089)) (node (node (lf 163831125229602) (lf 1144031966519083094) (lf 163831125229602) (lf 163831125229602)) (node (lf 5302181903) (lf 8191048000041778364428) (lf 5302181903) (lf 5302181903)) (lf 9372026984762366017742) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 9150548947436481200212) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 1062937482385162252) (lf 14966989007) (lf 14966989007)) (lf 1974385)) (node (node (lf 147336437276676) (lf 139648580960286) (lf 147336437276676) (lf 147336437276676)) (node (lf 103916265447589) (lf 12013649934) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 8191246159524894654478) (lf 14832853147) (lf 14832853147)) (lf 2023639)) (node (node (lf 8043618172539877081226) (lf 6862891440528599253016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021021) (lf 990900781685899334) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 130855843250256) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808609)) (node (node (lf 123705863938201) (lf 1080959579624177710) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369674885) (lf 6493992579054663139336) (lf 15369674885) (lf 15369674885)) (node (lf 15504023721) (lf 8117414159328276348964) (lf 15504023721) (lf 15504023721)) (lf 3227941))) (node (node (node (lf 1335443) (lf 12080734260) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 9372081032898448162936) (lf 3288719399) (lf 3288719399)) (node (lf 184725470445649) (lf 7305757406889440149516) (lf 184725470445649) (lf 184725470445649)) (lf 16175177905)) (node (node (lf 927828394254614662) (lf 17047060606) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466519) (lf 11811577904) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 108861986488346) (lf 121510733455517) (lf 121510733455517)) (lf 16846250171)) (node (node (lf 121506572230797) (lf 963880281621315608) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 1071978769118249054) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490593) (lf 8117306067439661121562) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002337)) (node (node (lf 10773132748219717271556) (lf 1080987067414872160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575865442438) (lf 8191291192222633558024) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1117024664285675688) (lf 7674737344151785357360) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 1135043454868357240) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410598) (lf 135805524836360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 9445723834631716569100) (lf 14832804051) (lf 14832804051)) (lf 2007219)) (node (node (lf 10268893319) (lf 138550948364346) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 15973376110) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 96768029491236) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653501)) (node (node (lf 52228882915343) (lf 6420223628153316507676) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567473) (lf 9445363544462503018504) (lf 70922862567473) (lf 70922862567473)) (node (lf 1053968771944571042) (lf 1062971568185655322) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3547567)) (node (node (lf 15503532199) (lf 9298167918430513791028) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 6493893502061884063756) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057823917) (lf 8191291226307494019142) (lf 132507057823917) (lf 132507057823917)) (lf 3244363))) (node (node (node (lf 1188972292462395396) (lf 86871887822876) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607919) (lf 1112492471449255948) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 7305604285601620901902) (lf 6510272537) (lf 6510272537)) (lf 16980582645)) (node (node (lf 828750302635278472) (lf 123159664394326) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 846775147242684452) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 140749300564016) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 8191075032088930599054) (lf 9150422815860589019164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 114358336749576) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 8191291205416773091360) (lf 16443613413) (lf 16443613413)) (lf 3293455)) (node (node (lf 11342766217) (lf 9150593972437638709312) (lf 11342766217) (lf 11342766217)) (node (lf 1679501) (lf 122055186694156) (lf 1679501) (lf 1679501)) (node (lf 69826572574767) (lf 1071986467645800528) (lf 69826572574767) (lf 69826572574767)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 130304812916909) (lf 9371954913417183887446) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714439) (lf 7305649320498383061004) (lf 16040714439) (lf 16040714439)) (lf 70926083956785)) (node (node (lf 112711552966797) (lf 13423149096) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925874) (lf 846775145766289422) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569883) (lf 1062970467868704782) (lf 14698569883) (lf 14698569883)) (lf 17249018041)) (node (node (lf 51129505521691) (lf 109962706747416) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472861) (lf 1153030368271532102) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 130856648556636) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 1008894837821505688) (lf 864793394579767354) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125358554284164) (lf 8781388844198808289288) (lf 125358554284164) (lf 125358554284164)) (node (lf 15503794345) (lf 9445624768634053771300) (lf 15503794345) (lf 15503794345)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 1112467182413004808) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322191048) (lf 8117459182130410602508) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17248952529)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 13289021510) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 15838953498) (lf 123709890928797) (lf 123709890928797)) (lf 14020102025499227619388)) (node (node (lf 121508719763613) (lf 1135017067461705752) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 5239505895649074839560) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 1062946279417839642) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751809)) (node (node (lf 95119098552453) (lf 1144046258291196016) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027399367) (lf 1062970467466051592) (lf 14027399367) (lf 14027399367)) (node (lf 1007723) (lf 8781541988576371720240) (lf 1007723) (lf 1007723)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 95667712540696) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1153057303420731400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054855) (lf 1153051256375214092) (lf 6376054855) (lf 6376054855)) (lf 2056371)) (node (node (lf 10671546503) (lf 131954281152576) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 891811142845382682) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 120957285662756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664395965)) (node (node (lf 122606352326811) (lf 837764099160358940) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268019740704) (lf 7305550239107557474312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 195719848542244) (lf 8781388857392947822624) (lf 195719848542244) (lf 195719848542244)) (lf 3293449)) (node (node (lf 15503581351) (lf 1008916280176803898) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 8190993956846249820172) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 8191345269503022563398) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211601))) (node (node (node (lf 92919001325703) (lf 102265050841116) (lf 92919001325703) (lf 92919001325703)) (node (lf 1080961229026328744) (lf 999897532962947084) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120868889) (lf 7305649321597894688782) (lf 8120868889) (lf 8120868889)) (lf 16980549861)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 135805525065764) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 122058407919676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824383)) (node (node (lf 1318945) (lf 9298023790048298139676) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 130851011411976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 8191345248612301635616) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 12416524453) (lf 9298239982621621616704) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 8781650099156684619868) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9298240000213807661152) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 1062939681408450572) (lf 16040714383) (lf 16040714383)) (lf 132507192107217)) (node (node (lf 918828892453707914) (lf 11678351406) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123072213014) (lf 129754385727502) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 8781650056275731136526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389615675)) (node (node (lf 33537319477261) (lf 8264925054926368129048) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084401006900703232156) (lf 1153057308252569680) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510223393) (lf 15973843054) (lf 6510223393) (lf 6510223393)) (lf 70926889525313)) (node (node (lf 1335331) (lf 1135012670757371968) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 8191147077034557440008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369576617) (lf 8781587017975575740452) (lf 15369576617) (lf 15369576617)) (lf 3326251))) (node (node (node (lf 1122437) (lf 837768496066019380) (lf 1122437) (lf 1122437)) (node (lf 91277957943850287122137102) (lf 806234502379896840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898653896) (lf 9445624755439914237964) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9445818464107209818288)) (node (node (lf 14161240211) (lf 13423247412) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 16577593424) (lf 4362543145) (lf 4362543145)) (node (lf 121510330736797) (lf 103364830920736) (lf 121510330736797) (lf 121510330736797)) (lf 141304224768237)) (node (node (lf 990895282853224602) (lf 9150539907251877609496) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 6493884492663606050824) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005126304) (lf 8117459189826991996954) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9482770506747171700928)) (node (node (lf 8412526040113757855906) (lf 963880283097710638) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399305) (lf 8781650052977196253192) (lf 14027399305) (lf 14027399305)) (node (lf 16040943843) (lf 8781641067768174051376) (lf 16040943843) (lf 16040943843)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 806229005090111500) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 103363622961166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9224480056518695862450)) (node (node (lf 1677910025) (lf 14362935382) (lf 1677910025) (lf 1677910025)) (node (lf 105016045559963) (lf 129754385825818) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 140748495257636) (lf 123710025195679) (lf 123710025195679)) (lf 9445872513900345000124)) (node (node (lf 122608365609119) (lf 7084333436405832597532) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691323553) (lf 8781289765007005958152) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789605) (lf 8191147090228696973344) (lf 15369789605) (lf 15369789605)) (lf 3244301)) (node (node (lf 26940786647049) (lf 9372026955618059157562) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925259) (lf 84671790792716) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 8781650087062056714310) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342673))) (node (node (node (lf 900812293645844612) (lf 117658213859356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 417827) (lf 1071933684510515212) (lf 417827) (lf 417827)) (node (lf 1549304248956256280) (lf 7674638246268285353998) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16443547829)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311901) (lf 1112503468981616688) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 114362497499206) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 10625756967207516225564) (lf 9372062967922403770396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933327044768) (lf 8117261021547782684680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007367) (lf 1062971568588308512) (lf 15504007367) (lf 15504007367)) (lf 3178785)) (node (node (lf 11879653513) (lf 1008923977697722454) (lf 11879653513) (lf 11879653513)) (node (lf 5436465167) (lf 7305604284502109274124) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452495) (lf 1071986468585324638) (lf 140203773452495) (lf 140203773452495)) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 9372081019704308629600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184724396580942) (lf 8117360102938608271372) (lf 184724396580942) (lf 184724396580942)) (lf 16175194289)) (node (node (lf 1216014783430647814) (lf 14362706006) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515671) (lf 12013797408) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 87971265249306) (lf 123709890978005) (lf 123709890978005)) (lf 16980598971)) (node (node (lf 88521223397517) (lf 7084387477402337886232) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298010295745849426076) (lf 1071977669606621276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 7674566195271317061658) (lf 141302345490653) (lf 141302345490653)) (lf 70926084087873)) (node (node (lf 15235080355) (lf 136352865026168) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865450695) (lf 8117459179931387346952) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1117024664420122792) (lf 1062971568856743972) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3211569))) (node (node (node (lf 1105927) (lf 1135012668542779456) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 846775145363636232) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 9445669791436188024844) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 5838675991) (lf 105565599039546) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 14899634270) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 122056528871456) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067049149)) (node (node (lf 1302559) (lf 9150593950447406153752) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 8117197971152999383048) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 8191291202118238208026) (lf 7181492323) (lf 7181492323)) (lf 3162371)) (node (node (lf 8412526040113757855876) (lf 8264979113515059462196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 9445804897225986129928) (lf 876623) (lf 876623)) (node (lf 132507057873069) (lf 8191246184813662093372) (lf 132507057873069) (lf 132507057873069)) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667154984) (lf 806241099718197260) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6510272597) (lf 122055320911886) (lf 6510272597) (lf 6510272597)) (lf 8389566565)) (node (node (lf 828750302635278472) (lf 16644636792) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 1112519960582537248) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 120958090969136) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 122608365592731) (lf 9297969746852769595420) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557171361) (lf 90169080578056) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941733) (lf 8117414157129253093408) (lf 1941733) (lf 1941733)) (lf 3162383)) (node (node (lf 97318121824421) (lf 1117002671636545600) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906513101) (lf 103363488743436) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574827) (lf 9445723872015111913552) (lf 69826572574827) (lf 69826572574827)) (lf 3277149))) (node (node (node (lf 1155211) (lf 138548935098396) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1152998479011143692) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 8781442890692871716878) (lf 6376087579) (lf 6376087579)) (lf 974951)) (node (node (lf 6862900449933387776138) (lf 138555109113976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472891) (lf 1071960077420576828) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338129) (lf 130855172161606) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 106113677910173) (lf 1144024267790204968) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369674953) (lf 6493974564656153624584) (lf 15369674953) (lf 15369674953)) (node (lf 131407143526599) (lf 7305703376888051138596) (lf 131407143526599) (lf 131407143526599)) (lf 3293473)) (node (node (lf 163834346455074) (lf 1080987069293920352) (lf 163834346455074) (lf 163834346455074)) (node (lf 7449862223) (lf 1062934183850229772) (lf 7449862223) (lf 7449862223)) (lf 9372026984762366017710) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 9150593983432754987092) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8781370831999322030092) (lf 16040730831) (lf 16040730831)) (lf 70926084202577)) (node (node (lf 17985282052) (lf 95668786282536) (lf 17985282052) (lf 17985282052)) (node (lf 134702591025317) (lf 806229005224329230) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 1062958373240619022) (lf 14967070931) (lf 14967070931)) (lf 2039929)) (node (node (lf 1286173) (lf 7084252369413516525592) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 990900777659367494) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 140751448047696) (lf 6510321745) (lf 6510321745)) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 837768498280611892) (lf 123708011454621) (lf 123708011454621)) (node (lf 125358554317000) (lf 7674584199774221926408) (lf 125358554317000) (lf 125358554317000)) (node (lf 16175128745) (lf 8191246171619522560036) (lf 16175128745) (lf 16175128745)) (lf 3375401))) (node (node (node (lf 729663413244969092) (lf 12483387450) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 4228259887) (lf 806221308240166920) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 8117414146134136815628) (lf 123709085573321) (lf 123709085573321)) (lf 141303419347153)) (node (node (lf 927837190347636870) (lf 105564793733166) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564839) (lf 12013928496) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 114359544709146) (lf 139103053766813) (lf 139103053766813)) (lf 16846119099)) (node (node (lf 121508719730843) (lf 1008916277895102488) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341807) (lf 1112519964743286878) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474257) (lf 9445471640749164757018) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002305)) (node (node (lf 10773348921001831055364) (lf 1117015864433901664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 1062963870396186632) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 8117459201921619902512) (lf 1925227) (lf 1925227)) (lf 3522871))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (node (lf 1071953480082833550) (lf 1071955126732570632) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482325) (lf 1062971567246131212) (lf 16443482325) (lf 16443482325)) (lf 2023651)) (node (node (lf 14429659287) (lf 13423345728) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 15972884590) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 103365099356196) (lf 53332690001951) (lf 53332690001951)) (lf 141304224522429)) (node (node (lf 86441664369572614550798358) (lf 7084306414808068325404) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 70922862567457) (lf 78074452492296) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 11745419427) (lf 9371954894725486215220) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 6936615359831718608908) (lf 1695949) (lf 1695949)) (node (lf 139104396091565) (lf 1062963874556936262) (lf 139104396091565) (lf 139104396091565)) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 92369446043676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751766697) (lf 891811141905858572) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885273) (lf 1062934183984447502) (lf 8120885273) (lf 8120885273)) (lf 16712114405)) (node (node (lf 101165808427144) (lf 125358687682646) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026805) (lf 891811143516471332) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 108864268189756) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 9297996768450533867548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 120955406614536) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 1062963872006799392) (lf 134706081079461) (lf 134706081079461)) (lf 3326223)) (node (node (lf 101716705222821) (lf 9298167925027583557696) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 15838838796) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 1153051260938616912) (lf 69826438324327) (lf 69826438324327)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 9372026971011221946454) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 7674584201973245181964) (lf 13893165199) (lf 13893165199)) (lf 13577380161132323012656)) (node (node (lf 774704907278172292) (lf 117659019165736) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 891811142040076302) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846119067) (lf 8781641049076476379150) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284664)) (node (node (lf 33537051025421) (lf 954857689203769368) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 1112511167710609488) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 15839510622) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590897)) (node (node (lf 1008911880453079196) (lf 1135009372222488634) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125358554316932) (lf 7305703361494888349704) (lf 125358554316932) (lf 125358554316932)) (node (lf 16712081637) (lf 8117504231320823922724) (lf 16712081637) (lf 16712081637)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 15301959780) (lf 2483134469) (lf 2483134469)) (node (lf 7449468943) (lf 12013600776) (lf 7449468943) (lf 7449468943)) (node (lf 1080978823360118984) (lf 8191246158425383026700) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17248952497)) (node (node (lf 1812127763) (lf 138550143057966) (lf 1812127763) (lf 1812127763)) (node (lf 2023591) (lf 13959299123) (lf 2023591) (lf 2023591)) (node (lf 139103322218701) (lf 130852219371546) (lf 139103322218701) (lf 139103322218701)) (lf 14020102025499227422780)) (node (node (lf 121508719730829) (lf 1144024266716463128) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 76974940848136) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 8117414153830718210074) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 1135043457082949752) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 8781641045777941495816) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 8117504237917893689392) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 102264782405656) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 806222408020246540) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 87970459942926) (lf 122609976631495) (lf 122609976631495)) (lf 1859795)) (node (node (lf 14429708439) (lf 136352327729216) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 1112503467505221658) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 122056797306916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104127525053)) (node (node (lf 88521357582479) (lf 864785696924631068) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421873) (lf 8117206978352254140424) (lf 106115691421873) (lf 106115691421873)) (node (lf 195720855199780) (lf 9445471644047699640352) (lf 195720855199780) (lf 195720855199780)) (lf 3326217)) (node (node (lf 8486285992611741450374) (lf 1135017069743407162) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 1062927586780364812) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 1062970471626801222) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244369))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (node (lf 1080969475564880044) (lf 1112511163147206668) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120967193) (lf 8191093037137563779086) (lf 8120967193) (lf 8120967193)) (lf 16980549845)) (node (node (lf 10404369013426501156891) (lf 131956428636256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860085) (lf 1071955128611618852) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 15839232060) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140203773386943)) (node (node (lf 35736342749213) (lf 9150593952646429409308) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545776) (lf 140746616209416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 1062970469076664352) (lf 61029808365639) (lf 61029808365639)) (lf 3293467)) (node (node (lf 11342749833) (lf 9372026958916594040896) (lf 11342749833) (lf 11342749833)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 9445732885811436437596) (lf 140203907735727) (lf 140203907735727)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 9372026976508780085344) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 8781388846397831544844) (lf 1712209) (lf 1712209)) (lf 132507192107185)) (node (node (lf 7527046286980775231620) (lf 12483657786) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515699) (lf 1071955127135223822) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 9445732842930482954254) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114833147)) (node (node (lf 51129505521677) (lf 7084360455804573614104) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697964) (lf 999920075568562268) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838113) (lf 17181802624) (lf 8657838113) (lf 8657838113)) (lf 70926621089889)) (node (node (lf 303139) (lf 1144019870012129344) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 1062946278209880072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16174882985) (lf 8191345250811324891172) (lf 16174882985) (lf 16174882985)) (lf 3359023))) (node (node (node (lf 11074117765) (lf 963869285632622644) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 1112479277041090568) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 8191291194421656813580) (lf 14430150867) (lf 14430150867)) (lf 1007733)) (node (node (lf 945853788618670227) (lf 123157382692916) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120705081) (lf 14764703795) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 108862389141536) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768221)) (node (node (lf 8117414157133615939724) (lf 8265105198911463276568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 6936606350433440595976) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564843680) (lf 8191246166121964421146) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770506746634698944)) (node (node (lf 8412490009117514285188) (lf 1008916279371497518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646729) (lf 9445732839631948070920) (lf 1646729) (lf 1646729)) (node (lf 16846282987) (lf 1062971569662050352) (lf 16846282987) (lf 16846282987)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 1112473779751305228) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 108861181181966) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389599349)) (node (node (lf 2214797321) (lf 15034024032) (lf 2214797321) (lf 2214797321)) (node (lf 138001528627387) (lf 1071955127940530202) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 103365904662576) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513899808129212)) (node (node (lf 87421577519247) (lf 8855220867485170778140) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744817) (lf 9445372551661757775880) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 1062946279820492832) (lf 130307497681061) (lf 130307497681061)) (lf 3260685)) (node (node (lf 31338833158153) (lf 963880284305670208) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398220938) (lf 87970325725196) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 9298240007367613317292) (lf 1071986466974711878) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227993))) (node (node (node (lf 7379454317793297612932) (lf 123155772080156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 1071955127001006092) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 8117360104038119899150) (lf 1794139) (lf 1794139)) (lf 16443416757)) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 1112510066051481648) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 120959567364166) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 10625756967207516225560) (lf 963880282695057448) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602263833815416992) (lf 8191047997842755108872) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911047) (lf 9445732852826087604256) (lf 16040911047) (lf 16040911047)) (lf 3211553)) (node (node (lf 12416524425) (lf 1080981571735781462) (lf 12416524425) (lf 12416524425)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 1153051261878141022) (lf 140203773452463) (lf 140203773452463)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 9298276037806919712880) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322766) (lf 8191147079233580695564) (lf 184725470322766) (lf 184725470322766)) (lf 141303419363505)) (node (node (lf 1216014783430770703) (lf 15033794656) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023609) (lf 16577200160) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 90170288537626) (lf 139103322218715) (lf 139103322218715)) (lf 17114816747)) (node (node (lf 103914654638235) (lf 900822190256504856) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808193998979228) (lf 1112519964609069148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 8117288053041151606810) (lf 123710025212065) (lf 123710025212065)) (lf 116061638510497148122693696)) (node (node (lf 1017911383462019235) (lf 1008922876307046484) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 963883583378350214) (lf 8191246156226359771144) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1080990369708572840) (lf 1071986464693010468) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 1144037459110920259) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 891811141637423112) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8191345237617185357836) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 5838725143) (lf 13423296570) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 1933491) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 15839002656) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224719085)) (node (node (lf 18144022454287) (lf 9298167903037351002136) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 8190984947447971807240) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 8781587012478017601562) (lf 15504023779) (lf 15504023779)) (lf 3293443)) (node (node (lf 3154452519) (lf 8265006135112823734324) (lf 3154452519) (lf 3154452519)) (node (lf 745539) (lf 78074720927756) (lf 745539) (lf 745539)) (node (lf 130307900350637) (lf 8781541995173441486908) (lf 130307900350637) (lf 130307900350637)) (lf 3342663))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 792710508217499660) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885333) (lf 15838855182) (lf 8120885333) (lf 8120885333)) (lf 8389566517)) (node (node (lf 87971199107208) (lf 16913072252) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224227824150620029082) (lf 1153057305031344160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 122057602613296) (lf 140202699612375) (lf 140202699612375)) (lf 70927023726687)) (node (node (lf 122606218043535) (lf 7084387479601361141788) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557105825) (lf 96766150443016) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 1062958374448578592) (lf 15906676901) (lf 15906676901)) (lf 3211535)) (node (node (lf 11342766245) (lf 1135017070146060352) (lf 11342766245) (lf 11342766245)) (node (lf 14027432077) (lf 108861046964236) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929839) (lf 1062971571809534032) (lf 62129856929839) (lf 62129856929839)) (lf 3342685))) (node (node (node (lf 1171595) (lf 102265185058846) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 1153019920293822476) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 7305757407988951777294) (lf 14967087323) (lf 14967087323)) (lf 2040055)) (node (node (lf 8043492070650799079562) (lf 139654620758136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399665325) (lf 936857586157355078) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 120960238452816) (lf 8657838175) (lf 8657838175)) (lf 70927023841393)) (node (node (lf 123705863954589) (lf 9371954888128416448552) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295834757) (lf 8117288043145546956808) (lf 14295834757) (lf 14295834757)) (node (lf 9076870067985174806694) (lf 7674638258362913259556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241)) (node (node (lf 163834346553390) (lf 1117015866312949856) (lf 163834346553390) (lf 163834346553390)) (node (lf 6375989263) (lf 6936696424625011425292) (lf 6375989263) (lf 6375989263)) (lf 8855513644349823500462) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p25996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cba5f9cd1b17fe2fcc0868c269a37346c08481171a5d346e6ae81111a353cde3a4875390161d4a79ac34919e53cce01d838a9c0b09ec7024f3188fe12f2797c0ff003a0292796c6a10de9347e1988f2d02d52fe606b806297db2fb408a810b02322fe25f6cd1f0236044c5f64d1f9806043c68f42df84f60b7a796c29d06d93cae23f8131097d3ca62b181b89e4f2f84792c11b19fd3c8e21b86549e431a341594f1f81e2002c1004f1d85a6350278dc01f036d3c6606b885097ef042c5fb4f17844604f40544ed182163b4278ac0c31d113c4e4668429118d3c4606b80689e1f050428080d702e53c3624b8f0b9d9a1f32730c3e11cc11d2e163836d0552038a035c8030e9601a6035800100d139e61ec8e789e130aa41b64e619cc212ea783c447088a3bda782c7570ef605e2730c447088a3be248ec6851cc1186e30d842a922f245c177891c9e070ecc2164f018386091222bc07f1d5213a4052843708ad0b7613d82dc9dff18b421547698ed220243ba4efd8096391273bc47f1ced3bee025803100e91dfe3d6877e9df33bdc1eb4e5f8d0a397a77bc5b70b6a195277ac1531d3d3bce3558dce815301fc0544ef1868605d2761cec305a61e443b680ee9ddf0da4159868d0e753bb609e81749dd70fc46e94ee99dce37241fe8dc49dcf0fcc1f88dd49dcb0f6c294842c9d3f149474f46ef8dde13b2771c3db0a520ed42164ee18dca180276fc6650db13b7633786549db71a7416e4e7b806202423c5ce7b0f153b6627c84989d870ef47614ed78a5a10c276ac1d518193b4e29084308f531fdc3d44ed185a60be23adc7ad0eb51dee3fb877a9d9f1e2c404879a9d9b202c3ed445780a6115a765c4871d931a1422b4ec780fe3abc00980a49d8b14542124ec385a607fa760c47f09d93afe23f86e50a3a13b275ec51908493aee33786d29d6701f47594eb987ca00e475bc56307153ad603f8eb380960292758c11501113abe1f4807f1d5b04ac0484eab8056021a12ec42504ba1e7c3e94ea98d0a1a042784ea78d0a1a042734ea58c3a17fa751c02b00c91db63fb876c9d43187c3004e9f8dca13b2360c03500ed1ae635c86c10ca93a7602883ab07413a6e0e682449d330814134436986b20da41594e9784fe09f40134e958a0e14546b64e9381b601ca748c57707520e82747c2d3112d1e7e3f5879e9d1b054c2744e8b8faa1f7c20e83bb092d378e7458de309fa141c6f74de39d16377427a8de29d1713fc28985091bb13a2603a807305960382743c14f02a20aca742c03507153a0e28784249d0300ec1c644ef85960392275c4ef079a13aa73fc3cf07a613a2728c0cb08a9211634083391ca11bd634086f490830c0c34e86d28d271a4c33d86ff0bca1b8241dc27905820a3241cc8391076211438a88409cfb018c3aec75d1cf720243a34e798c5a10c273bc51f097d39d601f8e73810e1d4c405874900c51f263e483c49ce3021c737c41d1cdb1d6c3d687d48d1f19fc3474e6b810e1d540328e6990061d2a733c2d3104d38ae33f8e2a9ccb0b3c7154813902a204a731c47d028a03b2730c0cf1cbf10dc22b48218f76200c3b04805900a208272ec33b0485396e5f48e59821232ba2a8c5510ca9395e2b986549cab192c36a47a1867a17fa3c3c1d9052a1e843c34e538d021a5c378484384f20c1c15e8671051920f60a28c9c907320f4388870f107120f6421871910792016040807f09ba05923d8c7b10cdb201c40242918cda1b520b4c279052105960b282a902d1328e40587768f67328c0888cea8e8b1d143d94e518d461bd2727c1171939393633a828e922704440848cba851709e4145428f84f20a3a487c12d0da5092634b86f2848f091c15382488db7244c234890e839f06640e746d7890a03fa144c279051118fe36d863f0dad392e13d869d05c11ebe34280c7086e115216dc27b05b50dde33786d8869b0c8c1a682950f421eba073c63f0c96112206fc0e7053a037a1b9c37705320dca724c9e9142e1c6450d4a1f93d6287c3808a2086cf04ac01c809086af0d9c1ab82b29c8f01f410a83eb006e024a700c2a706dd24f601c8e008f3308d414a8799100e1e9249cc07d00720f94049493392660aa437b4937858a0b2c0c84935840e024a499c68108aa192c378445d926624d449c845d127924ce498893708be24ca498c46308d224c2722c07f014d390e06784e5067e115432586f49c8300bc04382590ea6202c3ce4e0780fe0294053807500e6033c19d82cb1c0d383603e8e0c9c7f20243c547dd8eae1e4e3fb87dc8e831d043c94e3d8b5e0f5a71dc62b086138e624386548f1b202c3c64e37845a0272707ce0f0f1938d6204842e9c67122c1eb4e0b805e382c0434e31880e186c2174e2f83aa01140324e2d8b5208ac0fe4e2b8cca1a3a714c01f0032389e0fa80749c4b0b1c1ba4801901e20023dbc8090f6d1e8640a87a09c471e2c40487509c43011c04e4e1f83de01d2704c33f0d2e382270ec09d1c370ef40fe4e198ea2385e404875c9c2b03641594e1390121da2708c76b1c1f202c3af4e0d87be024a705c1a70eaa1e164018784886b1024053443388660f1c21a4e098d02137439286f49c0f1a0c0e282b29c0b0ce435182de9c0710540554e0187ca0e2a6ffc2c7030603826fec1cd0afd37ee0f981e3056506b60d481ad004d) (q (ReplayFast.packedGroup 6 0x211a819c143013540c606f88529c33026c70c8084a05f16bc7c7c0811f1d40b6260810320570cdc40150298ad23eda7b6c0d71ed93a462068e90a04f157449e4e1d8452065c70e50258062024239fc7410e7d408e1f58215006e025a7a6c5af1e9940862bd83a29ffb19ac7fe501f87c615747424fa180663e8280ec3ff028a027a80dc15308263ad280cc415014e3a1c75a50178a5612fa7b4c4151ed140562d990138b621952808c67502d1403e1cb82230ada17fa806c6a90929402e22683949eef16a40cb8f76a0133ba432a85b307ad3fce03f84150c2216bc2af8ff2a00f16a43e0500587c60f5a7fcc3e31ff1400e2d7840d0c223d8a7efc3ff1fbd3ffe7ff8654a003066c7ffc5750a893ff6161868e9ff700940db4ff98ad23cca7f0c1d51fc23ce27fbc2c305193fd61cb88211c413fce7ae8fe49fe3075479bceab1e6e3a8a7f7c6bb0ca93fb60a480aa9fd7123432a4fe99e6e021a7f3cf5b047a029c0a8814f1d0e37ec1b282708fe71fcc3ec854a9fcb0f9c2e686c91dd20f5a7f1c33510053b7621c8edc9f6f16bc1048fb69fc33cdc7554fdf828a026a7eec7511c2e3f0a7edc5cd0d763d7432a4f9d806a3e727ecc6bf0ca93f5e1f38fd58d861732498c7590ea21d0470b89309fa700bc0cb808b1c4638b27e8cfc30ebe3f3e3a980889f9b0afc33b828c9f97083c49c4edd8d363b727e4c75101153f1e01d8569071d3f1634b86f88ab70ce435186f88aa3156c2a84fc384523882390c7210da93f06200822f1ead3efe1e383cf0ba13ef6052805305653eee21b84549f7316bc7dbc6170ba13e062008f809f6b16bc30885d09f67104c276483b8cee20ea7d8c479092d385606d8e149f2311e47c84faf8eb602127d6c6251f57157c2e84fa98cde1b527d3c445071d3e963db87469f470f8c312855d0ba13e860f780709f3f10ec05b4f9d875601440394f7f8c32202c3728f7e9f371b942734f999c2e026a7cbc76d0ec6026a7cac19703f93e4e2bb839c9f2313d424b4f8f882238ca7c6c73d0e8e01927c5c7af073d3e263a387b707293e1e00980a49f0b07f43ca87c89f070f9401c80909f0300fc71b4f7f87a617ea7aec19b1eb93df63f583a900260e327bdc64b1d913de60fa82709eef08bc0fe43998ada112c1cc456b8ab215ac32a4f758916202a7b9c0d903c13dbe709847b1ede03b27b8ce1308f603c47b7c00d0e853db601f80629d5b0d547564f6b805602127b4c23d1c893d9e2268e069ecb10347b1c5770bfd3d8601f809a9ebf08f40544f5d8aaa15cc2a24f5b847a3d6620a80a89eaf00fc04e4ef5881e015c0554ee7810e000404e4edf8d460ce416e4edb845a388275fc1451cc63a7e003809a9d2315dc1d041f180ae1faa0f0c1e103e20aca703c0470729346e2078057014924d601f87511267385c04e4931813a00240fe481987c23a1215cc02b0571115e2098456902b012c703480f87de107a405c4111d3d202620a8ef48ddf104437748078d0224ca370c07d12691a2623789308ae319f42b846798cf21a2233dc67b0dc10e661bc839887270de41c9439786f20e5a1cac3790729200e13d8eda8fef1fbc76f47f18826346a3f7c3ef1dcd1fae2068e908fc3104475f4295900e0a523d6c8070fe100463d680108f2b1eb43ca47718f5a1dc23b3c7ad0ecd1f0640587c08f07202c3c147d9901e1fba3cbc8150f2d1f5e3f588188f571fac3d547c78fee1f623e2c8030fad1eee40187ba8e8720243a1473d90121cf23e1c8090fc10f163e283c48f831f0c1e247a58f8e0f123a1c7c107890a563d2829480231d0c008473f8e7e004239ec73d00213d5608e8091079203fa710c3fb1c41399633f8e648d270cac3494e51887e3942124c68104911b5e04086d69c871a0472141018102040207ec08101f9040e0408102820b020408240a380fe028a701c07f1c0502ae03f80aa8de31a0437842e384f60b8a170c27b05c11be634086f88de71a0437940ff810203fa04ac07d0129025e03e8096811f01f404746f78d021bda05bc27f016d0a3613c828c9bfb1a0c6fe457f8d0615fa0cfc27d033d029603f80a4886b01fc21a409380fa024a048c07d0121114e342845288b71a1422d44558d0a115222cc68508b1029e20a80a69ea7102475a47e78fee1f9a7a8c5750ca93d3e01d83e1088e15ac1c74f4d881a0f5a774c4831dd13d2e03f81490dae063c00e80b306aa0d940518f49846e0aca3fcc7eb0ff13d1e2a985610ca93d1636f85ec9d1b104c23f851f1d193d0e20a823d0bfd3ab61b28eac817b011c1bc87490ebe1ee40318065013602741ca80bd065206fc15c4f418e921d7c031809b01a604f40c64ead809a3ab279fc355047609c2756c04f05651e1e03e83e91d590ae6751806305721e1a79ec41108fe147c2744e7b80fa0fa40958e7a9e771184031474f8f5a1d3a1b3c3e100fa0d9a03dc1f500f301e4009807a9e730114751480181ae142c0bc47a3808a2fe231dc2950c7620043d14ec387763b0a0dec1ed056506d60de80190369029e03f8055047e029a797c15705653ba624086549dbf3ba41fb83f91bc134760fb82b297ef347408a8bf69a3b30040878d1c8f6b1d043b747a7852a1ed43d34ca38e6e3b7c39c476b90161daa3edcca30fb535762d285a30a7e15fa697c3d90711346e03f848b02b6) (ReplayFast.packedGroup 6 0x136446b404187ea31841f78cfd158a01048858b6c8f33449c044432787523cca020c02b010e1d4c3e687570ef61d5473487590e820fbc67e83f518c2015c5618ac7064e0104660432787ea31841f78cfd082e0fc48b2817782a6346a021c3a91ff1010628a80d717f2109403480090082010c1f683bd03fa08041118253064e02ac3cc813d056a05da8b3c15b1a353b0e7618cf0a2cb34041f98d10a06f0f7c812502180b6408202cc059206d458e1f28388a2c3056c082499f80720e3a236c9a708da267a8afc7d108394576114809ca2b7425c034515980ae103c1cf4f93881a3e4a8abc2a905320392439c87b10e6117c43a50cb807e0fd48658062a2ab004c821515387e6182c20f4e73807e00ac739515187c20e3a8a7c13d1c0545361f7914b8a2a10728a4c0250371451e282841ca28b112c8a1c3fb1c0d241e1a18906a2830fd420e406b80d61d5289fc3e1070d44f620480a4a2770fa40978096a10b3b248428454a27315ac89bc03b071d25364a6913712960b9c4a75137929a0ba41768988931b00fc7cc8064930f0fc427e841c929b25344c382f1131944ce13d82792265263e89b899513160b9c4c75137a26e26341778988a26f0bac1798986818303140608026a26b0fd404e4e7d807e39f404e5133825a0d8c36383189d7f384c70b83ff1d7d43d630990f493ff00fc0238b3893f3032c01348a38cee0a3a44ec89f113a118c451492b93f227fc4938463125527fe233846513fd27e64fa892508de27e21a6c251037e0d32898c3f5013d44be27e842387e2108a896c3f5083d398e1e983cd1c231a0c34085fa941700b4503c03f00c9281602c83a09407017474b46899c22398a22ec45d0d12280c2328461140d280e502846b14151a26236868908ce280a750c6e51d41427e84f8420a257056c7a95129827a13a2893c7dd092d44963e6911aa24711e41f887c0a243011c1cb511f8676091288ec3df0121446e283841ca2330f7c21751178062175a88ac4090859444e36f84d0a22304bc1058094a21f048436b510d89160534274510b806a20561d58814a21339b4210506b808a0e522ebc3eb20d5173e2e783cb0bad441e24581008d37009c74b81c705651a6634c869b07ad441616780e486570cac33d51038026007c0dd5101845607fa87fc3b100a23a4287ec3e107ad43ee02b840f1c891c8e391833d0bde092287cc3d91d0943de1fa841f2142027287ac5af0ba543ce34b86f4a1e3188c877c3dd08553b6623c8ed8a1db11fc20883d6a1d700bc043401180221efa874d091101d439e1038096a11f045c847909aa1cb0cfc37c441b8a1a181c20d46e1806e1b82871c3cf1cfe139c19f86f2a05b40b407f4fe78c3a3f9a7a5c1211e95438623f908a8fb30f4c2e847898fb21e22853d0a716c1437e0298356a1bb19e43d8834aa19314747cd50b18c4a00e4107855d2191429e85390b119ce33a466b8039219e00b43708cc6a1b714548658bf8a1b3435486bce6d2135429e67490a72161435601590d3822e0212868ce690f4542be01590aea14f339c85390cf87de433628a87a32197425c20e50c9812e0e3c25b85d6a18f121408150b1a162335c7e58cee9f3710447cd4f999f321d1a862c67f0b39430e2eb85d10d32404a858d0b116c1430614c8802a17f15747da50b1a162339a7d3c03b1e9e3e9a85ec41302a60292858cce91ab642c285dc153031d42e6361852b097e0f4c2e650b78c9e16e285ac03b2167158c1c750b199d2429c5ee90af810e42963a990a5215b1f3420e50ab8b6616c422390a9888a1952852c0450ea21d543db8e692149429e0158bdca14b018c2328394a147143c09f83f5213a1072850c7670fa9427e3a187caa13b1f2c70b8f60a137143c20e50998f96106a84bc74f0fa9425637284eaa1271b0c25d50478ad2411a6adc3f51ab5069e0cb81a6a1231eec3e7508f9cda0212846cf0b0935422e20984e8a113203c6dece6d010d368e23d87c09ab70fbc1f883f31ab636fc6d18c7f1b7a421e0a98f5a9f67054c7d9508588160e82841c2c101c14206245816a819b033402e507f8b5e180283ec00717f10b7e34e82dea0f700b47c4500787f2401a83cc15f014914fe29f8654a0eb011c83a50778802026a83ac3fb01350f163dd83c4a0e71d9c819454381ae150a80fc3b7203d41c637285fa9d67104c0b08eb2a057040c81580fe902b103c02883a1102a0e7a71bc4011c6d41be1f48125012141b61178e208d470ab412243398d460ce4379506b841e024a2f8c271059e17c42d150698f8e1ef2833c4370891419607385b8a0c7123c2468550a0a30f9403e815b0916029405483d7003a08e48288104a0c33ec481987670fbd3c5678a8072a0bf04fc7b04543807e40ea0e4c1c90a86067a82ec0cf08b134760f28d1ca0b70ff43a14f49814a3d247225059847e0904159505782be05841594f4986763d2282ac43f1d913ec627d8fb09f4f3e9c80a505384463912826d04d0f453e263d1804507ee11347c450518d4a0b72827c47f097541363a487531ed5412e2d481fca093014c02a82b2a0530f8c8144f2f82b23cba823c2090369411676f84f09f2f11ec09f8f9701d9410e00f81b8a0833bdc7c7503f89e213a481ec6e50a7140ee0a18501206640e60b9877b0ec540de02d82b2a0670ffc819503581be))) (q (q (ReplayFast.packedGroup 6 0xad615a834c9f2f04347cb44579a36115a5f9ce5317e5196e12b865aa0e70fec83951bf87de426a85cc3e72171106e1f9841a9eff10447bf505188264142713c3b91c4d3b5e1ef8ed6a32311ec8c846578a4a46fa007c70f0cad0036007800c9ecf0fec7b350b187d642c27d6c2091f5948461f59210a3730f6477c512187f64482888c3e922213dd60a68f74860f0fa48dc428b860e0a2a8b1c03922c5267e1f2899e91470b044514f5d818e397a2dac5b51eb939463428e50a46b0f3c2e949018b520802469c8ff11a61c4448051c387ce470a919c35f04e548c67118200a45f0eb42019180a45b10142918e3aa457100c1d7842ea4530d2412d52278f9a489628a91409ee71b3c7b9522383de01e2910c479099d487e2f284d08f431e842fd521d88060ebc7724e818ac63a0290dc3e50dc1023e01c808ea4330eac74250f9876a43e290bc4830aa148561f791769ee7121409384c083c307840398f7300e90786027804d1c2a078403c5213829a122c08f80fea423085c0494871827621c2907c501089a0fdc267520d8a3610c2905c44b09d1199e34786410cce15fc2cf5209859e1a3a736ce6d2375481e01a83b71c4d48163e6920387ea446a900c3f3229547fe201839ea3fb086c49c515b80620144201915aa3f703fc1e680a48f0b1e143c74f3b9e760e5271dc3dd1c7541de01f90769e8300fc7a051f987ce12f28fbc49f07ad47d66fd8272a3e70fc427b841ca28f0fc48a351f188f2126230dc4070c3547be09e80a4a3db08542ea51eb8776107277cc403074e10ba24ec445093a3be2799c3b31e6542be1f790ae9e67158c79944dd8bfe17f419f85b709ba1bd28f4ce690f9e446a8f3c045201547961d990f0a3c70f8c1d9855d0715478602287510f6e402a8afc49707e21e4c8af51df87ea04448eecf6b224b1d4c8924fc787c63f1a8edc03507560e2284ec3f5213a426a70ec1d5007e00b470e8064a3b304ec08051d787ea426a70ec7471c2e1d243c68e1ca3ab101421851d38c6210ca8e8c43708a53d4e1da842e83030f640258f53006a0ed488a818100e5468e23c905aa1bb10148d1460386063f8a2fec603079e17f204bc3eb012d402e1fb900a97e71bdc4228333063517e62f985f907ad2fb65f68bf28cb70ad432d871921b92fbe040807d00fe2fba32bc6570cf10a2e15e867105151cb639682c91c552fbe5e1813f17dd473e096828ea39b0cf437b4ee786320b8e19a82e28ceb0cd430040f19c7e384c0ff81fb0786002c07842bf88421f343e587531c2e3b9a147c6c7097d06be15f8675035e0a3a8e5ce6d011146d61988370817702ec8da42c3858619ac14551c987f6403a8dac0b9236a0eec04d51c7805e39c28e2ce6900c1470e36785d2905b20b401351c18c1610927aac149023a3d54048801d078e02928dfc6e902aa13b23f6c7670fd91ed623d82d323221ed488051bd85960aca38fc3450d561c7a8ddc117011146e609791aaa36f065c71646cd8d9a19528d8c47f080a46c28dac0af017203b28d9c057004d46c628d84eca35700dc8d551af8a1e10828d6c0370422024a78bc47b05a646440058f1690030d0c40051ab8422025a8d4c05504890efe1a283bea20316a488051a7a12e10928d2c02d0f450f0602283c0a347148c21643c18782203a144c2c1051146860cf8026a33f014403a4f7185a616a47b8519d9e1612628cdc44d11c9466611e90fa9f333e640315197827a0d040ba4f1b80263c6a8cac5eb0ff71e543fd490f88060ebc02883a08edf12ec25e86430c96243a1e0d09700c90efe35582f8801b0efc00683c123220b4c3b787410401464e094820b011d4646169811301e1463e15f82888acf015c74845578ace155c32a518d882602928c5c17f1a35462627b84228fb30f243ec5187806a0e328c2c30b0c7d3a9620a823d1d49381e1fd8e06a307145406b90caa303188c1ee842e9e670f647994fb58abe0fac10a8fb4a01f011c70b87b7201e02728bfc3eb042e025278ac04b1e2a3d4a839cf67008e41cc3df517d87be1b828bdc47b021a03b278bce131c7e03bc78b81faa2f3144c20e5129876e3a12703c7b71c2e011c703809b089644a28bbc045072d45d60ea8064a2e70eb4429504d8a3610b2781c02b1d6f045c82640419d6e33f41fb8d1107f631840208d051e062db40258f53203600d41da8f149e0745cc0208d0507da3c0c1d9842e9e073adc67e805f07ee34440208d051e06148c2148cc101be035c4294f03808234148b983ed1e050646052819100a601541b4517380820f646825171819e11528b7c55f0b9d45a62ae8386a2cb052468d515b875e01cc1cf80c71d11449e24c8faf9f5e1f7a75bceb71a29414e05a84409d6f010468283dd07da0e9c75b842e9d87449c0454eb78082188c68248158cde112220cc51501ae456c21240419d86338c20c83ef19fa0fd4630841707e245941f68ac500822fa401c817719823adc40a8b6c9d6f0f9401c80571d6e035c034874d0f3e414c12c4eb783aa334c1d48eb69d870fbc67e83f518c2015c20b83f122ca0fb40208be91a36391409e815b044632bc7c18939020e082c7614ac78ad206d220cc3ef19fa0fd46308057082e0fc48b283ed083245a4563516d86b609aa8b5c6c50b9d45a61f783a919f9424e23f851d21252b1e1cf8ac39a36) (ReplayFast.packedGroup 6 0x30629a0c28900f139563218e548f671ecc087811b19514cfe0848caca67b03e4098533b8b661bca984c20d26114bde106862925ed4ce608280ff023e0b72984c62926114b3636792cc8d9b388c82546bd8d7a1b3299bc10501fe0bec18082729bdf143c6f7495385e6254a99ad109010d4cce0828138a60b4c145ad4ad995b2045c5745263a4c62d82075c0eb01de002c1e18200a663045c685517b997e045467741dd83ce07741594e9f827e3a7c8bd532f85f604128ffc7bb0f1d0ebe02883af23fd49de1049276a65b0fbc20e532b800e402a34dc69b03960aca994c11719d54c9e361852b24a149de31281eb0abe49dc925424d85360932992c0d7197d3ee6677811b1a1509b631285cf0ba23ee4139826d0b621cb46fe859c832739943968192849b0a64126532387760ef478f532183ea189410692328d9708342e786cb21853b663558ed8a63f496c16e88030b661732506c44d09fe1b7c50650a587de42928b5c20d22d532561e984c08ccf0fcc64a452788664c2c1ed85271c62199c6ae531d8f9a452a98dc6ab09354c661ff8f989e63146c79853178212489c04243b187620e7a8f5c6a923d54c5636783e70ba94c4e3128fbea227100423e8145222549663129258a623045467846ef859e03820aec15d0ddd4a6e2b6929aa61f00f41cb530d8666180293cd27919d1403e1fd8411201d489e3a99226a6171a0c33f85a2a6130d84139530784f209f40d9519f875e467a982c11516c14c0e029833125f5448671085e322414c0608b8b66a5ff37ec13652fba18a4bea97ece2b0d1e19a42604d77889a35da97dd2bd037148361ed920ca57b09e495e4ffb840a049c7fd86d6839f01540e752f98e563ff297bc36104dd4bd60888c9e8f0b1e140d34f7986d618bc7bc52d9a5b23de2979c5b907ad4bc623b8104a5df416c08d8fc8a49308149244e9986be3a62976c5771f2628142fd87a108aa192c37a52eb80a20e8a974c64b0da14b9e29483db097d3e6601f8f98a5cb1a042fe52e388f21252970c50d24e54b7e1e683c9085d4b7670b8fc0a5b7148c21952d984da0d7c10f42b986be0ae296bc67f0d021ce296ac3f51b7902e6200803f0ea21d5470b8e690136027405c8062847718cc748405b8c5e10342bb805b140a08ec6fd49319262021a02dc62f00b54b4e7f581049d2314b421946e78ec21eec7b342b9840a09ca02dc40d0aee3a442d18a0500b61a34159823b84761b9c2fe40b981720ca411882b8a5a30b4c08780f11f914b3e02b839ea59b121409384be9e77011479d4eff87b6149c77f504f87b6146c82752cb821205ca8f8c4fb23e13dfe0a98f7ea593012c70f52c7a5522eea93dc12124f50bf619682fd1005350e09084851a854b167978ef4a5870d240bc52c18336009a95fc48502094af615e82b2a577087444d4e1f8066387a731ce631d514ae602b840f074247ee87d81cd223d3d568fd8f54a56f0b4c88052b58826054c05551fb8026005c0a4811d23f54ace76484f0a56344bc957d09120154ab6342868109d54aae68e8e1500f14aa60a987e0a54f15b47bf52a58e4e0922951c149221d0dbe197836ea543406c5f25245865e0912905d20b20d53bc61a28d6a8ed3042c92287691de14a7e7168ecf04b54a763cf825aa537088c2fe4f1782263c5a94cc6a505c14a5e085924585a6491294ac34304b51fce115879a83a7074c3f9514f807a453a949c50708494a4627b8b80a51f15dc1d2425b8456096a3f9c53b0fe615c2946d0d10f9d1a8e15486a29b63143c6d8528b800645ea944c12f043548a63069228a50f0ab414d80e09de305047785285866a09122f5c5a90bd53bc60858ef0a4cb103c932523b8826056c91d8104a50711ec94147db82f21f6c24d5283821a125a0dec1df03794a060598104839f15e40e7527f828211f4267479b8686042c169825b01e21e6a93ec6df13dd49ee2428100a23f346c88f90fa8bd708ac2f55279822a32e2727c23901520cc413749139226393c6545277836a210c1394ffb802e3fea93ad243020602d480a4d63822a046c6b1507980a641e2939c47b02221262938ce03003a0412937c6810d0a054c278526d86be0c7a935c3c907a6174a7a4c0551e9149a611c80a8a4cf015c68d814f1e914996341868500ae0e926a1c149020134c6698810f0236350a698cd310222370292ec2090c4a157c0f590c5036a09e492e4cb59976046c65a5263821e2d620a8c23902a2028a5bbc47b08f22dda930c3f307e237b292ecfbf24ba08dc11c8e8724bf0d940f98272a4bb3914054826d00a605446fd525b841a496636785ce9b7b36f420f4b7f970614345bf525789ee14346bb52558d060e92929c20d2385412e0cb904aa0130f9c8044fb1822e3ec2928c3e70b9a0f4c25d5235878e48d2927c3f920d549363148413047a16bc770505b88f216a482d524b8c4a45ba924c1e70509491e1f983ef1ba1491623e814101dd47ae8f58498a48709fc13d810280830fcc0204def8a0a14646f752418826056c052523f88861e6291ec12102921b5c91dc01d01493fae2478fea88471414211510387920f4c2ea428da20619c414652398f2a1f5291bc41302a602a2142c28503693ef61e383cf0ba93a1e7438fbca18b1a0c8624e7787ce1b3c0968e769e8b0ff47a24f718dbe23ea1a6c1131ee1)) (q (ReplayFast.packedGroup 6 0x29a48f88f0b2135074e04487510eaa1d4c3db8e690f9a02143058a9d049e451c5198f3903a64852519ca3314723e3c5214af9807e4572577caab010a2a7412782a1052e0db41a1889895d3245c5284ae58076084c9c24ad580624842569c2a1052e09ec13c8315063a1b141ba4917922e24e410b938a922f2aac48b8085153a093c150829706da00e41f2864d0c8a0d0c49c8f83147e086c36c84b72165298e11488a6947f09ec13c8a3d916622f417788d09457291c0ea8aee924728fc0ea8ae6922f289c0428a9d049e0a8414b836d0546245c572901f147a07e40ea8923151a090c11488869247289c572802d03aa21fc01e83e500fa015c57c83ef07820194302860b1cd22bf43e785af082a157484d9005133e17342518afa922f02141a18a2b203e02141a18a270c8a0a5c32982a504f609e451a855d133e039428a80d7122e248449184ab089128ae0428a27049e0a8c14b901f03f228ac2ae88ca945709e444581a31165289e01c8215270902160428abe90ff01f401c8e9690cb09ec13f92be90632b5413d827f020a122c5914175841604d2074ce9f0f96475a06ec20b011d021654e80dd154e0a84152827b04f22b4c73680e902c6021452783f5027e219443f820d0d9e0c7418b810706820d8453f851902ea1dd44188e17144d21fe53182d310fd219609f80e914d204340998864810b2ba49218109010a28ac98b8f6a810b04247378a89005e021498bc7590eae1d4c3e687410eda145420e842507e64c8c3028a9705a616bc9298a8c90ff09ec43f52438212489e913808895d32a141fa8ae9262d3a7e70b8e131d3d2ba60008003005200bc7cb8ae91ec308249c24e6d95a62a7406e8e6c944f3d8404d8a27007a4d4a840c2a1054a09ec13f80fd2102490a9c4c22f0b5224c2737c2091cdd39b673683e704f609fc5288a8515360fd4040937b090a041c082813d01121d4470b9075013e2ab41178f4d158939b65428a51157239b48eb538584fa09e42b481baa08f00ac8c14ad381ba2a74553820f15a60fd41f98a970b5e3e8a569d117145e2a1415182a5222e00e403e8e9700ba00f4107808f07d64e147b0905f2066027409e90471cd21f3c8eb896d024a2b4c23f822f1e9a2b5a4b6c27b04fe2b444b68b16a08f00e403e8e97007a09e406b8bf900d200b40e8904715414e163b18e170ef61f2c8eb8ab9020e049406b8a9b0a2a04fc0b953078f96446a794c27d04f23ca2737c1e9260d037654e8aa71cde03749c2516987c60ea48b45385957a4e141d491590a2a2b0a9c2caad27122944866c3ef219903765538e6f263a4e145178aa71272082c14b82a504f6037454d8aab05a6035c427538584f648ec55e4e6f954e105c15082a5098639bc0b38f5b1a362b144a58aac9cdf2a9c98e8e6f157247cc3e68753270a29447e5938b85460a8414b82a526914e2698e8a2ea70f08f420a85af0c2e17fa9c2d0d5145d39be98e937b020e049428283f1145e29447378f6aa477122c91d496d891604124afc96d05de257a9c1c12726f54e06256937aa6ff1454464537d84f609e4436886b05ce21ba04bc217012d4dee2429242947328e43058a4686230c440da52cf87ce430c36485cea343015c207807f259e0e84728857b23414d0e9a18c12a6f315642dc46b98d721cde39d87370d1a4dde37482b2a6eb0ea496653738266211a966c56325994d863a88086a51b431480a5045a42a178c212494ba08a252c7e58cbea297082c49c5045a08a4d844a5931d22964a349b8cfcb16d54a361fc9371005a4dcc946909aa6e73f2c68553719f96334284cc50f21314dbe8588b6aa297252c1f4904526c2452c8378485024a1fc400b80950206083c1688cd11a1e240491c9146a297252c9b090452222452c3e6878d216233bc656935719a14d864a58939041e340a822d21b12953c560ad90452475252e4a58f1517c124be36f892e9087210c1354f1592964c7478a8b64a59b00ec1f0838a9e2b4b340158f14a117122c0ad908a92974d844a5927717cd4d864a592cd26c24c7493b8b6aa6c30fe4866c02b21994b3665f9277129549fe1f392cca15b13cc856494b9296332c98e8b5d17b20fe401590cd1961252e93f93611295485e2409216a6c34d845eb936d805a4d8a9b5c6c30b9d4da6317855d22d5452e1fc914aa6c300b49b053598bc6412a4a5ccb924fe252c5f0527fa6b24da498e8b5b263a49fc59753018c5214e293fc3f9263a00bc980927ea6d34da498e8b2ea6d34d649b39369263a2d6a9b4c02f24b20fe498e930524ff49fc0425367a63a2daa92cc20d0aba49629b2c5190c0e10929b1d0a5010d4d861fc90cca6bf0fe422691e70dbe4d763de87e709994d6e245815b01fd4d6698e8b64a6af0b4c48043c586f211e41e291e69fd309c402a8356929700b478a490392060a244a541d985760762338c67102d13c567f487a28303060478a535580fe012c9a9c0351d2d4d461e68104a69f043c9a6c02f01154d2e298919a8bb70e4c2ed912ea65749fc04351958b5246548254f15806a0ed478a40c7818e116298ec04b240d27d6500880713e924060cb8900a4ff1d4c98e47e5889a050493f847d02161f8c3f2876b0f764cac076534995822afc1595079882641e29a3c6df141d4c1e0199306a66f4cdc09d80fea68b088c82553438dbe) (ReplayFast.packedGroup 6 0x20ca34ac02d007e09e40438e751cd61d4c0d187cd106e11948a0432b8f3a0684517803f05460a5c0fc87ef06560c7434a432b85460264150824314ba08a419547ef85460a9404c88a08f3b026415182a50fde22243ce8a59114321fc18e805c8f3b0a8c04c82a104860a945138ff90f3a2972444cfcb1ec229623f7ca2f007e0f8c04c82a3054a00ac18e805d1d2e1a541ea8fad26c62b9a3cec3a9045201744118e96862b22fc45a82e7118d09b6136831515090c761f1831c862b021418a938a8d2b3cdc0e8865f215e1a52356c5cb0cc50c56356831504fa09fc03f8027007a4d5479b8a2e8d5b0c5413e827f00fe009c02b935503a2197c34a90af145d1a564918af28cbf09f413c856903710c5618a8a51144e2a8218ad35514a20a5c15181a103f201bc7aa9211154e28bc0ea827b11122aac1698a9a84db0c54042938b1f962944136827d04fe01fc0138057007a2ab401780870ea21edc3ac8741263a0fbc1cb90890ada4e1c8529359148d09b67e5827d04fe01fc0138057263a09b41048a59146a42bc573426d87c63f2c13e827f00fe009c02b803d263a4e1452c8a350056157413681d11cd50c560428a95062a3d8454443159f96293c13e827f005e021c3ab8793062a2a3434a8027203e197a34ac27b0102399c543465f87c60a8c152805d063b15741d4838a862b01bc13d8279041a0d7c18e8317062a2a4435486c5023e2a649708a868657075444340858072294401d8aa1010a2a141958029010e1d643a080131eee2b143f590a515590216042832b806a28ba18ec27b04f21b3c096831c810b00e45288abf010a00e4528802900762a8404387530f9a1d643a0819707c6005455381d51c5a382c56285470b5e1054802832b0c0a18343ec85cd1592172e3628218865700ec55081d500722944009806f1c82088c95a912f1579074e7678258810b01bc00990bd1ed2194c1528085081e11541d4839e810b00a404387530f9a1fbc20e808509fa2c22042c02926c501be15182a1052e0a949a480850f3a01bc19585cb0cbe074c31088ac8cbf08ac45945cb8d2a1d4c3e6832b00de2a74042865f03a60104210851904562caa0e9c085049e0a8414b83750d2a1d4c3e687590e821e7c195806f03a62a7413d827924522cac1f9904b0b962bc43678213062d197e34a86210cbd1a5657481d3153a0214127808921d622f4083810927062b4c1098aca8cbf0cac037879d153a02143a987cd115a197c34a91af07e60fbc87d8b0a8d2b08ac58e465f810a2a740e9879d00de1d6419587410ea61f34211865f0a3a01bc54e851511dd197e592822b209626141098aea865701bc3ce81d3153a16bc48b861306563d6451c938302b622f43a987cd08463a0c58b432b810a074c172879d00de245c37d86c50c2628cc2ec8ae9153a09ec13c88a1118622e445688f904261a5432f8a890d5a43ac406875310261f34195842311f61b945494a33845222b248bc917010a093c150829706ea09ec13c81d30d9e0c640838ac915d202243a987cd00de3af454e49178c22245c54e806f117a1d4c3e685cb07da16bc3ce8f62922f2a74574806f117a1d4c3e685cb07de0fd43ab877b0f3a02145868b05151e14641a481171dda3d622e5c421235e1464590406f8f3a074c54e80850c0a1834305806f165616bc7b28b0d07de172c59090d71179172e2498a3280df18140e986c500de0f9c48b85af0b9528e615082a5082a3d6430086e502cd245e0e9806f270602143058ae9153a2b5c08480890eaa39a448b4a2b8df21cca48bc60b049e2b9480f8a2b1e2228e2037c1d30d8a0214305860515d21e7454e824f05460a5c0378b1d022e2b9480f855d145607e42e7888710ce0954184888a80df18143ce85af00de0fb41f883ef0c021b947b28b0880df22f43a987cd153a426c48b406d80de01b40134917922e16bc45e87530f9a02143028ae90f3a2a747b28b051fa210745488505082a3b8458b491795d22a7408b8ab8917b2ba40e98a4b01091e7648b8a51010a2a7411188bd24521e743a981d314861b3c525c24f011243ac0838ad904262b4a45ec1d314861b3c36286a9117a2a7448b8a7f1642143c08b91bb0eae1d4c3c987cd09320eec8d74a438546021412782a1048a18441518085049e290a45ec1d30546021412782a1048a16bc302860d117a28cc362866294672c843678662917b2a7448b8a33117a1f343a991bb14a128ce54e850f092602143068605049e0a8c0e982a1048a105c1f78a330d8a0a8c521c2a1048a28fe2d7866294670a5c1528b0d21fe039429c8a4b1197035c42c48bda1362a72331c3e30b9715742e641d3810a093c150829706da2a7448b82a315de2aac1a181d30cc6172c1218a3f114e17042e388cd0c163d94459c229152d172e150829706da20a4151827b04f228fc45988bd223e346c2e582ed1e9a4cf49be4663810a2a741a1891704f6299c08a80890ea61f3433188bd228e0b4c584923b1599198e12782a30542090c5318a8e83a7021454e8aab0686245c1278aef04320a8414b836d04fa09e40e98033147e17240f781b883a7021454e8aab0686245c1278aef04320684150829706da09ec13c8a3f116622f42e485c10b8e172c46588cd0cc60bb416980850c16183435483ef153a245c0e98a5514fe29dc7c786c314da)))) (q (q (ReplayFast.packedGroup 6 0x259624284ba92c70fac2e6496189fa3a52475cce90226329a442cb75167a043c5cc488199ae046c0898bf089970f1c1e484ec8993132c2648885098a2202264c4c7099223aa234c96112ca11a44b151f18c6610c28d9c199036d1ece3d991b317b932561e58c9483c7100c0f144cb91ea23942658882a38b19fc3408732a37b157c2d251b38f662f540898be2a27b015489e5093805639c211bc055046e028a546ca8d212517ce1e984f11cfe17cc19e85210de546be2db83d68fc7050c23c83f50a1e1d7c3e687e3013e487c8d751b18a4239e28cfc14326311c8e28d847f02a6410c91b91b108ae1c8c8274f1f8f4243ca704c5af047a4e1c2c180a90c0238242e64f05808e0fec78f4e3b881238ea33cd0d5022e3c12062c4150096029c0398075118603148de46598cb219e28c1c46f10f544e634f86f08ad715ac89c86550cee06ea71ec07f082a38f2718c3b307b238c28bac6c30cc54236287908d213535de68d80a500a611626b0cd771ac1351616492fc80c300b403047e587ee1f92633cd450286319a2a0c541033d27164e282e713cd45ae26c905c878b0fdc1e2515d88120f5a0f1c407084e16942cd81e30afd44b602f80e4a23f0a9c14c81f8a2170fd407446af880a148c0a99079015210c417a86af1d9143de2d78411200943d61f191daa1d3052475a50e780563e2286fc4ad11ad435e70383d32391380e28d84050855262e2ba80f493130f7c86e46b38482380a357c64b090e2bbc27642f589d213ac2448aee85e30bc44ca82f713110bc617a82f1131518de35786370d653f1619e8fc4a1671c2c50e50998986378a849c051075600d47ce80750f5e16149755067a28e42848194f8d86f201147c64423a06642842114e2f805a38ba03bc0350756014403b4ae78e0e2b9a563c3e7158d29fe1f08a7ea0ab05b44a541cf83be073a826c50f24ad22f693288bca00f0de4803465f8076197a531c3db14c5410e202920ca0334d5488550178c5245aa731c4111cc54036009906e9feb104c9374b118412492a007c2bb001d032e06590548953021458840bd87f602f224ec4a909393f4634f83d69f631d7c3a990ea9f3f047488e4f97a1d6382c3aa800923893d4e201890f07be00c47a98587233d3e2e3398448952b0fbc54a8eda9ecb00ac7b1d0a51ed53d8676f84ea9e53011c37284111e3f18042fd82230ada3fd2565c3f515953c461fb804515a713f456948b98a4622e2785c111080204fc7b7875121a600040018f969d4310447504f078ea64812544c3d915113bb62218f0c9d27012c74990188d830eac02881ef0ac61b0490c9187078e3e2a770cefb1d9f164446d4ebd876e3ae274fc02d22e93a4601c831c9d0710dc80a4e758ee6051a505c1d5141539be0ea84189cdb08b487b405b8752016a735cf6900a608f430e8e4f25fd399e0158dbc9c8300b48c14b2b9ed2029c86f4b258fd6004c18e4b23a06e43e41da803500ea01cc0c2859108652c863d08242962f17ec3d08f2c961b00e48f14b0b879e1732320c64f0c82112230dc3b30c352c2620183a71dc928165028fba95fb0ee44f8c62d1d2127b64f689f113c12bee08d934c95e720848a14af19c0e1d42577c5ef067a1bca575c017003a01d2574c01f003201d2512c8c30489287e3298ec893e32ba44f88a1e91a727b446949f195d228924f6c9f1143e2ba44f649f18e061c2c37f89f0944b1c545124ae98e321c1c57449ed8e061bf44f64ae98e22288a573c6fd0e0a279a572c2a50ca6115256cc3eb04d92b5e7d8811720c21f7c000875b21a52b4e957841c959b04947c14acb89fa10748488f66958f1b0c80b4ac5933e023c2e484c0957f267c2e6844320192ab621b839e955704ec88342039c1e080a54bc21722752a563058e1721312a4e85590fc951b102c53bc0510742161403a47b98ebe1ee43e68a7695130ed486e4a7f876a298a05cc7511c2e3e0405c4a77a24244b2536c1230fe129a63b887c894cf49040ad923b00aa4a140544a63880a413252ec14d221d29560ad84ec949f004c1c4453f890e12241e984110dca184c87a85d10bf61afc29f4a4b80fa458c491cf071245291e29c88d6948704447b54a3987e6446a51ac3e7212528ce09f907493e719a48334985930a27cc4f2870b143527ce384871d13e5261638c87170e0627a2062c0c3018a029207ac5b10a89032606480f51f3d247623f8f9b123a1f82491c3e121d9245e3058e3721421092461ce450676029226dc033208601da269c4db09a60f5a45fc569007606da45ec40f24cd22e61ef91d4916b14449614893806e439a445c4090861221e334868e8f2b224c4458255110d1dc63b887951e3d22ce01792d4914343a490a4889807607ac794483780ae103c1d04835a2a6182c3e68dbd0f1a20ce0028e2c905f0fd47ab4827841207ac5634825a14241b23f7c12922fd1e768a990a11f0109f603f827d04fe46ca34ac12126f50f562d783e721d902160428abe8657230445b82ef11e509e61f2826d823a4092042c26d0132021420b82a3054a09ec13c83e3203e0cac127831d00ba3a5c1ea8fa3041a429c34a8267104e209417388288d2b407c1f1808504da105c18e832b049e157415182a50132017474b83d51f460834853882f01020e3c72f8fcb0f3a28bc13d82790d2a295416988350346) (q (ReplayFast.packedGroup 6 0x3e4e1f3931e9e970f4c93a46958d2a3d2a7c6c4290a713e2e1808ede9d0b0cbc9864e7da53a1f4a700c33f049132d614d8e00817b00ac7558753017926c670b87b7224126b60158e7c935707142bf49a783aa3e324cec41300fe06c624491ae835706ac0d88026876301441d84993845e44c24b3d06908e1257e01a83c9090e3a147c5838892a7181c6dc490392be0b9c179896685e3264c67982f1129e254c481499993362664231899c934b047c0a691069343143498d46db9db642848a944d1820e1ecc246902a822b1b6c268811502322f8a3d8c7b1134226a438189a693431c2438b89b08f6326ac4d68705134919661d48f92856f0adc32c87b106950d061a0860504ae1e52108c211011d1b6e65a8bd688d71b6c235846f1341309e6a985071aa12ffe1f08445097a11048ed916a89a32ffc99484d1184d2ffe65a8bfe94ab122c2098a5486630cc419780a8866f12dc1bb40c18596030403680e285bf03dc19b82de86970c8c1a550ef88fe12fa824d0490155433e16488869f5717ec0e686008fc70f8c7d544d182322f7204fc47907ea143c3f191230bbe177404f87ed09a1431e2d786110bf51446288931a9a5f0d1494f46398c424daa2a7c6210d6a17322a6c54d0c72153a3c2c785236d26ce01a8d2e9327264c4d9442d879a0f2421650b9a42e38f275bc4c1192a3ada22bc15308ad427e10985cea10b0fd499a4f459426285438889e2851f14ac1474319958e18847a242d785ae0c62840c3b7150d41de88490ea9fef0f8401a83b722520e242a98561088a3ba435e84be9e8b485c85c4f3f810e3aee3a987cd130d27d622684ff0dbe27d275bd2170b993a5e3428683073939ae22184749c77188c20183ad21dd382685586629c070f8424084831e8e0e1c22383cd07a63ba42ba8545003e0e8258eca1b143a1c444f449af9dd2111477b90fc932b1b1431085ce932726bc4ca86fd132526be3838701135d26ce4d989970e2226c2582c6cf23852b9623f851d123a12ea568c59100e91d760ea802d0eb9037609180dc89c31a6475d41d989c245c20dfc1bf04a60762564c3a9088a44fa55ed2a3029200740514ab987b20e1a550c47f239d2a761fa809b2142475a54dc4f708f2427a54cc47709292a4601690ce951f122c07f4a8d89ee11e48af4a878c3a07d479f8520950b0f643189352945f00d454644dfa1563f5a248c43d09be1242503c127218d27e6115919493db19bc21c844883a7074c8db475d807e281c3ae8e3692db141c73840e1818203824a0c3b72599222625684a5096e3982439c4151cd505d649c81751f051276223849c90cf101c31583dd1c76382471a48318ff23d123e8c3d907660e2a3e4c833010d1dd69608654839f08f40e784150c3a07ac7b480a904e2004c00f93028d1f219c43c825710dd12be25791f68cf30ccc796437186e246d419681008cd319a4904466b8cd63fda068c0d113f1193621b908485bf0c1416f4645a272394c2e945e7a0460fa42b48fc7215612dc8f645db92724a247c1412f825e45fa2a1c44d07860ef427e85430fce13342ee85e7225e42441c94543889a0ef43de87d10bb51486290804f009a4aaa290c07300ea079470a449989fe4d7a1fcc3f507e62f421c2c47909ea126213fc6a9224d09ee2d483f90f91078e0f581b481cb08bc017893080c32a9c03092af006a4bfc1da91b91a5e4bfc32282a3052e194c0fa852708910186553806111122a82030ca2f255e2a9c1d9937b07b2294497f86510c9a19141518297054a09ec13f8061047610cc8dc91d5085e4b7c347852900ba0f440f18e970aba0e1436880e5020605fc08240e58c8a0a5c347864d05421bd45728ab901ca044454d40e5a5fe21cc0c389ed15910186957937b14a2018454e80d701ca045c86a850b0eae1dec0b98a8502862af2072c2a5054205ac5428abd1572150c4328109153501861d983d925fe191414b82a5080a380c21584f30a4203943478679153a00bc0308a911d6e2a3a030c0d7098600bc0308b0507f63e6409e813f12d919e632282970d1e2a74279802f25fe09ec13f80d70eea2a4454c811721aa19e43ab877b0f2605cc09e883124e6449c9788a8690631c5438889408eeb035c27980610eea041c084908115a11dd606b84f3098620c409e84d902e63e4c3ba8b1d1c2e41da418c96d027e242a030c03f09864bfc08b90d50eaa1d5c734877b00c205cc0e8813d027e16942ae8830a3ab148c8ea537b87b24bfc9a9c3b31c69458613d827f091645829a4c50724e54cf6283912699471b946514a51810a2944322865300720f9443f933d156202449a49353095a11229a9d2ff05460a942198431076a102402e534987660e2299ed2ff23722ac2991c3db1c054c66209851f02a63b027e0cf770e821d648754e0f9eee383c7e04935926a3aaa98bc24501514bfe957862327154b861229236a5870ecc88a4765a36e1d043b28edaa57f087444a51ad87be46b2957c085156149be7079134a4cf1e347ca48c582523e0a45dc8bb05ce231292bc51319c9492e3f5801307523e4c1e585b707120e2c21b8f4689f7355427d8d52a38732548e1524386661bd2902c913240a2f8a90fc649089148360868bfca40b2f5c0868bd49e930abc7a44e958a1213d46244b9987c60e3a5bac055014913ee27d84f71aa1) (ReplayFast.packedGroup 6 0x1f3c3e28e690f961edc06b921500d211d42b681d10d0e16743108dc1012e048c64f4dc1998e335408c85109b37366c6088c1d2246407c7378b3c9b37407c20b855d0a2a366c10b899501be14e46668dc1084a44ec06b89109b831f3c73491a516cd366e28a8d9b1b8236d45c985a9005a1e8c3a487471cd21e343db87cf208a3e526e0c51507de10743e687d30f9e1e343cf8e691b8238bc1a18baf2276096a6cdcd9b1b0243246c28ec5068639f207ac57301e946d60239067239246c62088c3e9b8346dc6e04f3586863cd271cc4111c2238e41eb519d8d52423272bc6bf1cad463e8df90971c5d461e8e484111825031601880c4a2ab15b48385141a36e2d0a89dcbaf0c162e4a891cc1d0c16310a864cd9b0c163602841c6cf0b9917561f082091f8e15a422290ab0baa1aec0cd50538c0a407281ec3ef12d940b627e8e70a03b10441f780871ce21d4427990d68ce321f4338886a90770edc0fa80350ac606dc8c381b9040a20ea7f7c90f1a953f7e341867f0b413e6e1f08f29923a0e2270fce1f244607bc2b1804d210645520ebc1d716b63c7e80f8cbe95d300d41db856303de387c9118ae90036455416080e09c3f0edc70f4ea189164cbc5474d73a09a35ca73ad1530f9a1f263a9878d0f9139b68c7934089bf18441f38e3d242e137a6bdc2231d4135c63058e6c8d131a247ef4d61845203ca6acc3e9024a02d48164d49888e15844cf47738dce3f0a079c2d308fa051480e875f0ed61e343b980f296573f0c56fce170f96480a56ec4430feb141c78692028f833afc3e547a78b5e1e9a3dac6ab0a1a46748a047a78c263ca2005c7b508f600340058f848ee7002c0fd45e98d4e0b822cac7cd0f1a46da2b8d0ab09cb18847eb41cf8ac6073a220c23d0c3a154c2b085951d4a17f47748ef704e216dc2208b2b09ca490a29ec5af07d638f4308841500fa0f547f292170ae6258c7eb8f1f218d09ee2d4847b05a61dc413d409b808a11fc3f0851d01363e6a24dc3e91ed2004c04880532222105411e8f5b0c3a01f423f899d02c23a9c73088891bf6267c138856116561b4a194cadd04eb00b402283790f9609d43e581470f6e19f490a409b827a112c04d882120d50a5634192e481273da400984150c3a21cc04983cb1c2108ce105913a83af126c0168cb726c6075c5eb42318b5e189420a93871c2215cc7f241d795be32fa05fc02d07de0de43e687cb1c2e1edc4d88e2120ea485483583c1046217a411980bf03ae1f048d18d488383446c0a3c02d008a0fbc1bc87cd0f961f3c70b87b71cd2388483a921520d601940e08329017e075c14a87a70ee61fd42b8853d0f82448c23d81469aa726c49834d4f841e42fa6a4c29508f639d2604d03d09e1126e65b849b215e2f5a24dc49b243632c2603c0451c2e1edc89a929b24292b7e7e5849a908708244138b110c4a07ac11e884295bb0fbc88d4a9f890211148294a3f88fe432224dccbf093632ca26fc2190fb1126e51f849b196e3f8471787491cd21e343e784df236e301c2d78a9f0c0a18348ba8c08953f16bc21285131812184c8ba44df80fa32dc1f78a3f1c5e1d1c3db906b1cd21f3c0ea802d09360f048a986050c1a137c2d783d50aba3f5c6b044df80de157426f899e947f32cc54f8d53196e126c54f83e700de3524302860b0c1a28fc2b48fc71e9e111426f85af0b6a3f5c2e68adf1fdd137e56e84df1af528fe51f86c31a9d35268448bd6953f2a7c24d4a3f8c0a28fc6a44a9f99622a7c2f34d4d805625b224dc49b197d300e3058d78893732dc24d8c031a9a354e0158bd69a9b0fbc4b68bd6980742bc601449b996e126c6b885af07d601f41f784170c2242fc2ae8663042e267c6a68d59184e446c3e687cb1d9a1edc55f91e708ee43dc6aa4d4d9aa638bc70e874718d21edc20a921523ce1a642b68d6d1a9a3ea26b8c49b1f6a32c26acc3ef235d353637290c6893732dc24d8d711ab2353401683c103aa32ca6acc3ef1ab246be8f48e2e9ae335c46a98f8d8c16074a24dccb7093633046a6c60b1965126e65d880f07de1f2c3db906b0f9a3b3424d82151961126e2ae899f0896110c49e83eb011e041c546850709361aa42e785d50c4216cc65e8f8d154135266a6860b1a9142e684b91f29fcb16bc20a807f07ce42e47f2490f845e49bc7bb473d929632da0e9c22b03aa074a13bc3e1024213020cdc1b7036a066c33b865484eb09d413b873c8b0b19cc79143af875e243c87c89b30b0a1ebc03b5195890a47e215bc719056d45fe22284bca2e30cf434d4f2d9e5a3f4437a509181124bd466642ff85fe20ea04fc143013d0e5e1f7932d21220e5a8b5c82524053c2614e8f08a2bf328466b811319b944fe6568cef0226342a2a7c55f0a9d0d2e12a834a8e431a5c3328720a2630a7c155836c9c4b062471250e38cfe1a0439a4c75845608bc63a468b8d161952550c3d321c5254e30689528a9f16cc2a7428f825a0a3a513c51d154109ee1bc827a8bcf289c2f3512187d647b2828c40923e1037606e9050a00310148d845558aaa4002193c563064d3cc61ed8f30a17f0f8c85f49b3876a26ca0ecc43d03b1442619992a4957f0fac55f40b9805602e239bd2d70e6d3ca61fd8f28a0d310349764f179c263c5a29fc3c90a7d2b0e56191589abb4c2c6ae4ac587c22b1248ec51d1239))) (q (q (ReplayFast.packedGroup 6 0x13745488be7203e2cba26ec411182a2f0c2d7861107aa3c14010801b002a008c5f78805105912765f3849b882a0f9c2d78611046238f470884df242e420a20cc41900e2075c91287cb1c2e41b45f4441980e22efc0388bd9082e2fa44a58bdb03ae16548a640e98c4214da062c41717d2252c5ed4071818601c407481d7018a41cc1878d0e818b075c074806f018a2a441878c5f26ce176c187c5af0c221574331899f096e3e0a062c515061e126c20c901f0189126e226803901ae479c3de87c708e2110c8a8855d19a10c3e6ce817118dd03a603780e9148e126c4cd43038be23f0a074c1d701d20c3c1f4807d21da16dc20883d508fe0fbc037802d0072176c11980d70f463e643a3813d027e381c754849d22a23d1c6ac8cac81d3075c03780e9148e2a441818b4709370edc30e81f52616292a181cf83047a3d6c01c841100fa0f5430e849b0a3a12b426e91510b06458a074c3ef00de291c54a8515083a1f543bf80e9263a2a2a074c61d169228dc7ad830320f203a254ac61d07de145406b841d0f9e1f546288e690efe01a40e8830295170edc5458a4a948f01f41ea85da933701f41ea8b6a861f01f4261830e92a31dac3c680ea91834c74628479b8b5e3f52377d00d1ed110665c58b49146e14f2187ccd107aa333a0b8c5af0c2214f420a8e1081d305846fd4071818601c402380e91a2a243c66840e9818601c40eb817101d242c4023890f203e2e1428a8916821b182c76d90a11d8903a68588047121e017c09781d700de157401c89391f06267c83780e9096e043433186050c4233946798d27045e1e6a0b8c6ef203e2db2038c3e903ae01c4187841902e22d4c1db851522c6437c8124171882e176c98e8170916f46dc91c8424861f3344038c30f00e224e480f86c300de18840748662912318848ba41c79e6a33941a38cd680e31bbc038893881d3083c0744071841e085c1b981d7082e22440388537038e339466b8519068e23220e3cf3526fd01c6107807118c245343e6878d236e314a038c03100fa3acc209804b1dfa0914780829b038e03840384891842e083c0cb8b5f16da2d845b7877d8c1634ba377c1d700be15744cf80df1f0612b428a88ca861f0c3c31086c300de18e410782170aba267c33190ab2262438a31cc55d0c71196e1f4807d0a2311fc20983d6861f075c8588cd319aa04369b287d30f3e3314115922881d316f42df899f21560a7c15781f92189030e086804701860c3c0eb8c41182a2a445a08035076e03a461085110c3a41cc901910b153a311c3e58bfd027a104424591c9079644a43be83888a2331048b58c4a81d3075c60a8c4115222d041db850f008e105c54a8c4b01d22ff48399203148e2a7462387cb0dca04f4208848b0f6e451427840e987de03a2086c0c3061e075c5e78511189604340eb8c41182a2a445a083b7263a143c20b821d032e196c20a81d71882143c1f784170916056c7ac82232136266c3e685390f1a1b940fd84f105a2032c082465b8a62266a086c1d7188230545488b4117fa04341db931d043a04cc4a84511988230545488b41263a3084287904489df1bbc6ae430f9a160c3c2888b2b03ae41cc0eb916b221613bc32d477d8aa601bc20b8f8f082216dc7548585207d13be1db80311a2a338468781f5240e38a430e8079009a13ba32dc1751a5917c611492670ebd1446685830f082e075c2878c5f076e00c402588d70a6241e474440c587ca31c457683b722524c740628d831dc2182c6cf44ef9f060f9403e8f8f01c237fc2f844199522075a190c48b01ce1904979430f83ae0c3c5b54303847a3d6c1818f82861f2a446684303820e465c138417192962ee2061d01f018605c418181d7061e0c8459743978a222cda190c5af0c4a01148df87cb0f6e48542b6938715220c4e3db8bc32016461a187c3ef082e0c3c5a1894b21362094596430f882e46fc3e58e171522305c4a5906d17850c0e10783ef03ae189401c855d011e2e642e78107088646720b8c0c303ae0c0c88b931d17961894023817118860c2e412914c8607030c0eb84171f96304459e8625005a14547c487a3187e1d1c73487b70f9e4854212856d0606310c2d78411270e47245e54303929626c45e541718b5e05c45e591b520ce1f2c61f932d0f4e14646224171a70e15b41cb85190a0a31149268c3e82df104434c8e388187075c6cd84190efa407c20b850f0b5e184485f86631a4a0b94362830f06060c2c1898539116e23bc46488c110ee05c4190816f10b2220c0618e6509de23c432d88909a4b086485f477d80fa075c28785af07de184484d87cd1d9a00e42ae90bf0cc62afc5cc82170d5211dc23c844321ee423408c8cec8833366c2d781d70efa304460e8611203e2cf40168e2f03aa3e243a38419187e1edc3068411242a4554622477da03e0fac2d786110cc6157485f86a9133e085c3be81d715222d9a3bec1d7082e2e246c08d8501ae14541a1877d1a4a40bc2988d9723a2466a3bec10b1da205e43d5877c9b37075c6cd8dc1203e39f2822c595238139f66cd83ef17b22a4484d8b350b2a2d0a737c53910b1144684d87cd1d9a0464288908d168a1aa431086629b83407c0eb8dc11cde2a445af4e6f83ae0fbc84d87cd0f1a463c8db8b6c9b83075c01c855d1732110c5ae83ef21361f34766850f2506) (ReplayFast.packedGroup 6 0x2fc0ba80bf043632b417a931d1f06041c01c919307ca01f467781bd19de11ec68a8c5f02be1ed46878d170a4a06c41b5861f1945125e56090811a290bd601c919319de486c0de816d010629446688b6b158234547f3832918bd086e7e580be8253143c0eb40978252025a05fc0bf07de086c65083e508f6158c89b85072236110c3e68ecd092e041c8d5915e8437086c7238cac843711ec17a821b01060e440558e4707de317c68a88c5082a33bc88d8f170f95086e0238d71043632bc7da8cac843711ec10d83e50ac644dc22187f5020e46ac89f421ba0463f1c0838adc817f020c1c880ab017e407c37040bf87de02fc650847b118a24e48af821b00720f942ae838f0a0e3bb488d40bf8dc202fc24e808507de19f464f91af16b119f623d867d05eb0bd48a9467d87de19f488d847b07de0de43e687cb0f9e3b346d187b71cd2169c90a8e2f0ada334c6288f7f0aba184466a850d157d19f61f5807d16da1b9401c855d0b5e2314331838f0cde05ba24ec49d19563c445ac449d87de0de424e91530f9a1f3c6d18e690a862da47178cce893b0fbc370867d0c0a107c3e78e690dca011474f849d199d1b963088b6c8dc323148fe467d87de19f45b491af199d19f623d83ef06f213dc8f987cd1d9a368c2d3855d157d02fe1f78391017e1b840eb415f8f8247ca05fc0bf15be407c0af40bf82da1b941f787250efe107c45087cb0cfa385c7c08cc5154a02fa3bfc3ef1aa51c961f7911b0f9609d470b8fc319891b960238b5f16b22dac23d855d0a0e480c48b87cd16da3b342d78611157d1b8684d87cb1c2e442c710822919411a265208baf1fce2d3a2cbc8c116b91656023868889bb1e9c672449d87de2b4a23ac2d312a21d7a075c13f05a6042c07543978d86471418c427b98f62d4c7178c7082df10440d8816f0daa15cc83841b1882206c212dc48907ad08462798f40837b044c13d403787d21b84183803703ae391c8378cef037a042c65641bd99de34540de8ce10c161fcc67041bd99de34b41a1860b1d8a1f543bf87d30f3e14540bc80d716da2d7c305825a821b181c3058ce48157030c57481d7042206f406180ab021a0fbc23a8b410b5e42fc7e3821308860e5a23ac04707de105c8df909d2146419c3e5813d0f6e41ac225847517fa311c208848b207d11d62d78611217e47246038213079a104476f91d917f510662d78611201d06f60eb821107de426c06180ab021a2efc3e787c50f961edc0eb82110a1e030c055810d083218740f58843168248542b68ea50ac60f2c2ce91370d0e06f220cc7d50efe1f3c73487cb0f6e1f3476681d70422143c06180ab021a0fbc03784170ac60ac45a08a73184241ac90a844b0ada035c8f38069188e074483c84190c321b942ce85fd0d1a416220ccc4d0a7222d4845920c8563105403f85af0c223f1c331900508861aa454c4211818602ac0868be2837b035c73541b5a00a3b74331415f9f863382086c1d7021a486c7da8ebd16d6158c4cf84430a1e0fbc84d87cd1d9a4a0c3ea877f1f6a057c6778211024632b20afc11910023382086cfb51a1502ae05580c302be04346258c4122d62f3a086c3ef03ae49dc086909b0f96385c5df906d1f86308a086cc431796043460e415f82be075c7238d15237e1f2c70b906d18bd057e0eb8e471be20c2c64640ab83ae06d428780c30156057c1588311064211e420b894b083206f461044199f8e47449a54321988e407c59f43119896407c5a142b183ae06d406180ab02be01148df87cb0f6e402c5f241bd85ea47020dac0c301562f8c0afc15f243606f415881b485eb401c3e642b183ae0fbc1bc8ebd21361f343e98ecd0f3e0ac45d98b970c16150c54d41b5837a057c75e81b5177106f60eb815f037a46fc3e587b70fa61e7c3e68ecd24360ac48f38d0e8563143c1f28563226e110c9419023020e2a3466f8cab0c16048c94a8cec837b075c8df87cb0f6e06d48f38df4836b0f942b191370886408c0838a8d1a21057e686815f1d7a2d9a0afc4171296057c3058cdc82bf01149588d088157030c0558be302be06d20cdc437033506d60eb8be70a1e104c1f78417203e3f1c5a184431296426c3e68ecd2506299c598415f83ae030c0558be317d2105c4a583ef237e1f2c3db906b08961f4c3cf87cd1d9a2f9c28784131f8e110c94181b505ca046424b84771e2a057a0dac56300be105c5ee80df0426265406b8e6e82bf2fc430592948157075c05583e507de158c75e8eb9226e2dac221841300de105c10a9023020e2d9c84686a9224245bc88185b30c42165c29c81b51d4e2a8433b8e8281570f940eb8515082601fc2b19137088602ac68591bf0f9a3b349418321195902ae2b191370886486c28a82152046041c05584250c0a17442e787d90b6616c40af91bf0561057e3378563082601bc20b8655086e0bd40ad815f02c204d40de831085eb39fc27887250a710ac657b860b163d02ae06b851508260fbc20b87cb0f9e1f543db8e690f8a1dfc835921500d211d40b9844b0ada0744343813d1e36167405586210a720bd2061c1d7018601c424e841882c70ac415581631d51127628a806f082e127426e85950f46201480f8bcf20e6311a402cb3f20e62cb23d1c05f01ae41ec62385af0aba037c27285f18a6e21622cacbc309bf41cc60944dd8a2a)) (q (ReplayFast.packedGroup 6 0x42222e5c03717cd051e310932680db00dc0a38bdb028e01b467185cb028e42bc5af464783ae18e6017863a8b97051c2e58cc5072200bc31c81d70c770fbc9954639805e021c3a9901f1b6e406c3dc8c7a8b97051c662802f033d16b635a8734828f051c2d6802f0b96182c84445cb828e16b403685ca8baf00bc81e45cb9fc22db480f8d148b5b051c0368e7519a50bd680f8cd0828f0bd4108806d028e0c422d5c8e9100e23ea2b9c52b0d8623948e88453090212ea0a3c60b0722030c01b8f8d0db60e640a38b410ae60c8473b8219166e065c31c8d2f168915ce30584fd116d12f65a0889116890c4601b8be885eb084403680370622448c6218c41203e0bd2188c03707de141c20e87cd0f9e1e347348e2f236e0c4224ec54307de141c20e87cb06f2468a1e0c67708910bd60e98b3c834b3e949274147806a012c1db881915a2236a05ec571146901b60a381a500da02f216fc02f12d901b603682df006a2a9c1db8aa906250b7e5538037093642bc5cb406d998a0fbc1c882df005e01b216fc02f07de4db44b68b92817b06940a380bd07de0e44635802f215e067c7388b4b18f2144c2838035076e33947cd8c76834b051c0d283ef07220b7c01782f500da43ac3a987cd1fc200bc01b83ef0722067c8bc8e71010a14540eb849b258e2eca189c3e1082a01fc1c4838b088e154c4d742f585be43ac3a987cd1fc200bc1f7839105ea01b6738851500da075a17ac3ef072242240cf91791ce2181404285070a2a2eb45208bab1762075c2d783e31c7a198c7bf899d090e395a16fc41500fe00dc16f83e105ea0c4c01a9355076e44a41c485610aa62a8c4d74313a15e2e2a16fc3ef0722096403681d70a2a10743e6875304f746ec6664259a15e2d720d2c147017a0fbc1c88259034a314401790eb0ea61f340cf9179006a0f8480f83b719363ca464941a585be00bc7f090eb0eaa422473486050c1a09ec0d28b570b5e3f5a16fd0af16910966628802f1fc243ac3a987cd04b20fbc80f8e710a0e323212cc3ef22362d3a0cfc3ef2059051e05e803717b60e44061803705be01fc036814707c2067c17a825906263a3498c847f2552147c2fc92b500a6397c3b78ec8862700dc62342f5810a126a12cc03705ea2d020cfca59093630520a3c39101860b7c0368415006e08440a3819f062616bc3088b2f006e0fbc0ea8e2f0e9a1d1c734879f0f6e1f3c8bb856d0bfe088c12c860d223631120cfc19f02a601fc30c8f7f1012398c2b983c907a612242438085062638e47a386bf0b99067e01b83ef187e46bc59f4147806e105c0a39099033e18345a282f5889a16aa0cfc037165e469c717406d882a01fc01a83b7009643a475a93551d26053c053807300ea191c32480b7033e01b20a3c619006e0bd40a342df806e2f0c16f8bd30c1a144c1e0842485bf00dc24e8bcb07c22f0c1c8852b0b5a2f3423f891d1eea1f845138ae5146a12f45e08221178e0b7c74745ad806e11341cc85ab87de38bc7d2906a893b00dc5e183ef0a0e10741e0c7cf1cd238bc1cccb2d203e2f3a189c03707de2d045e78c4703aa38bc016815307821d1c30687b7189a4a9c8bb4147806e31045a090b91c5d02f605e83b7203e00dc95d409d8822011c70b87b7013a41d4111813d0bfe0e6479e40bd893a051c05e802f21d64294565908920a62e5205ecb8515c62b8405e4147893a051c1898037215e16ac5c5449d828e00dc24e8c210b5716bc30890bf0cc61b3c10c449d8722030c01b814704222cbc01b804707de0754717802d131a1d1c09e8e170f6e0274835822308963cf424e85af0c2215743318c0709ca1aec8799243223e1e5224ed00b188d084601b8bd8828f12741088147203e3664565802f1166414c6f544dd82363b6224ec211028e407c1408cd0865300bc306850d210908460a380370422407c6104211828e00dc595901f1881051e0a3821106522e4c1408b84865308440a38b2b17120c4e7ee90ea860f0fbc738901d2286131c5d54211828e00dc5a080370b5e184433190bf166a084430685cb1689084601b83ef083e1f2c3db91c908223d9c59f4147828e00ac10881071ec508460a3802b07de0e441084283a4061f343a98eaa828f176401b83ef0722030c0b682831842302c60e8a5b14be051c20e91f30a1a137460f4283806e0a0c6208c110b5e184450587470f6e47247b391b0850717641c880c302da0ca414186050c1a00dc60a8c1905eb16bc35690be85070e44061816d008e02642ec8037101e1f2c13a8c150b5e184418942819e0e43aa113c037165d084675590471ce21d4c10881d680e3105403842258956198a05fcacb176500de05f8acd006d086e52e851f029a441c0658f6084031adc25f41a58aba2d4a0afd31d18bd02fe0418391015600dc057c11d1f0501c67a785b50ac626bc1c74037817e057c0388e4700be02bc1838cef007201bc1c881d707d201f46568ac1006e158c1c785150fca248c687415f80e2391c75e8b6a80e30e4405f808300e102fe1b380ae81632db479e8b68815f020c1c880ab015e02fc80f8d0a815f00e405f80af0bae342a057c0bf195202fc01c8ab7157633745b38d0b012e33ac1698f831c8e041c6668197005a075471789a70e921d1c05780b10f061e3407881a50402089c1128281050616b42d5863a817f) (ReplayFast.packedGroup 6 0x157c042803b028e07ac31290c50ba9051e0a3803702aa2f6c0228d70828f00dc03683e7010a3d3c7e3901f088a0e645149015008e3eb425e8b350a26245a061c04900da157c1c883e30076030c0aa81470412209c0f586251f5a46cc2d8857f0b3a3ff480b866a828f01146b8803707de3074412911a8187407c01b8b3d22d60e62024c03717d2030c1c881d7009201b492e8f110abe021401b8f4f1f8e051c11384250c16181c530857119c9089e22283e700fe0214279851303b6104c0a9847f021a43f4956901283b729bc2b88c48838311fc5494147806e0fbc3e587b720d6112c7468be4818f005c8a440c3806e2fa41c881d70092030c036925d006e0fbc063860b0c0e448c60f8ce50826054c88d85250f9a1f2c80387b708ee482a063c06d24ba00dc1f7880f0f9a1f4c3e587f90f6e41ac22583070826054c0638bda821b16cc12d40c78b5208ac80385ed08ee1b7427840c380da0e440eb925d0092011401b849d22464ac2024c0850722075c03680370abe0704061901b263a012c0f78fa101a6031c0a38be5006e2fa4086912f00da06841f787cb0f9e1edc3e2844d256213f42388473111e239c1c980490cc20aec2b7854b0f12076a0a3c52b0c4213941cb83cf02f63ad2061c1c107ce01fc036803707de0e445a1925d166a182c1158147167e39dc209847f26322cdc1eb80c30dba169c59885ed0ff64ada0a3c03700da497459a822b0c160e442af84c3089a13f42a18425028e1f4c4188b44828f14ac310814723a228220e0c03703824a8411341c1806e070401b8be2843718848b7421198920f5462241c1893a2fa20c6c7e1147e04f42258af320e9030e73b8121043502c67468e5f1469026e27b8e7080db08442b9827b005a01141c880b1018605b403680370c8e19f40e08625013615741f186b70f4e10442d790bf205e47247828663041a1d1c37580631f52034c1c78015027243dc26984e3031909d635d90a8838319f4323857304f60e4405880c302da00dc1f7809b0c76070413a9178838300dc1f78a7d15020704622463b81620e44061816d04f6191c33e8573013600dc31d860507de149435b86ad0f96446c5f146b7806e0fbc53a8a790382310a356c41121ad026e28f847f006e0fbc04d8beb22f21f2c703841117d1026e01b83ef01362fa233ec64704f6011448746478ae609ec016806d072202c406180370cfa191c35686250d6e421c5f446b787c600dc1f78bcb17a2141c88d902f0b5e1f343e587cf1782198c76687b71cd211ec3548f3b09291ab601b86ad210e312a356c037179d191e01b83e10c8e175c5df868988fe01fc843923708264c6480282392675191e1c8815508fe01fc843841320f23a3498c864707ad19f62b983910162030c2e583e30aba0fbc1bc839102aa054c91b8413217a41e41118013071e397c33e87cd0f1a412a33ec41d09e6065c2d484e908ee3e12324c4130a4a0642323cec90d3e42da31dc037101e09d613a8c408c73121481584ab002e0e3a2ebc52b0d5916ae24183d68b2f181c626457384f602c401b8f1117c9131e29788ee842302c4108427b806e09ec0588bd8860f00dc5f2427b80da093c1c880b10186018401b83ef04f64c745a08a290c4a15747f38b43060e2cf4283849d083a0c843e692370f1a4d12183c3e307220c1c74690bd20f2397c0099150860f00dc5a18391167e113427e8573168a1b7c30385aa84f709ec01b80b1165d09ee1c880b1018601b401b8399076e407c3248047121e312a0aac037177d02c60aa90cd02aa14541f7841d0f96385c3e6875300da02c42cb8acb20ea28cc09e8b5d1d6205b4037827b076e00d41f0881907122a8c6678c9f198e11140938f4705b2441a12cc0172055067e3a891ba82ab02c40cf90af00da0e440eb815516ba2b2c66781f5076e2bac4af8259212202240a68107151d09661f78753215a096217ac2f516b90556036824f00c20e440eb8acb199e11fc28f8259010e02240148b5d1546041c1db920703c23ab40aa818e84b30fbc3a887531c2e381c3e687b91c4210448bc8223171a3de46d0419f80da02c44608258816302c40cf86390bae0e440eb802f098e42bc18344c7a03e1ada183c0870ea2385c83a87b70ea642243dc8605060e2eba0cfc0b100da4db401784c7207a4c741278061005e0fbc1c880872112067c31d87590ea22eac0eb87410f6e054c2098689014a4d6498744c7805e0fbc4b68b4f203e323205ec61d0cf902c605883910c8d02c6036802f017a02c49b6901f0c4a0fbc0438e711b7a1d442798e170f6e26c435690752286131c36d901d0a262eda36dc513177902c605e802f07de021c7388dbd0d6e42bc3a889b11c2e1edc83a9143027a131c22580b08d6f01b40fa802f006e0fbc0438dbd0ea2181470b8e2104464b62324c61d049e01840fa803526162a1a05ec06d07de192405e90af24b2093c0308231263a00bc0438e710eb213cc3a086ad0a2629346798bbd0d2a4d5c5bd46ad8aba1894127806106d64c9c27292d7215502f61278061005e4db42ae901f07de28b4738819f0a262d4405e8b568c9301b4324936d26cd19f611e82951fcd1926036936d16a61924302824f00c200dc1c881f507c200d41db920710320e2403d930b150e013c75685610aa635741398ee90cd20a3c10f4649805e))))) (q (q (q (ReplayFast.packedGroup 6 0x113427f81971f860c0c114875f0ec60f0c3c687e7099e07ec09e82d124f503ce1f3841d000a16bc079839300fa43b46808005025e10646744475974a38746c84419800a125c6b0800508310e4e0028c0f1c3a2cea079c41d000a00dc73d8031152e33a41c9848120ea1d8c3f38497060608a41e180f3241e32721c9c005083a00dc0188a9719d216bc1f3807d21da39ec69e8d65072604fc0858474892f35846914481828620f2238c10f194d108e1e686790c01107e7f9849a883b0c4404180050b5e184485f86630d9e08642d786110cc61aec36480c30b6a0fbe55a8ab10ca90c4618883ef000a336c80f8b651fba3aaa1f7c3110c2216bc0028cdb18b201fc20a901f16ca01140158663200a021c3aa8e69072a3a7c665431187de407c1888036883338745b943119f6a001466d831119950fbe01b83eb0c2216bc0028c591c7a071e2ae899f087215740e34399a00a198c1cac9ed1f8d0e4e0238005206628cc69e431987c609e48178005197241cc68043119c3a2d92183c52f11ad09ee0198fa91f8d084659085fe83b712340c681c7933e20544b1418d8102418c1eb40fd99d2071c7788d50817f142c06b892080db40bc37a81590d66007407e4037800a2f82019c5af04261f8a002c005215e00da002c06d006602fc10883110f96385c002818d006641b45b6418d80da02fc81481da817f02fc002804700660e4a05fc31907c201b47a78033010a0c1c4078605017e28ec5cb8569018616bc7ed40bf901e00cc036860d017e15a413d8b6e817f00140198bbb031a02fa1c9cb6d1ae22d7a18cc30706230014019920316cd0c2e5b0811b16cd0c1e00287cb1c2e00cc7e18b5e8577252c5b6421196d601c67a7824f00c215a4061820903d618949468fa2800b0014019807116d5051e3a98111011101c693b806c800b00143a987cd00da00ec019808504220f84038821100da00cc04280050ea61f34407860507de15a47e382bb147642ac8bc8146857701b4019856907c21d4c3e6880f0c0a454c3068b6d0f3616d45ab8a4d1fc908460198b6707de4494002407196a629145cb807f22a601c45dc41e98ad20c1a062cb5902222212002c03316d601b401b803303d202240628085010e00141f181070076498c5af8a31168e2d84040811b16ce0c640388b6f0efa2db20f4c03316d601b41098033006e0fbc5af8835217e2db2062c033006e0fbc1c881d704222d1c0f480c50f76041c08b81090f9e2d6420e91470fe213cc5d5927f17650846982808883d300dc1c881d70066105c03683ef168e0314083810916b21fc40438001072a2dac0848b59022e041c2b48213217e26545f98537114a49fc44f84c51755076e0198b6a82bf3d9401b41558a6221da062c089006d00ce03680c503d2407c01b89410ac600cc7dc820502a900ce062901f006600dc0af8fcf0f71055678d9206828f3f5c6724033a03e34541c8806d010a031480f814703ae00cc24b4147810a031480f81db00da00dc98e815507c23d3c08381e902da4cfc62f917b1582051c2429041042202d45ff41db872200dc062901f02aa4cc40eb806d1f7207a474c8223040a48cc302931d101e1f2c70b8e2118bd055680f8d1502aa031480f931d0722076c0eb8c5f006e051c23f84110a3e2bc404441db818a407c98e8037244e317a0aac0c5203e4c7401b8d0b18be472c90140c5a03e338403689410189051e5658d0e818b031480f8b2b1a15031680f806d028e317a055ca251c89012608b8d0c806f0aec01b830b009101be59791e717c900de01b8bbf00da00ec0aa80ab009205b40378037082e03144a58a7b189607ac2ea40c5806e2f9c15d80ab009205b403680370ad23f1c80f80df018a076c7888b2e83b705b403784170642076c06b85150df617c2062c06d015601240b680df006e3f1c03f815500de11fc20990fd018a42ac15582af1452091411580d710990c1e367909e85b30f9c7b942bb82aa0c42158c8a904a2231a108c48507c200ec10281271ff61b5c0808559004a02d416c856a82ab172c0558493009205b4036803707ce16bc0aa855f1f6e09ec18381c706e620a41ea82b120e6307c3068210856301b4814804902aa011c211803717ca01240b68155015601b40c683d50562071c1b98828856316bc2b4830682ab16bc05583e7009201b401b855f1f6e09ec0aa86050b9a0ac45e2860d17a50ac61f3855f1f6e05b413d85af060e0dcc0e3806f00fe105471e83d5095e129c15882bb0a0a25a215dc2bb0b5e157c183810b14ca3fca15dc3e71c7a121452b8ff2856329bc7f9415587de107c3e6876b006e01b402480ab056216bc1f3816d00de2f940aa8e3d0906120424282bb252e294c5ee8557060f084c98a42bb806e2f52158c3e708fe38f45df41b5891643da055c391009205b40554049836a0124036803720522f9a13dc3e70c261e6a0dac1b5010a00dc5f3806d1e9e012401b85af018618442da86630d76294c32a41b5836a00dc5f18049006e480c56587cb1c2e3f0c6108419183d06d6024806d0b6a00dc042827b14d62f2c0da8c4084f701b4024803707de141c88d87cd1d9a2f9c1588bbe836b16bc3088fc700fe10540da425b88ce2372113c4f725c5007e90383b7003e20ec03d40498092172a0a3c3b72591030e2228fc680930c4402480c300da) (q (ReplayFast.packedGroup 6 0xc3e19f8f2c85f3192c22a429191be237437e88e085032c745738a190e02279212ec68524a9076e2d68fd90e69072e0e589c513a1072e0e582f305de272a0e5c9bd05d626fa0e3cfab0486180207cca3d11760bac17988b081e326147248a130e0e278a044c96f0e0625c2036cdef1ae5008e078806d061e008a036c0f90112000c0368cc8836b1a9c16e41138a1e2dfa07cc0f300450226011808901e7085c49c408980da0224001901f16c50226089806d010a008c00180f30112072c011808501e602241f585af00fa10441eb848708ee06c4817811300da000c3088e110aa2258c0b786bf036a071c70e80f91a51071e6398c8903aa14341a2860d04b906d663f8e1d19ad02261f585af00fa10441eb81b10c2e083c708808881e7044c0368003036a072c3088023000616bc2ae8663133e1aa422181c701e647ca0e5cda71c3a320a0e3cc851c3a36a2089c02307d638f42d78611038d01b60ed802300da06d41f5902f039503e667281130f6901b60da802300da03e40e5c07d07d63d3420685af200618440e540f980da06d4011808500fa0fac7a6848d091e10342d786110aee384458b855101f2258a13fc53112c2235a0cecedf0cea0b7207cc6bf033a3faa036c02300ae01f41f58f4d0522008c042807d07d63d34246848f24ca10342d790030c2215dc2a882410fb2258c86382dd01f201b403e83eb1e9a03e430985af0b921afc13f408981120a020e5c5770522072c10841db804601f41f58f4d03b6015c148c40d0aee431c1d286a109210a062e8829124d5076e3088023010a10342d78e1100fa0fac0ed8f4c833b10342be8545033a084213fc40d1c223fac2be85450032024207cc0f91a35089e2879290836b3f2c01140f5867e43ca011c02301e3000c5928cf4813b1bec2974023800603c404e8085203e000c0118b251672126c001901f0c2216bc87587530f9a2d341fa86630d8645e45d04023964a000c5ef8147000602745928611010a16bc67c841107aa384400a80230cc6157436486bb22a203d4854414787e200b4816409d813a000c078cb2519910276592809c8177112c266409d813a000c67b409d81760ef404e82270a0e407c078802f082a01fc001814721d61d5c3c981d50c2200bc20a807f0b5e39c479b83bb0012382c2a383e30cc606d435481170236044424a81d708860e3c00b8cf919ce484c65241478c2216bc6d483e3036a40bc0a3422787f60ef2078c003005e43ac3a987cd0c2247cc078409d805e16bc20a861700fe021404e81d70a1e045c0dad0050cc611dc13f40f1973e0c6420e40bba03e000c05d80f121d61d5473481b5173a282c64141b5800643ac3ab87930b5e089c1408c8507c63e3c63286110cc61aa49a440f1979230b459c80eb87ea446c84b8a0a8177407c0018bdf005e06d40788b9d1906369c30b803f07ea34d45838b030b5e3e8c331820d0d52021c6dd80eb25a21d643a8810f05a639cc7388f370f56385c70982f90176144c15a40f1a03e000c5ef81b5083203c220ec5af08ea2dc2078c41d01e231cc8ef8d2881e300bc2d7861701e2319423ac663022211ec354933c81e300bc1fa908f23be16bc0788d36883b16bc5cf8b71169a2e3c88580f19f460834078441987e2000c01785af07f62e746418da71a6a00fc0a28e19021e36ec1068fa2836b089c00181b5005e0f8c817808703f644921fdc4f707870fc48e343bd80062f7a1c9d3090b261cd21c2c29b06d906d604081b51b9903ae3a88e130eb21d0469a80eb1b750c661f1902e862308642e742df89ee11e47869188828f044469440f1849e03c40a383bd07ea356c6368c6521d6065c1699230828f0b7c6368d212406051c3e640f1979230945fa920308f60b4c08987cb0f6a03c46bd8c34846304e43d9881c844f00bc79f41fb87e20fd464240f38f9a3b3411340b78c9602da044c5af082214fc1eb4037878e0f3481585cc802311ec0888ec28007000c6a780f2800703cc81480f30006083485f4003800a2f840088003000a33a479280890b5e03cc30b86630d520f8c817901f000a1d443ab87931a021edc00291e7070a2e8a008c037000602042d783e7090a38f48768005002249e462c800503f6011c0028e1704610c0e242838b070e005c25b902a846332e48198d0083f71d44181808a80230f9c00184851c7a16bc04090ed000a03cc30b8c59000a04842428379008e407c3318303199634045b2902b032e479c0568010800700140018ca6813b10547088fe6800700145f0809d01e61ecc0018311082204e40028ce90c2e08c43a88e170632316411e907f1c0a07ea18cc005146632e2188c411000a03cc30b85af210e2f84118875123923162001c09d0f6604e40798617000608f420a907f1c0a001467481fb85a621b204ec5af07ce07ec876800519d203cc30b8be1021e0274098881c813b43b403f800519d2043c181809d01150c0e0178cca813b1d4462c83fb013908c60458f6b005e0bd20fdc0f3049e01841188003800a31640028be1000a33a40878d010b2a3afc0018fc881e703cc723841d006d03ce1888005083a03cc01b8c5915622ad429e412f8a021da2079c00519b60f9c20e800501e640bc097877308e904be1f3902f000a34040978319000a41cc600412f890a0fec1f3800504da04845638c0f187a) (ReplayFast.packedGroup 6 0x6e2024c5030df6022429b88ef0df6022429b800308da0124281809d0c0e0fc428180b9216206b205cc17d0df63954354855d203e140c04283e30cfe3ff4332872d1cca430c413820f08c633046148c4316860d1c05f409d80061bec236853706190226024824f0a0602141f186fb0006022436f8607203e15742368a170172027436484b3095625cc31c8fc722d2392c0b490a713aa0bb44e440b980061bec236855d049e0f8c58886630b9e0f4c29784190cc60f4c511901f07c619fc16190ab139245a405c89ef05e6429a044c2751f960fc42818003000a0224104827707a2027423a84ab22d230ca13bc08900061bec236800504ea0124281808511de09dc04e447588421f343a98087005e334a235c1a91d0d09d67e5804907e2140c04286fb00060014044846b08da11d413a82778aba08241f1866307a609dc20cc8d304ce106405c42778b660f4c1f1867f058642ac8b48277017236fc17080f888eb0c340d6c17d000a1cb423a8c33075206b223ad01f21262db2235c08900921bec001846d0a5e11aa236d1391ca6198a235c2090a060c343548fcb0a062fa4231d01f08b62e6c5d78b8d08f2046c231445b87e2424a186c8f50dfe23ca15bc2b72166279a044c0050006022404e855d0b9e09d6255827481130f8c37d80030c8a01240448fa3061a05f220cd0c521550c3600280850cfe42ac13ad16919f9022637d8fa30aba16cc2e786d50cca1ec2024c27500920f8c37d8003041a191428180890a6e106213ac00304ea022602486fb0a06131a024d2590c0e000c02480051d2233f2024c45b0df614d41f18003041a1914303820d0a0633042ae85cf011201245f4408988ea0c34396808888b7181c001816d04ea000c66086fb0a0614bc22d4463805e449a22dc3e30df6000c106864506be11d220cc20d0d9e49ac1f386fb097610648678476812b04941f380948847285c3048cda883f19144d4441da2721bc435083d687ff12cc2e743d18a0623ba1ddc8bd041a497a1ccc44d141d0e56017908486832cbc146c03f121d09ee0018d0484eb1bec3679253025a08341af926d22723ff44694145a1d61f7426e40a18802051488987ed0141094e80a8ffe84a3385c3a185df1ead076e01f822f2269071e235846c81e3261407881c70e361c3451041c781e226144f7870513d506e63038ce2836b047c08041ad93fa27643858a0082e30a7c146825c8113022438b870912e905be6f1852f01e103363ca80cd0682094a066c8cd04a222b205cc4bb030e130202ec0b91d5500de104916e806706d416d808107ad008e1e38b0a8007008c3088033082a16bc5928003093601fc7088171073100ce59280030936008c2da86110b5e3f1c81486630cde05bc13a86110b5e198c0118fc70cde3ed401983e3164a000c24d80cd0c2216bc331805d00460bf4814816f0e5a3f1c3378fb5203e00cc5928003093616d42af81db23a209ec39386b5038e195401b81ad02721ecc43a887b08c606e213dc0230c2216bc3318fc701ce09ea0bec17d083a23dc38288fa82fb23d4478870311dd00de1e680b5020a05f401b4325a4ca4b12089c49302250c7e1e98422818b020c062417182e2107a178c47f12bd034600b80d0856f1c541dd42af8d0a161213bc48504ed090e12a82b683530a8c0d44231863e0bc2108d1c51ddd07ee1d48e0283bf0df451741a9855a3d220cec3cf0be506660bb86ae82fb05f468f405d804616d43088003164a126c2d790291f8e198c337805d088a1aec32a816f855e067202ec5af0c22198c0118fc70cde3ed40018b2500660f8c24d805d019b08c40b7405d8b5e184433190bf00463fe47e3866f1f6a407c8148003164a00cc01d83e30b6a157c24d81db03f6153c0cc824303be16340d4805d033a084432a83d10876033426880c1035a04e442391830371090e0018b2500463f1c22185af0c22198c1f181fb0a9e19bc019901f0b6a157c7da849b218a167432a823108760e6426885f50e7213cc0dc8c2f08b630aa0dcccf51ce200ac5b1419980460f8c0018b251f6a40a40fd854f0b5e18443318fc70cde00cc85f8ff9007616d42af849b0cfe166439085890caa17f43358cd9072a10ec30181b909a206643478e5d266507ee01185af0c22198c2af81a10bb209ec6f1852f0d221a5c46488f511da11d4192867b0a9a1eb440b41db83f637141ff8c80835b06b46124185830a01e20d6cc2f1792124460d419d8556090c14a40cd8caa02d40d680cd25a5017635a85af10063b7c0ce8e4b05520aac0ed83d11f7e02d402e81ac84a7094c453449b810a2bfa1e0c3c1018d125e0a992b2892335845fa445b951a30b2068c43f01a2116a0e3ce85038d11b6236891080db124403644199426106450a43eb87d6125c38a871911f9125e467870f11a1125638e8717119d124624a84911a01125628c904d0a0635b2248c4f919fd123e27d85051b61120647b88fb0dfa23e223bca17142a1c044f14475919223bc38588f4883b1c5c38488fe80db01b468342e990d2225c174889888331bf450b43fb9e4e33a202cc059004d0fae47c88f70e222332118c08104610f561ea896b129209444ab43d587aa0954129894687ab251412b8954877b3d141de8a190e32279a1dec7150e261c3c4f243bb8dfe1c4c4f4433f920625644ae82eb12b5))) (q (q (ReplayFast.packedGroup 6 0x3f7c74083c7040a078c78d80e7073e19dc79142838a4a102c31783a90916443432b84ed08a2113c6fd86e31e8e169421f859e84fb0a0c5f44049882e33cc0248cec80b709f402d440d8506104202dc40d07523a5c02d4411882e000c0af8be684fb187420883a90cb215dc74b8451089e492c2fd87a10dd637ec7a3859e80b718741d4805b04f9057e0308fcb1f06041c0af8cfb0362345220cc00319f50ec663084170006317a0d8c3a9127a154c8b183e500fa19640df81b1055d080e11785a909162a3c081813d05a2080c4c9438d88f616a49ab8741001a1e921bbc7530f9a28e21aec7590e823dda1acca3906534b743e541b58236477206cc1eb237a19ac41340c9800a36aa03bc0051859009e064802680170ca41bb901f075600d400592ff0c6a0d7403b80d9036a1a0c2c0835924320e341e383c90762195c3d741b58756014474e92eb0c9a06d21bbd0ff06510d762c385911d3a0f1c90c43298652407c0954329a03e340a10ed2d51b7a0fcc63e420f87e210620f7c247043a260a061c00519ed002e80f8ce10016340c194820f07561bec0f7860d2032144c87f80c306ba31c483b83f319310d761ca8cd086530ca44a083291cf6002c681860d06ba30c46c4851311de41dc28f8eea86bb0014681432986ee002c681860d065223141ae43298016340c30686fb0652406c28984c6865300146188c871b120ca46e7437780160edc37d81ef83de158c74085a51ffa19a426d42d7800a33220c4c12d006a0f841c484451032154c7fb8f470d7a062416b852086bb1bec31f8cef000a3bcc47c42f1800a315a12ec0051905002e80f800b083e12a40958d1708160eac028839f08a23a74178825d0cae0d662bd8d1d1c2a01da1a8d2d70d71025e1ae83510565002e66d843d083e0d64018809715b2000c73d901b19fe33a46538c591a0a100400543599a0e10f420f88c507ca149473d8031076e44a48b186730586039c22483770ca6148415482a706b21cda21eccdb087a2f8221fc5750d1510f620f8d032036316400180011a09002e2d4822b0015108e0028cfc883f407c04d441987ea199a000c22d080216a43e489310ebe00021e8c2751455026e04d8ce0879b00ac81643c3878e0f3414743a38d060e8a1a3c00519b10cce15282a314050c3673d8be08003000471b42df809e357215bc40d251d09d639d83330e65080621e843f0205079675d8eaa8137026c681812b800a33ea04dc09b041e026c01c83e50952340c68782b7075224f48b18553037e09d409584fd1f0641bc256816511de220c601814118cd04ae1d4893d0aa600e41f29163088a09d40df812b05be07943058df91652080216fca4504022eea0f2c1bf075213f44fe84250a561f2c70b81e4856f026c6818d0f0752458c0df8eb902fa0b7c15b860b1772367c0758c98856f0ea475c9163037e05f416f8443056d0b7e5d68c8d1b321d746f841e599363e046fc409b8136340c16f860b07520f840f28d1485bf2f9c04d8d031a1e4dd41f884fd20ee3342061cc15208a312a04dc0c321fe1b046818d0f0136310460a8c4b09ee411204dd0ff0d820fc416f860b1b3e37c4017809a85bf43fc1f882df0516366216fc3f109ee462483b87cd0f92367a061cd030186182c16f8d0f07e20c341a38b4118822f3c62581bf1efa03ac2b18c14868f340c687860b08b62ee40df8f7d0ac60f0c5c5430d8752159c625909317710b7e68182d589fa343a161c63d243d0ade16f81071f0509de0028bde83bf01441d58f9d04ee077c3d79219078e0e7a145c4fd20ed09f6925906884f741746bb41b5878e476a0a5c14b05aa06d213bd1db078e00d41d58a770719080629581fb04023d1a13ac3270752468212fc7710f7d07de06b80df043a212a0f2c7eb037e293a070c59b13561692039d1e11d55012e1db893d1d7a01f401a804b1df601cc0f281f70a820382068c02501a1083e1f28144837f0ea42bb840d140a19620d1c00519f105f601c83a904fa24f48b191590aa6039c157414f88aa0a74154814f0d4641220a2d12903be476a061c3a911b502e61d492b8813b093c03082091e9e0272044c0490df6000c23680b901121b7c27f8422817313fc05c8049028a1b2492c8ce900061bec236855d018608240b48d050dbe285c50889c702fa286c078826704be25fc4dc81a3037e1e242a6417d8e5a38ac4f4829905ce200c4e94145849e01842ae86630b9e4944855867f218a13fc13383bc81731bec6f1804904f61b7c00186fb08da157480f80b9142220fc061820d0412083c674814504ce0a2c4bf89c70346303c6c78b8700564bba0a2c6fb01e227a433282c30daa271c34e82e713a5030e02480030df609ec36f83e3083d02e658885cf041a33a405c86df142e284450e82b70e1e1aac1338a1b1b1e25fc16181a3138d02e610780031bb630ec001820d041233a40a28d94813b0f8c2b480c32185022613d80498df601240018e5301123dc400286fb0092027405c808907e2140c001827509563f1c8b4817c84eb1bec297809c837307ec8b4840f152506b640a916882fb362c83b8c32817f0f8c90c81df21e902e605c85c9127102e601c8b99095614ba04ec08907a1012633180030df611b42ae8089009202141e88537090214bc33f90ab1f8e267c64a812d0621022602480030c1a) (ReplayFast.packedGroup 6 0x149432b91eb0421026e04d929282bf046c5ed41558752052420780571fda05f48ac831d22d215747fc801701ce10dc4f981ad02aa047c90980ff8d4603fa0aac40f00ae3fb40a4841706221884672925715de0554547918b14a9055622a852f053a0dbc1404151a3f60e92072c493082e0392089d0fb11861a8c207805724ca01fc122829b039a044a0a6c4170926123c29880df10b204a606b8cb282270e94728869a81ff394422a848d01fd03e67b58bda81cb143c61340598082016420b800319c1016602c8ce08137105c3028953013501661f1832718a6338c7078cc48083010402c80c4801b044423d800c818b00145b1405980820164013804100b2466406240d98ea61dac94590d2818b010402c806101b22dac07280c516da2cbc5ad83f316b22d841a6819e81b30184020805901b201845b580e58926072206cc0c5081e124c06c815b1dea2aac11c803307c62daa06cc0d9018b22f406283b116d503165b6805702a2459416d836502ee2ddc24983f30f6604e4062829d02de346c207807f16c211540ec815e818b124c5a08cef16f20314006c5a905a60034534405980c2016402d8b6c80b34dc40308b2f00b2124c0e481e316a60fcc04fcb8b011f16a4072405980b22cbc04f8b4716b62d642d48f0a80b32cbc04786050c0e2dac249805916de0dac292827c813f2dac07c8493022a04ec089881f013d03662498115027604a204fc605168e2d6c1d4831d01b20bd404f8017032e080c5b4411382262daa094c493082e089c0aa411390f2124c20b862902264c0443b40f9965e2dac02c808f0c0e122c205814d1d520a0c5b7408f87e62d1c283822f057d01665b48493061613dc23c923f22d10106020812900b2009c020805902520184047818d00b204a403081b50a1e105c030812900b2063407c80df092606aa0dac0f91a36056c51c8c9d0f9a1d4c5218bd68357103c02b8d1b248248140998877108e14e426c9325202e45642c183a4831b105c030812900b203e4249853112c2037c42c81c9264903e607c816f8752456207cc17722ca346c09e83f3089606341d8816f01f2446a0c6c3b117cd057e3218437200a3f1c0b4894d0b820cfa07cc7cd0f961d4c3e18f6b081a311a057c3e30aca0632047c08f07e602bc68d80f92235033e1d49159019e20dc2bd926522d2189405b843703e6415c22a40f9827a124c08a83f30b521f343e587531ede3dac5ea40b7875245a42ae89f30b4902be0478493022a04ec20b8d1b02b625840aa403385ba1a94019408fa2ca015c0a882db117a0d940bb807f07e6124c3d98139103e023c676905b260d023e437886d053a0ba417382eb10d619c443e82870356082405b86d880b3057c02c8fcb18bd0166030812902be0f9403e8059015e082c047810707523a44193893d22c615842a98443007e17642498cbf01ce1124830843901f2102c97940af8752458c2218e9119de0f941938059007e3fbc2878119015d03e67208d9c815f3a2c3b381da80b300e403e8493015e231449c8fcb040e33bc1d4893d22c615842a9816901ce0abc16184490db20b84810843b01f215041aa836500b1057e0af8359177d057e0af83f306b206d462a4283829a0a0a13ec40b07520c74009839f07421144227857b035a1cda0afc12900c2124c0af81c98c4a07220afc15f06b22f3a0e4c3a907c645a418e855d041a0b0c0099313155a1b2a0b7c111195904a603081c902be105c094894b02de09f47e580af19de06f4656427d82de105c4a5807f0bb2124c13e83e30c4a157416b841302a6463491b9079021a004c11c8b991cbe0ddc1e98487102a198a1bbc1530826115c27885250de50b5e5f28543078909f66778417129616a41e28c47246e08e412481bd17f909260a9918d003a41e4209848b24764ce476f864b092d05be20b894b0bb2124c1af88c517ce18942ae820d26d2173c3ec93131c9e497c1248e2b08d63fd40b78a828253057c1f98493082e0ddc16b81d702522f7c90d8fcb07e209f216bc37707e60b5c5ef4377a2962f7a16bd21b1f9602bc13ecd8919de0e3469c40a38b523e54480822305a2028c054801d26a107260af81c8840b390416b41c9800a33ec7e583591791063680a818c82bf0ddc755404182be09f402040278752009a020c20500820eea013c83700ae01fc1f280392436458c04881c9004e346a020ccc121aa1d4c3e68041223509f613e815e81db1ddc3bc876b1cd241f407643f181ba14c406f88ca84fb08148cc8415082e000c0eb8129000a09f46e983f1186224e490d8f6901ba082c6c4803d1a7233bc0168f170e8e2fe21f8c23d0056435408b87550eae39a43bd80d717f2453c0b9427d882e000c00283f104fa486c7b48d89007a00b486d427d87e2001420b800321b230c2102c061040a09f41ddcbe91f9634521d8c625077509f613e842302ee22f48b28d1109ee11e4249856307523a0492484431a621e6213ec3b104fa015c20781771a360ea41cf813d08963aac3a887c3081a37d46a386251e2e0eec678440d87e213dc910427d8762001469d8d8b04fa290c6ea8759032e48dc3a082231c3635321d8c00500fe45940a48dd707c609f46ea8413248248dc086848b003a08e499c427d87e23532102c0610179057e0af83b1081a09f20f1c327079615542b181eb0752)) (q (ReplayFast.packedGroup 6 0xc123860506220b9404b88a911b2237412188c68173015c3f580b8829f48149b940b98036093c05c414781ae3302075cc991b3e03ac6f8411589ee143464b410b8c1600140e98cc881ff001420b800319f90376106817d0d8a18a41c990168163141c05840d587d21214092906f04b212fa067c68122e1032631291f4806f0fd41f98c8e803700dc00d8b5e8083037c42c401b882e01040018037003607c40644041803600dc05c8346803700dc00d8041068e00e418e93750bb5010601b804119b9006e01b80cf01aa0d1c03083e10fd619641d4801300361a141c48923037d035601b8c53019e00dc07f80cf006e001408580dd19c60ea403080d5063a15748b480131592111c0a6901509ca3394303802b0439042e01b8bda81ff00149ba8cd881bb36b47078d7c81ab383c6c140cf806e01040678417000636ca067c041006e00146d38c771b6a383c6c080431b65016e15d8b62806f00dc02d80c4809301249a7405b80b6010401b936f16cd016e030805b00c2010401b8b67019e2dac5a3926500fe06e2067c037019d027e04f8bb8819f2db459783f516d616a4117831d018700a449840b189fa2eaa01bc041006e033c05880610186035403082f10c3a00e403e8415047a3da47ad8295003a3e0c1898889133e160c22040d584ba105c05e81d702ea03744b083f08187035406140b18162033e01b80cf1f9604aa067c037004e00dc02080cf0186001462b80d586ce075c01c823307ca03540928893040903560028ca519ce042c1fa8005194a145406a40cf806e010406740d581ae04fc81c905e819f018401c80cf0f0e037c01c82330f0e0f9403e90b107523ae46a48cef264a24f48b18169088a0ea448c80d502aa249c25584ad125a0bdc48440d58752102c23f8e9707ae3d1c34c86a5125a0bbc48f40cf81aa033c7e58c8c81ab3f2c6f840cfa43600fc7e5890f1b3100de01b80b1000a105c20c40b180c2016a04ec12d06be147c85d40499c464d5a01bc041006e01240618277013a075c0028eab0ea61f349008cfc813b04ac04e81e50345027683c80b10d1101c68f3844d12cd012601b804100c201c4024407781ae2f5a038c07f24ca0ea40dc807101be4c944294071875220dc2ba840f00fe49940fd90fd22b205dc45e829d05f216e2024c06117c60124038926100562584738407180ee01c46854077a1f6088c45e8be300ee05bc0f9809c80ef01dc6f8409d8c4a02da03bcd990d9a3aaa024c17717c601246f883f300564cac6b740718ad23f1c104803b24ca22f40f3816f01ce066a024c40f00ae033c0524037808200dc02482f10846001403b807119f501de0028e0f1991012603b9247005600146e89389190500de01b804100c2012462d847f08160ea474b80f918bd0126020803700c2012404e840b08fe0ea474b80f91a29027623f840b07523a5c07c93751c1e3342024c04907ea00ec18e81aa809334340308049013a0ea40e4811510e101260248061007e102c1d480d5063a1894009839f016e074479b40d596362c642058e9702da00fc1fa802b1d564b547398e711e6e1d44303846501aa11bc70b8df3105e0dac2f285e3056a27744eb89db13c21a34228857b26ed01260248bbe81f30f8418e9169002a42ac1eb404997c64dd45f4834117b100de020803704ee001407c8049190e3214038814718d9012607c8049000a374c6ea80711c1e361a024c04904ed03e60028dcd000a320c6e88329130d00de0208061006d012610783cc806f03fc01b80f90091053634283a281f3105c30280f9041e05340a790930a2613f46fb414f8b2e312a0a6c4170c0a03e41f086c706c2438c5f381fb051e06d207cc20d03d2494c92d86cf03b60f3c2d9814f05b22c140968537041a0d8497b81af05c60c5a024c20f0392012204ece0f1b310126620802b01f239c201bc0ff029a083c0af803705aa424a01bc3e10c0a00dc1d491690aba0634223844506061aec3618169039a392c024819f04ce0c5201bc2090ad2027401b8fbf02e1076e1f085cf246a174c935814f0975057e5f383e10c0a0ea418e91690aba0c9c0c68019088e111425584b70d761b0c18181690092392c0ed815f04a5076e43b89cd05da27020e6cfbf1d2e4b3a0a7c14f2155053610781ab07c6083c0a6802b064e39c427e8ded1b2e383c645414d864e05320dac15500564c948658c5e835f06bc726824d04d105f62ad8bf30d8a0c6a07fc17d01fe00ac1078dbc81ff2f3c62580ff03b506ae6f88c41191a00ac9c4419fa18a3d442cf418d8aba45a41d4866300463a5c855417d8752189446d415f94de140c541415589fa14546ba40ff9c2e1f2c07f8424829f0df474b414d9796310c1468c1081ff13f462340f989fa37aa072c7531d562f9a02cc33500650106020805916bd026e909824880b30164020834680b3010402c81f101360ea40a680e51585026e670809b092605f41d488370af615d48ac840f00ae499403091690aba3fe4671844301ce10dc22488150cee03fc0a792b508a2025c7738107231603e43a987cd08363394310835081ff335c44083110c4233944d087df0eb603e204dc49302fa0ea441b857b22b2103c02b81491fda055404d8cd7023e03fc94289a48137103c0af80f90eae1d4c3c987cd01361144283848b00c24a4c302895319ca) (ReplayFast.packedGroup 6 0x35c8b9406380c605b459780d7062f0e9c8184063861a0c5431889ff02da0ecc06f8b2f01ae00b40318929233e1d1c4d88c2e862b137c606430d8c62410a0f7c097061a2efc80f8bdb077208b42ec81ee8627146c877430d812e0f6c03e816d0bb20ee417c863103ea01e4943830b9aba0b3c293430388063be42c0839c80fb01bc03e80c50766409c68541298c6240dc1dc81f5030a10ca03ecbe300df01bc5eb830b189e02c41d684031dfe3d4c18683e900fa1764189841d02520c0c65f862321e20854811855f07fd0c0e11683e90bb201f420e8cb1197e188c3ae85d917062e0430486df060504a606f8b7d19ca04a44978d548627146c8788cbe861b02c420183ad0c624462185c30b189e02c41d98a63196632dc03a8cbc86172f5c0588631076610cc183d163095a3e0a181c24713750be6318922a85ef0ecc0fa8631240e01e4027804d09dd0bc627f89a280df0d9c03742efa56e06fa171c75d022901be037809680eb1b9c76d406f80ea0b8c5df82ef165e2c245ef8bdb00de20847c042efa086188c5f342ed983e1d7460942e98a524b9c7009109031d0b8e2948631076610ca002c00507f50b6e002847081fb001407e42d7800a0fba16ac00518e90afe00288ea8577001493c42b5800a358a158c00517ed0abe0028f1c851f00146f2428d800a2b3a145c00519d10a1e0028c3a8507001461c4281800a35a213fc005180109f60028c3c84ef001458a425d800a2c4a12cc005161d094e0028ada849b0014307424b800a2e9a124c0051b25090e0028dc6846700146ef4229800a379a113c0051acd08760028d02842300146d7420f800a2bd2104c0051bb9081e0028dd8840b001461b4203800a35920f9c0051565079e0028d0083cb001468241e3800a341a0efc0051569076e0028aae83b300146f041d7800a2ea20e6c0051bd107260028d6a837f001465341b9800a34fa0dac0051a7906c60028d40835f001469941ad800a34aa0d5c0051b91069e0028dc48347001467a419f800a30aa0cdc0051b8506360028da482fb00145804171800a372a0b4c0051745057e0028b9082ab00146c8414d800a35fa095c005170d04560028cca8217001462c40759cf6042c1dc8afd0a52487453180750bb22f245e689f517a501d61dc8529086618c4531921d15fa39ec2ec8075186a30bc60d86df09fe08b44db91cd140101d61dc85290866188c31892ff14c648744d990f9006a3ccc8e885910b1e01d403c804f114639ec2ec811503120aac5308a6f049608b422689b4822b08844cc410b800a0c3207fc747045e24ca075c00516c9039654483ae81bb18cc76b40c5800a33fa05cc00519b502c60028cb8812f00145f04085a3fe3dda028c3e9090a049425f4043882a056c604908a806f04fc965402981ba14ba002c005005204aa002d01f000900a6014800500a2105c903800a805300a40ef8004805300141d5805108160e7c22880351d1100661f0845503b245fa00ac0e7089216e421c83d6800b00540628005002a006467d401b86e6248200cc01501fe006c72380188037006c00a810a8033005407f801b002a001473a8bde802b00545b58e9100524dd40428015017200a401b801b082e000c00c8b43171a2ed487587530f9a44bc302860d031a1b0c5de4019810a005405c8029082e006c12780030c16010c1168247115a22542e282190b8e0b9445784170036093c05c8003048e22ac32e860b010a00540148037041e124c18e83a922d22b240098019029a111c4c586550d221ac440887ad0a9a152429d89f88087105c0018037041e2d245a8828b165900de20b800308fe102c01b8a4901f100de00d84170006093c123847f0816182c01b822d104622b444a85bd200900de23f840b145a03e2014ce910086005405c8029012e00dc5a78b3d171202c41ca4037802a02e401480970172105c001820f0036005428380370f9a1e3407291411665039683b82f48053025c20584170006006c1d4831d002600a41d0856d01ca2d3c59e8001175d039600d8507006e1f343e987530ff2021c5a183f90bd5025e20b801b0006182c5b64037803610848e083f516a9005601b83e5064e00dc04b80150036093c2ed4097806e0f941938037002a02e400d8097010a06c43ce80ea812f0ea449e8547010a31c401681d5034e1e0471f91b70362326201bc0150172006c62f83f515f203943af40159d22006c05c8037049e105c0018247010a0ea418e855d22d2004c00a80191592111c0a6898b0caa402435d83ed031a181404b82291151025e12784170006091c4548e6704562f4201bce9107c60c9c04b8417075209fc1d48097082e006c12780b90006091c0aa824f082e000c12388a911b608a43108037022a0c1a0aac3a9082e000c306860b049e22a412a889b118e08641b18d18812f02e41f18097064e102c20b801b049e000c12383a9063a15748b4801301be0e841cf857b13e605540af888d0b0e236a0afd169075227cc20b81d1016e188429c885311ba11bc46b415581be006c12786050c1616940a381f9109a0b1412a8850812f0f8c1938096806f00dc5e58835191d025e00d80b9010a102c12784170006091c1d4831d22d23a5c00983a1073e15ec228844f13e606b40aa88db0b0e057c04b82b11119057e1278219113505562ae824f082e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e202ec2471099013604c808e807b0134799804d24ee00f404f824a807b00f402e80a0809b00f4050804d00bb035c200805c8187145c2858208813f017c0268f3303dd0136073803d009a10042ec85a9045e027c06191e281cf00f4073803d1f82407c12440e79f8204aa050c03d010600be04c802f1e6601e201ec03d1f96039a01ec0971e6600f4050803f080203fc5ec40a181ce3f2c05040e7807a036e02f8001043a037c99283b310a502860008bd6810b217403ec8530852216203cc001016100f601e804d26e22cba026c0010bb20f640a282f6807b03ac10e9117012d00060b6809900fa0002018cfaf1f21000601e80011c8e0132000c099007a00040b68b0d005d000601e80011c8e025a000c079000205b404c8189007a00c40f38e9105c60534042818c80f301e4000c16d0132028401e816d0132036c723800081b7093c01e816d013201ec0c440a1814245f400040a1807a05b404c8fcb005d01f60418000807b02640b6804d010601f4249821d07be00f4018803901420ecc3e891630ac2112421b81bb16d6343c6708f810ec21eec8f38cfa8143013410e88c519de00e47cf8f83013205b4041807d092645f41d987d122c6474c11d901101ce061c31f82e11a2e1aac4e189cf05ce277a01ec04d043a2bf409483df04da02640b6808300fa2c8c01e80db09ea33841168cad0142345a06dc0311a1d013e2a980148063013402780310c4622e2018c04f009a1fbc06d8031009e01340bd81bf023a408c171417b9f021d7c3c692b70515036e026804f00f73f2c05c4031806203aa027c04d043a0ecc4c4404d82da026400040318062093c544800a806302640b68001006201341dc8988809b486c005403180c22a240b68099000200c400591930516445c041807d1cf60f947c1814504f207d490383b7030a013c026807b22c639b40bd818301b63d7416180e7056613ac19b82e10dd2072c2848171037a06c204dd167013506ee1d6830283534c945b540bb8a5602ea044c4c30111034614d81a88043008406841b790ce000a0d0c3151c79052e30a8002817718841cb40b788760f02000c001011f3ccc01740638d321b4200fc1b71f9a06ea000c0630802007c005800105aa24d2000c00102bd01e600580ea80bb08bc4d6401f80c600bc00f81a103b607cc02e80ea80c700bc7998096805f00bc2008063011e32c2031cbd7005f01e40c4802f04d2018c0008079031200bc13480631f823312031c06301760ecc0a58bdb0616478c18b862300260be420183a1073e15ec7dd80b7053a07e217cc06306160c5c07386230bb20be48e884f506421bc43ae8b39168a11343049346864308b41d985d90a5a091c4db430b8eba2d0217cc75d167d0b7e2968e7882970ecc07290f91366407c57e86730aa63a546108c4d18621824116901f006a100402382df08f2113436f80a1099a1fa43eb871f14e229cc5fe8cef0a423fac0a542df80be0c8205dc0630802302c609847909ea0b7c5998f810ec21d8c3dd87e723ce303420183a7182a478c87880130a5a0e7c9a180ba85bf407c60a4269831200bc2008269011e148c20291e5151210045c582df045a24d216fc523080a47946c14269880a148c1ec83b3085618148f28a8904d22d040e98523080a47946104269880a148c8f28c14805f0be40c48079005d094639c8fc50e7500be1ec85d905be18c41d991d5047610bc1e7830b04d233445b5802f080220ac46d8d0f08f209449b042df87b20b7c31883b31df208ec21783cf064e0c2e31883171f460c2c3314327975a236c6e789b10ea23aaa042c08523cd0be603c818905f218ac1d9855d062e08ec8c0802326260c2e073820d1f510be60c4806305be0f6431883b31df24b6c11d8b411862311c626847909310b7e2ec826981ca0ed44d98035047601ec713863103ea19a416f41898162025c0c4800b022a02e40758fb11f01062604b8079022a0ca40c49321043906261ae8005269901e60c4826900f20be470783b3198a32c46688f810a52188c8f287612646100c3dd8ccf23ce332217cc3b30bb22d6c2948b6b0c46157418b91e500464c8c22284030d86394c5b4845316c628345b7426980f2062431883b303c20cbc65841e18a5210ca0c4c07901d6383c08a407983c209a478f83b90a5210cc31192ff07b6437419390f9136616442c791d100f2228c44e8ac103120882134c00b203e089a0f0c06f0bb2093c030833f05f202c480f81df03ea00d41db83e1240e0e240f0807b15d63ab44518189043e0a2c13480490676443c0df42f983ea0ee41ed863105f20c2a19fccb1022a14a41dc91d2861701e4219830b0a524a1a197ce0f16b50ca670780ea864f4874005431587ba000a176c32f070907de06b80ea83df407c10e407587664602031cbe3012e3ccc04b807d03de07dc0318bc3165a188c9179043179241ec5e6406383ee018c03a80d70c4648bc8218315005a0bb218ec62307660c72176d19f05d901d659a8623245e410c59c8075167d0c768c084330aba0c5c255802283ef018c0b681f7165d0c5e1d9855d15710ab61d3932281ff00b407f8f6c80c705b40318bc3165a035c1868bcd0a020ab40b68316855b2f34596802d0bb22f24226804523ce1ef43df86310f8e1d3c23980670d0e07441d98d5d01be0ab422c89248637) (ReplayFast.packedGroup 6 0x1ee0008c5e80f300046294073889a4d748054069885227ea033c00118b501960f6828480b712247e8404b8c1249f2024c0c30391011e0858005800a031200dc47d04be479a003c2e505a603644824005800e00147e5802700363d54016c28f1296090a00dc007000a006c0038005004e0034462828b037e07940de81a2803705b40ba4005800e001400d8097263a03ac98e802d03ee045c285840f00ae43543ab877b23de05ca016c0050161006e006802d00360a1c4a5819e805b4c7402d401b805643543aa90d10345003639e82808013080c0ec9055034d001610e800506be00340a4811f00520022006c005012e003491b823920f208341af824f00c2077c064400d80364c74006401b822206fa006c00d027a346c07581e503ce16a41e281a2801b03ac0f381e50b520ff40158047037d0016002800d0052006c04b4029a46e42f411c801d0135006e98e80eb22ca00ac04587590ea21d043db80bf03b20524051925d02a900361458097263a003491b822301d600ac96881be801b006c3fb81e5001a06fa00dd31d02ee43ec11180eb005600a4015801b037e0ff40064029a5a206e200dd2d103690026014818e800f0314003821d017200240168049001200b406f80b103ee012c0798413050e053c115815b2476006c426404b816207dc06f80da80932b5404b402da03e02c408b808301be07dc01680db026600c62098a6680372dd49424009843a02e401880090096025a004c0b10a160a2c1a180df03ee006c08c8073001208547e3844304361aa43ed401b8a72006a004c50b051604641a181790ef239a4075800900d100c610e828b010604ec15a901f005b037c423800b83ee02c2003c007043900260ea8114800f001c00487ef012d00260f28007005a02e400580eb042600ac2d4822b010e1f243ac87490e8207f400481951d46074445f402d8172002c0758eab0eb21d048db8114800f08740038e47012e03140f2828b001603ac2b48fc70172110c015811b1d5600c43ac87550e8239a48808e2d05a2002403282ef03ce07440a4848b016e0412003c1e5009204540628079001603ac14580971eaa0afc0df85a9005a0b4c9ab847b0ee21e3c3c887bf1cd21db43d4919101de4abc0ef807b0346001c09e81d5077e479c03381e303ce034c3244079881e015c04b817710fe00e408940498516002c08a804900f208440b4819b03aa46dc3c58f3880f32bec3ac8741236e02e2024c0830516012410880051fa5012620780570b522bec3ac80490e8246dc7ca81ad04463fb2039c28b02760d0c437874b108d00fe245815c805f096c46a400180f205340728001014200fc0178f3301fd00be0a681290c5600bc8dc922d014201cc03cc129029a2c3403c40ff99c63fc4669407381ca0004688807319f9028609f80e5014101e603c80e5828603fa06cd2990bd20f5a05fd1e7034502661ec861a8103190c974405d81ca002a023cf6f1f9100de03981a2805f00bc7188036805f00bc0008cc0807b020424283d6806f02c4017c145005e00dc5868128805f00bc0a280470252000404c813302621b3c09f80df007a00dc02e840508fe298c827816306fe206c80280d9215501760238145027e00dc000803d01be02640b2811d00ba0e9c485405d80020172017cf83028a011c0008e5b017e04fc01e802f00f104fe80f8128817f02fc0a6812907c60514023800121f20ed40a380791cb204fa0a3c3130b864c8a09fc145008e000404c8165023a250a05fc145000200f481a409f8006101c0a585af062e08948f240478252011c01c814523c600da023c047029a101403a8128808f027c0a2804700f202fc0948001062e110c6868ad71a21011e04c815f028a027c03c80010252037c01e813f0002051c0238a4921ce2c9a0afc2a5054205ac4324047828e011c05f817b02be49fc213885282bf00040af417b828e011c2428001010243f485582d902bf4c4481d8d10827f12140a2809f017e04a420183a71d2e38ec18b938101f102fe000828703ae04fc0ec409f82520f8c0a28081017e00dc87c83b5080a027c2dd842e829b051401b40bf828a000405f83af00b9051e0008cfc817f04a400081d920e602fc0d541458252050e001840700e904fe06b802b233d04ae798851b080a3c24393872f09ce4c8c1d38e5e825303fc0008d14823b04fc0a18d4681ff38c410e40db8a622164280850b040d036697f82ad066502860008b6c811f0ecc8b1407980022fa2017cd0d0002142c0178cae80bb33f48398d10809b1904832403d828e2db201bc00103c900be09f80d90eee00da000c02f009a2c34000803d197d013601e8078805f00bc01ec08f007201748f1805d0142023c01e8f330002456c0268cfb0eca0bd2050c04d16d500f601e8ce080bb00f400085d901320874050822d00b90286026803d203e057a047c08f0142036c073c40500e9036e050808f0002176431183b300ea0c5c2ae840300460c7421986410a661cac07040a1811e3ccc01e85d9013208bc050408f807a000404c808f045a036c2ec805da03e037c0fb805c81b700f4026808f01d608b404c80010bb20edc70f80a1848e4afa04fc4051c65013604f804d0072478c06d404d813e013404f83b301ae000402f9030813f0004058808f1f021d7c3b0878d1cd220cc7b6408f807a)) (q (ReplayFast.packedGroup 6 0x4c92026c0111f06000400883df2586000401f8029026a0044172816507be1354074808f1c620132021c85d10a2095c424401180520044033805d00ee010a033c05b01bd0176014803f029d004601f80110087016c05740118052010c65d80290086327401580292002330c284801101d632fa02dc1810001010e01f80428093095c0358f6a80870004014818101be02bc06b808312264dca01fc03f006301640188000807f00fc8b38000807f00040218241007e44ac18c848b02b6104c01483d901d2016c065935b020a00cc18083b301be06a448640438002056c20980a8807f0004209803f07c248ec3f8812701b900fe00080290916056c209804300920f9401c81f101964d6c082812300663b7c1548241007e397c29c91630c320172024c0010052056c7ac848b0086104c754916103e2032c9ad810500ce01cc29c8a551f16031444f8509009101ce000868d20f24162033c0010052056c7ac848b008607c4065935b020a01bc0338a550a72186439a8ea1027501be1828fe280cf000401d80290916010c0f880cb26b6056c0828f59047e135c7c585ef0bf217dc033859b0b460e041c185630a8203040e34067876e0dec06f81c680bb18042fe83cb0b060e3a02cc00100ce0164002841302b63d7a02cc00100ce0174029801d0826122c0ad8ea922c200a40aa80590c6237ec99b4067800248ec3f880fb00024d6c093815b0916041420980dd1dbe12c4265405da482000201dc07f00030004033803b028601ea01dc06f00750006000809f00f50006051807300020ebc02e80df00f20c6c057407980ba03fa000c05d01fe01bc02e80df015e028c1d980f301ae01cc085844d21ce000449291d122c501be05190f90aba01ea02ec0db00ba03bc051405d814614a41ed80d900de03cc1d384030856181402e80af03a601e2037c0a3076601cc08580db02da01bc06c80a3089a039405780cf00f20754077cf3301dd039606d816d00de0e4406c80a300e626cc8e8831d014614a42168ee3089a020c0728f3313e20884178811081cb14a409683c305d2283408840d9814618c4051809987660782039c0730146146c04c4073814629fc039409d8ab61322042c8d310723cb2039c0a30076021404e8073023102761d98a62810b00ec186806680e71014014803b01b602bc1ee8623013a410c21880e50226036427986090692035c0428f1322ae389201dc493008e01ec311803b098602bc06d83b3062e04941c891d1008a11e427a844d078a27dc2ee8072824b48bc079403b821601ec092803b000202bc0148f0301fd04960798493245e011a075c443062d032614d82c51ab902be5b580c901d500f601e8a9f215602bc8a840e980fe4572073c31914cd03760198159066a02a204ec3dd024900ee0a2807a805300ec073802900f500ee0518029807641e42918177005204cc0a9841303320f24265809d09d100ee0bb8133008e00ec74680290266104c83c809d9ef603a201dc1332632011a014c02900c2093c150809c805300ec01484130266011c23f8657013b04cc0a9841316ea4b82014c52502a6104c099803b008e3b043718ec708fe05e401492ad00fe05dc1b5809d0d2a42ec83c81911d923d741458e050512193c51a85b9043e0f5c25c898e819f069479c403b8a4a18b41ec888a8053054c29292ad082601fc0bc803b02ee1c8c85e913d20f248dc00e8013143e0da40c78ecb1f66195c067817b126e037431982b9005204e20bdd23702a644f40998244807705e40bd81530a4a4ab4209803b02fa3b047a786e302ee10dc03f80cb1cbe0a94029877482fb04cc023417b82a61494099803b1f8e104c03f804708fe3b048a890fd0dc64de20bcc17b02f242f20bdc52502a6104c27483c921c204cc828804682f314940a984eb0dd204cc8d49236826705e409983d9033105e685e805300ae054c4058ecb0a4a42520bac6650da105ae19682fb00650446204811080b7102403f83d3033a016c27840c9819201d6204807482d310247724161a4760ce452a415f82fe3e1a0aac16124d104be130820b02bd01661ef840902b648ec5368059015104963138ed281d31bcc0b081548157017c06f4095853602aa028c145161a000c023836702d604bc04a81250b8e196c0748050825f2c34001804706ce3f2c0b28f8302d2129425b84ad02ea08542b485e71f7a0a3410782531d4e04bc12c4175961a000c0b586051f96047408a80b882d72c3400180471f0605a425b92af03be38220b4c55d133d04965868003008e04942428ac5088e11142d985b105ad059e2079265152501ce1fb807282cb00e49088b0d0515058e19e8f2c82bf410c09a410d8826043208ac11503a607920aed0e50df2055619e80a882a3015c0a8414d8156014c0b39316828f0b4c00d4145961a028a09fcecf111904ce001821c82530bb4922411fa4ca05f208ec1ef01d5046e03f8510800f035c003400180022efa08cc0011919045e00082348227000463b41118002318a085c00118b903fe0008c4e81e7000462b40ef80023142072c0011921036e0008c6081b3000463440c980022d1a023c001008d030e0588097021206fa05fc0bf11c6119c42a40bf88c2117c42f40b7868604c443740a38002042a050c1b9129606ba04dc21d0346000c045c94b03c9021e0008003008d) (ReplayFast.packedGroup 6 0x120c17081e7000a1b0c24f84a3094e064c04481b1055e043c234401783ce007c05880170001007e004805d037d006636f80670731005e0028109263a02bc015847d1e1e0504076400580ba000404b8017049e018401c8eaf017a001200bc0170032000404581a2803b000400480a08033009c00040178002466404d400d80761be434f85aa80130004127805d00c2002405e8047000200240a48237247a350c9518abd02420f1c00b8025016608e4006801903d60ae485a8563003e031c97d82ff03150066000800900ba3d5404b8001003a002455e822322ca4a8c0568d4305a2093c02e8061017a4c7400c80ae803b00040068009157a08e46a1855d1f250066015824306f2011414782490b52065c39f81fe801b00040048abd2546005c0a4812104ca062c059818f263a038c14f824f00c202d491e83c71a8600340008abd04c2098c9518025002e05240908265031602cc98e80e3058206cc16780d3004200a46a1884504610036255869d1e8e0e3a004c05700320024312805d005900260008057003201b402e800d003a008498e80af00b214dc004807d011201a4873828280db0004010805d00ea073200cc001003205ba035c50103910066000801d0042017402c853700d6189468d815708aa3eec321864b00e61b4c093801880d7000402c8e510042017429b840f00ae014c00e824f00c201b411c807900e601bc22a8dfb0c86192c03b9195040201ac17e827280ef000400e802100ba015c2078053090a093c030812701f21b4a037c001090a055c03b806f0dad01e60008e51090a3eec0ab80770dae049c25a803280e7008402e80590a6e01fa036c00100b23944010805d0a6e103c02b8053003a093c03080791dea11547dd81591bf601b42bd832500f601cc03fc3e112c901ee000801d00ba103c02b8053090a093c03080f880e7192c32180210da601ac8b6406d80020ea441b406b8c96190c3698841140d015e0008021047a187403580570aee3bd415b8e430bf901ae000803b049e0174030823d0c3a0a5420a8079003a1bbc001848500424c74057805900da01ec2fe86010af20f2c03f808100d63cbc22c853700e6037c1ad84e108b90206000807f0c3a08f4010801d090a0164036807b0dde017498e80af05fa01ce29b80f100e501fe000861d047a1054010801d090a0164036807b0c0216dc1e585fd052a0174001824f00c219942c58ef70da602d40938a071a8a2104135407b908a03d403540738392344c13e90e702e101b6000861d047a008402c801d00ba0a5429b800100761054242824f00c23982035d2710001007602c800100ba0074002405380e6000200ec001003a014c02e802100da14d41278061082a000c11e861d052a01e418f806b0bfa18042bc83cb00f60a641ad82bd0c7e0a2c019832a80f70084127806105660d3c09d837080d70004127805d00c208f430e829500060084921806b06b6000411e861d052a21cc0e7821e803b000401d80530042093c02e806100a201ec20a823d0c3a0a547b48093014e01e4198831f003a004c1059185257a0a2c03f88451e5a0234081407f8002105403685350c020f2c048816b065501ee000805d000901d64a5817080d7000434f824f00c210547a186ed0af201d2034c05d004205c4044802c80a7000402e802100da14d41278061263a011c2ec8415000608f430e829500f201ac7fe806900f64414029407b800201740238003263a02bc06b822680a724ec48a89211236014c49f4069800210540ba869700d1014e19182f30e2a014a035c001049e017403080470c3a08f414a841500f2000c010806d0a6a4c7403583bd01e20204879869708aa455c368866f08b901ae02e80470006008411440698b6e1802029c24d0ffa1ffc3cb8745022e0a4c1a540218002093c02e80610042011c30f823d052a105403c8f691eb601ec0ac8dfa804300ec000805d090a01fc1278061008200840b3809a8083017410e4021890a0f8436184c1020e017402880970002017498e804103ee01fc01084f3015e3dac3ab877b02e604f404d8d1b0001010602e807f01610086000807d00fe016402e931d0042049c06f828b008201a42078d1b01ee014c000931d01be02c4000824f00c201a420780d124ca0d5c000931d015e035c42c8851109e140417588610d8608ca034c001263a02bc006800901ae140442c40418002093c02e8061082a000c11e861f014e014c14a80a906ae056403540218002093c030802102ae0564020823d0c3e3da414a8dfb00f50106000802102b2055c02c824f00c20104207926521f603441ab862f00d10106000805d00fe016498e80af001a002406b850100810086000848500fe016402e8d1b0dae040400e80211ed20274004407f800201740a4836b1eb60014090852b031d01f688880d480f73fa4000407980020a741548157209101de0008157250101d60008f2f209101ce08f894b04b900b6016800080d709c413781dd043d01a612892d71e41019e36f844d00d2283202eca850001014e000805302ae0292026c0750001004602d800100ce00a401f8011015e013420980a9014a004c706911d026a04bc02e91ad042e0c2406f806b1a163384285807d008501ae88f8e311e01019e0008029007e00440268413014a004c706911d026a085c65f405d842e))) (q (q (ReplayFast.packedGroup 6 0x1bc425580511f8e006c009872d0009004e013828b068a265c4c089910bca0792008c4b30d860f9c014851b00da008402e80510b82004415d894e801b127c02684b30d860f9c01292fd000b001c1f3800300a200343618013000a14ac13a80410e650016009800d0d860a2c0288003000a0f9c00a85d30b9a157c00d4015879e16cc2d8804700ee038439a855f202216fc0348053007d004e00686c300a2000c1f380290a3a43bc0188130801b000c00283e7001a00a4036802100ba16c402388990b7e0382006c00507ce00342ae803507150036002800d0aba1692006c051000a0f9c7fc855d070e01842cd84ab038a006414e82cb00390016016800700060144002800d005201f402880030aba0ea42ce81d1012e079c0d181e5089a033a006c05d0042009c466800d050e182413e400d80ba008446682bb10de04c400688c900e612540358d12801b12cc1f581e2800b001c14580510006009c01680050a56147408e80ab0016216c42e8013057601244238851095a003402d80bf002a116442b4013804e0a1c13f85e10686017c3948862801b001c002851d0a5601441f384a1026200ac2d986c3000601dc39a805900e2014c01c802f0046019c009829700790016361800700a2000c1f382750e66012c0068029000a3caa025c6c3079e198a020c3d1001a153c00d923480770f9c03d402d800e013c2c18003007613941e7802d073601d2016c0031bfa15fc016802e8077000c027858d07ce012c2bf8041054e1bcc01d86f680970e6c001807480830a2c0288003004e1a0c6fe857f054601540f188d301e21aec36484b30caa0f5402582bb05b602d4020404b8516009c1a282870022012c102404f8b061a0c32885b11fae013c0f183e70b6201b42c186830c9e19442e692cf009e079c02883e7011212ac89b801a809f0f9c027806e803f014c00f4063800e087202fc11d02da02ac78c403f80460b744c74011807e00a40088007004e09fc14582b1016d004603f802900b6017c008828b0562002c0988846802300a4008813107b600a4010851d08fe018c877401180f200a402d808100be04dc5f680110016211a040c011023901e603c807f800e047203cc07f005204dc5f68079000e09fc145800b120d01fe01480aa80bf0b1c896402585360a64012401980be006203ec3b7015d00d601a80ae807b0f9c01e406985920322022c04500d101d600a807480f70024218400b80be002a03cc007004d01a600a81fb01f1013e1e983dd0012188c90b8431009e1732002c01700d10006002814d000101de0ae800080eb00140a8800080e705840004071800a04a2037c0e9000101b608d8000807700ec086800080d30014073800080cf09ec0004063800a04aa030c0050621017600280fc80b700147844059800a44c202bc0051e0101560028cb480a70cc4000404f807612ba026c1a10001011e00292b900010116932800080834a8c0004039a1f60002017ce45000100b602a8000805700ec1eb4027800a02e2012c0050489008e002836c804300141b9401f800a0dd200dc0050431006600281f8802f104c0004015881e0002004c4090001001e0048015000e15745f34009800e15747998cd100b6001c2ae800902da06a4057802b002e151c0ea8f96802f0014003855d19c10056000803b1f060ecc003840907b244542b0855d22c612b4718804e801300540048f33002d0026718803b0002013420483d9002a00a41d991150a5a00240038e350b1e05a402d80af003e3ccc2b085910b02018c41b827b0032006c6184019800a1814010802303aa307c67280191845008e60b8c1300ce3062010c0051daa306a00dc97912fa25ec4bb86fd00350056000803b07b20ecc88a84091c62001c2ae85610aa600848b183070029008602d80af003e001c2ae8c04803f00ec000800707b2102400f802100520ecc79985610aba0b7c88a8e3502d2163c004806309e618142c0883704f600bc09f88d511ba0a440ea845f1a2601c46c640218002007c00383b31e6615746a580210ace3f846af4021800e157400f8f331a96075401585470f0a35e200fce31003e0014003855d1aad007e0008005000e0f642048029003e0ecc2ae82df085e05a46db8ce50b0236cc41b8479093236aa00fc005000e15746dc401d9f7624aa003c00108120f641d98ab9085e18b43e88013086a38c400e8001000a230c7808006803b00040028095110d006e2268d12802f001402886e0801300ec000830f02c602a2003c5a111863a6a002c001150a000402081b7008e001492c828a800b000401d82e50036005c0148005010600241588041036e011c20983e7263a02bc06f8131000e02c200dc001007601040db8047002e00a40298413049e01840e091690039005e00481bf0002005c2078005001201040db804700421b3c14582db03ce4c7405781e505a616a400d81a2802f00ec0008005001201040db804700421b3c14582db0c4a005c00f81e7049e018498e80af200a03442d385c11c9e497c743811f028e0a32010c001003e005c0208625036e011c1f3824f00c200842ae80230b9e009486282ab0cfe09dc1338084804b00042ae80230cc60f9c8558eb70976057c5cc40218002005c02081b70bae011a00fc0410c4a0f4c3318001008218940db804707a6494c1458009002e) (ReplayFast.packedGroup 3 0x160008363016200041b182e502ca04741a986fb00061b3c24980d70156218442e8637102220343368813000a49fc06188470612212a002c7310e52217c431800f0d26212402b884c8003014400080051ff21574030400580a200041f380050cc6157433f859900c2197c7d3400180021b0c004800d004200a40f1808903cd003600480030d86001471580250d8600240028e2b059a033401340098076000636183e7093e12cc0008cf303c6026403780210b82001497c8e2b21822532000c011093e013425986c90d860f9c0068009013201bc002867f1c560a6c14c80331e960002006c00d0d761b0c24f804d0022)) (q (ReplayFast.packedGroup 2 0x19408a4003800a0144001800125fe00a431181e7008a00da002c3e7006a157403e838a8007001c04b4001800e00140f18003004e079408e8609022a07a400040058002001409691330175001605880050002047400180d701560024109884a8013009c08e805f01ae02ac021885d04aa213401281c30031) (ReplayFast.packedGroup 1 0x70002021c10e400180c6001c0008621000a009c00180ab0296002c30283e70162078c1a4851700be21640108537002e01b400f85bb0b7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25996 : (runProg 6 (evenMask 217) (s25996,get4 s25996 0) p25996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h54 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5773 u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1974 37),Z6938,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2856⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4776 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1318,Z6099,Z1318,Z1318⟩,⟨(R u101 Z2307 101),Z7137,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z668,(R (R Z4903 u8 8) u72 72),Z668,Z668⟩,⟨Z1534,Z6572,Z1534,Z1534⟩,⟨(R u44 Z2442 44),(R (R Z7267 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3268⟩,⟨⟨Z810,(R Z5420 u22 22),Z810,Z810⟩,⟨(R u98 Z1755 98),Z6788,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u116 Z2674 116),Z7506,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3982 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,Z5870,Z1147,Z1147⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6979 u54 54),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u116 Z2896 116)⟩,⟨⟨(R Z326 u5 5),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1383 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,(R (R Z7176 u10 10) u74 74),Z2359,Z2359⟩,(R u121 Z3143 121)⟩,⟨⟨Z701,Z5005,Z701,Z701⟩,⟨(R u27 Z1554 27),Z6670,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,Z7311,Z2469,Z2469⟩,Z3291⟩,⟨⟨Z883,(R Z5478 u22 22),Z883,Z883⟩,⟨(R Z1814 u97 97),Z6855,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2697 116),Z7566,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,Z6008,Z1194,Z1194⟩,⟨(R Z2112 u97 97),(R Z7024 u54 54),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4842 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R (R (R Z6224 u10 10) u54 54) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,(R (R Z7200 u10 10) u74 74),Z2380,Z2380⟩,Z3197⟩,⟨⟨Z728,Z5051,Z728,Z728⟩,⟨Z1606,(R Z6728 u54 54),Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z7376,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3326⟩,⟨⟨(R u27 Z954 27),(R Z5610 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),Z6885,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2788,Z7721,Z2788,Z2788⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4749 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1231,Z6056,Z1231,Z1231⟩,⟨(R u44 Z2227 44),(R (R Z7051 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1498 u85 85),Z6353,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2421,(R (R (R Z7235 u10 10) u54 54) u74 74),Z2421,Z2421⟩,Z3233⟩,⟨⟨Z770,Z5129,Z770,Z770⟩,⟨Z1647,(R (R Z6753 u10 10) u74 74),Z1647,Z1647⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7460,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3385⟩,⟨⟨Z1021,(R Z5716 u36 36),Z1021,Z1021⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6909 u10 10) u74 74),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2811,Z7810,Z2811,Z2811⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,Z5819,Z1134,Z1134⟩,⟨(R u101 Z1988 101),Z6945,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2868⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4787 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1354 u74 74),Z6114,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2316 101),Z7144,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z673,(R Z4911 u36 36),Z673,Z673⟩,⟨Z1540,Z6582,Z1540,Z1540⟩,⟨(R u44 Z2447 44),(R (R Z7278 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3272⟩,⟨⟨Z822,(R Z5432 u22 22),Z822,Z822⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6800,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u116 Z2681 116),(R Z7536 u54 54),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3509⟩⟩,⟨⟨⟨Z35,(R (R Z4006 u8 8) u72 72),Z35,Z35⟩,⟨(R u21 Z1151 21),Z5956,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2054,Z6990,Z2054,Z2054⟩,Z2900⟩,⟨⟨(R Z350 u72 72),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1388 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2366,(R (R Z7182 u10 10) u74 74),Z2366,Z2366⟩,Z3158⟩,⟨⟨Z711,(R Z5017 u36 36),Z711,Z711⟩,⟨(R u27 Z1570 27),(R Z6704 u54 54),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2476,Z7334,Z2476,Z2476⟩,Z3300⟩,⟨⟨Z910,(R Z5493 u22 22),Z910,Z910⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6861,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7655,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4735 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u85 85),Z6024,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7030,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4852 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R (R Z6230 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R Z7206 u10 10) u74 74),Z2392,Z2392⟩,Z3201⟩,⟨⟨Z752,Z5084,Z752,Z752⟩,⟨Z1626,Z6734,Z1626,Z1626⟩,⟨(R (R (R Z2562 u34 34) u52 52) u54 54),Z7399,(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R (R Z2562 u34 34) u52 52) u54 54)⟩,Z3352⟩,⟨⟨(R u91 Z977 91),Z5649,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z6892,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,Z7774,Z2797,Z2797⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4753 u8 8) u22 22) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1248 u72 72),Z6078,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2235 44),Z7076,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z618,(R (R Z4879 u8 8) u72 72),Z618,Z618⟩,⟨Z1503,Z6378,Z1503,Z1503⟩,⟨Z2430,(R (R Z7240 u10 10) u74 74),Z2430,Z2430⟩,Z3247⟩,⟨⟨Z774,Z5141,Z774,Z774⟩,⟨Z1651,(R (R Z6759 u10 10) u74 74),Z1651,Z1651⟩,⟨(R u98 Z2586 98),Z7466,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3441⟩,⟨⟨Z1027,Z5737,Z1027,Z1027⟩,⟨(R u101 Z1940 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2819,Z7817,Z2819,Z2819⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1138,Z5842,Z1138,Z1138⟩,⟨(R u101 Z1998 101),Z6953,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u116 Z2886 116)⟩,⟨⟨(R Z295 u72 72),(R (R Z4792 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1358 u74 74),Z6146,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2325,Z7162,Z2325,Z2325⟩,Z3105⟩,⟨⟨Z680,(R Z4959 u22 22),Z680,Z680⟩,⟨Z1545,(R Z6618 u54 54),Z1545,Z1545⟩,⟨Z2451,(R (R Z7285 u10 10) u74 74),Z2451,Z2451⟩,Z3277⟩,⟨⟨(R Z828 u72 72),(R Z5460 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1765,Z6821,Z1765,Z1765⟩,⟨(R u116 Z2686 116),Z7541,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4194 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z5964 u10 10) u74 74),Z1167,Z1167⟩,⟨(R Z2061 u72 72),(R Z7006 u54 54),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u1 Z424 1),(R (R Z4826 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1392 91),(R (R Z6202 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2370,(R (R Z7188 u10 10) u74 74),Z2370,Z2370⟩,(R Z3183 u54 54)⟩,⟨⟨(R Z718 u74 74),Z5021,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1585 91),Z6715,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2483 u108 108),Z7351,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3309⟩,⟨⟨Z926,(R Z5507 u22 22),Z926,Z926⟩,⟨(R u116 Z1854 116),Z6873,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2732 101),Z7673,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4740 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,(R (R Z6034 u10 10) u74 74),Z1206,Z1206⟩,⟨Z2214,(R (R Z7039 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4857 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z6270,Z1447,Z1447⟩,⟨Z2406,(R (R (R Z7212 u10 10) u54 54) u74 74),Z2406,Z2406⟩,Z3205⟩,⟨⟨Z758,(R (R Z5092 u22 22) u36 36),Z758,Z758⟩,⟨Z1635,Z6743,Z1635,Z1635⟩,⟨(R u116 Z2568 116),Z7426,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3372⟩,⟨⟨Z989,Z5691,Z989,Z989⟩,⟨(R u101 Z1897 101),Z6899,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2802,Z7785,Z2802,Z2802⟩,Z3692⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1252 u72 72),(R Z6090 u54 54),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7092 u54 54),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4886 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,Z6398,Z1512,Z1512⟩,⟨Z2434,(R (R Z7246 u10 10) u74 74),Z2434,Z2434⟩,Z3258⟩,⟨⟨Z789,Z5177,Z789,Z789⟩,⟨Z1655,Z6770,Z1655,Z1655⟩,⟨(R Z2616 u52 52),Z7477,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3449⟩,⟨⟨Z1032,Z5750,Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z6920,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,(R Z7840 u54 54),Z2845,Z2845⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u85 85),Z5850,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2019,Z6958,Z2019,Z2019⟩,(R u116 Z2890 116)⟩,⟨⟨Z300,(R (R (R Z4802 u8 8) u22 22) u72 72),Z300,Z300⟩,⟨(R u91 Z1379 91),Z6166,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z7170 u54 54),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z687,(R Z4981 u36 36),Z687,Z687⟩,⟨Z1549,(R Z6661 u54 54),Z1549,Z1549⟩,⟨Z2455,(R (R Z7292 u10 10) u74 74),Z2455,Z2455⟩,Z3282⟩,⟨⟨(R u65 Z859 65),(R (R Z5465 u22 22) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1791,Z6833,Z1791,Z1791⟩,⟨(R u116 Z2693 116),(R Z7554 u54 54),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4538,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨(R u121 Z2096 121),(R Z7013 u54 54),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4834 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R (R Z6210 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2375,(R (R Z7194 u10 10) u74 74),Z2375,Z2375⟩,Z3188⟩,⟨⟨(R Z722 u74 74),Z5033,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1592 91),Z6722,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2487 u108 108),(R Z7367 u54 54),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3315⟩,⟨⟨Z933,Z5571,Z933,Z933⟩,⟨(R u116 Z1863 116),(R Z6881 u54 54),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2748 u85 85),(R Z7685 u54 54),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4744 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6046,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2221 u108 108),(R (R Z7045 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z596,(R (R (R Z4862 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨Z1483,Z6294,Z1483,Z1483⟩,⟨Z2415,(R (R Z7229 u10 10) u74 74),Z2415,Z2415⟩,Z3209⟩,⟨⟨Z764,Z5115,Z764,Z764⟩,⟨Z1642,(R (R Z6748 u10 10) u74 74),Z1642,Z1642⟩,⟨(R u98 Z2577 98),Z7432,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3378⟩,⟨⟨(R Z1011 u52 52),(R Z5710 u36 36),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u98 Z1932 98) 101),(R (R Z6903 u10 10) u74 74),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2806,Z7803,Z2806,Z2806⟩,Z3729⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4764 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6095,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z7113,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z648,(R (R Z4899 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1524 u22 22),Z6498,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2438,(R (R Z7260 u10 10) u74 74),Z2438,Z2438⟩,Z3263⟩,⟨⟨(R Z803 u8 8),(R Z5379 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6776 u54 54),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),(R Z7486 u54 54),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3471⟩,⟨⟨Z1036,(R Z5765 u36 36),Z1036,Z1036⟩,⟨(R u37 Z1970 37),Z6926,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,(R Z7852 u54 54),Z2852,Z2852⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5789,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1985 101),Z6940,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2857⟩,⟨⟨Z247,(R (R Z4777 u8 8) u72 72),Z247,Z247⟩,⟨Z1325,Z6100,Z1325,Z1325⟩,⟨(R u101 Z2310 101),Z7139,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z669,(R Z4906 u22 22),Z669,Z669⟩,⟨Z1535,Z6577,Z1535,Z1535⟩,⟨Z2443,(R (R (R Z7269 u10 10) u54 54) u74 74),Z2443,Z2443⟩,Z3269⟩,⟨⟨Z815,(R (R Z5421 u22 22) u36 36),Z815,Z815⟩,⟨(R u98 Z1757 98),Z6792,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u116 Z2676 116),(R Z7509 u54 54),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z5871,Z1148,Z1148⟩,⟨(R (R Z2036 u8 8) u36 36),Z6980,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u116 Z2897 116)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1384 91),(R (R Z6180 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R (R Z7177 u10 10) u74 74),Z2361,Z2361⟩,(R u121 Z3144 121)⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨(R u27 Z1558 27),(R Z6678 u54 54),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,Z7312,Z2470,Z2470⟩,Z3292⟩,⟨⟨Z898,(R Z5481 u22 22),Z898,Z898⟩,⟨(R Z1815 u97 97),Z6857,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2698 116),Z7634,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4714,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u85 85),Z6010,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z7025,Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4845 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z7201 u10 10) u74 74),Z2382,Z2382⟩,Z3198⟩,⟨⟨Z733,(R Z5063 u36 36),Z733,Z733⟩,⟨Z1620,Z6729,Z1620,Z1620⟩,⟨(R u121 Z2529 121),Z7386,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3327⟩,⟨⟨(R u91 Z967 91),(R Z5615 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6887,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z7770,Z2790,Z2790⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4750 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1234,Z6058,Z1234,Z1234⟩,⟨(R u44 Z2229 44),(R (R Z7052 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4873 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1499 u85 85),Z6355,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2424,(R (R Z7236 u10 10) u74 74),Z2424,Z2424⟩,Z3240⟩,⟨⟨Z771,Z5131,Z771,Z771⟩,⟨Z1648,(R (R Z6755 u10 10) u74 74),Z1648,Z1648⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7462,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3386⟩,⟨⟨(R u116 Z1022 116),Z5734,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z6911 u10 10) u74 74),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2813,Z7811,Z2813,Z2813⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,Z5820,Z1135,Z1135⟩,⟨(R u101 Z1995 101),Z6947,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2869⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4788 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1355,Z6116,Z1355,Z1355⟩,⟨(R u101 Z2317 101),Z7158,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u116 Z3089 116)⟩,⟨⟨Z674,(R Z4927 u36 36),Z674,Z674⟩,⟨Z1541,Z6594,Z1541,Z1541⟩,⟨(R u44 Z2448 44),(R (R (R Z7280 u10 10) u54 54) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3273⟩,⟨⟨(R Z824 u72 72),(R Z5441 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6803 u54 54),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u116 Z2682 116),Z7537,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),Z5958,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2058,Z7001,Z2058,Z2058⟩,Z2901⟩,⟨⟨Z352,(R (R Z4820 u8 8) u72 72),Z352,Z352⟩,⟨(R u91 Z1389 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R (R Z7183 u10 10) u74 74),Z2367,Z2367⟩,Z3174⟩,⟨⟨Z712,(R Z5018 u36 36),Z712,Z712⟩,⟨(R u27 Z1571 27),Z6710,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2477,Z7335,Z2477,Z2477⟩,Z3302⟩,⟨⟨Z914,(R Z5503 u22 22),Z914,Z914⟩,⟨(R u98 Z1848 98),Z6869,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7657 u54 54),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,Z6026,Z1199,Z1199⟩,⟨Z2170,(R Z7034 u54 54),Z2170,Z2170⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4853 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z6238,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z7207 u10 10) u74 74),Z2401,Z2401⟩,Z3202⟩,⟨⟨Z753,(R Z5089 u22 22),Z753,Z753⟩,⟨Z1628,Z6736,Z1628,Z1628⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7408 u54 54),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3353⟩,⟨⟨(R u91 Z979 91),Z5656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),Z6895,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2799,Z7775,Z2799,Z2799⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4755 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1249,Z6080,Z1249,Z1249⟩,⟨(R u44 Z2236 44),Z7083,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z639 u5 5),(R (R Z4882 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,Z6382,Z1504,Z1504⟩,⟨Z2431,(R (R Z7242 u10 10) u74 74),Z2431,Z2431⟩,Z3251⟩,⟨⟨Z775,Z5144,Z775,Z775⟩,⟨Z1652,(R (R (R Z6761 u10 10) u54 54) u74 74),Z1652,Z1652⟩,⟨(R u98 Z2587 98),Z7467,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3443⟩,⟨⟨(R u116 Z1028 116),Z5747,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1941 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2829,(R Z7834 u54 54),Z2829,Z2829⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5847,Z1139,Z1139⟩,⟨(R u101 Z1999 101),Z6954,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2887⟩,⟨⟨(R Z296 u72 72),(R (R Z4795 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1364 27),Z6150,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2329,(R Z7164 u54 54),Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨Z681,(R Z4963 u22 22),Z681,Z681⟩,⟨Z1546,Z6624,Z1546,Z1546⟩,⟨(R u44 Z2452 44),(R (R Z7286 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3278⟩,⟨⟨(R Z829 u72 72),(R Z5461 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1786 u36 36),Z6823,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2688 116),(R Z7543 u54 54),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,Z5966,Z1168,Z1168⟩,⟨(R Z2062 u72 72),Z7007,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z2905⟩,⟨⟨(R u65 Z443 65),(R (R Z4827 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R (R Z6203 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,(R (R Z7190 u10 10) u74 74),Z2371,Z2371⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z719 u74 74),Z5022,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1586 91),Z6717,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2484 u108 108),Z7362,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3311⟩,⟨⟨Z930,(R Z5508 u22 22),Z930,Z930⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6875 u54 54),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u101 Z2734 101),(R Z7675 u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1208,(R (R Z6036 u10 10) u74 74),Z1208,Z1208⟩,⟨(R Z2217 u108 108),(R (R Z7041 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z565,(R (R Z4858 u8 8) u72 72),Z565,Z565⟩,⟨(R u21 Z1455 21),Z6274,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2411,(R (R Z7213 u10 10) u74 74),Z2411,Z2411⟩,Z3206⟩,⟨⟨Z759,(R Z5100 u22 22),Z759,Z759⟩,⟨Z1636,(R Z6745 u54 54),Z1636,Z1636⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7428,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3373⟩,⟨⟨Z995,Z5692,Z995,Z995⟩,⟨(R u101 Z1901 101),Z6900,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R Z7788 u54 54),Z2803,Z2803⟩,Z3694⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4759 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1253 u72 72),(R Z6092 u54 54),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7109,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z644 u5 5),(R (R Z4887 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1513,Z6458,Z1513,Z1513⟩,⟨Z2435,(R (R Z7247 u10 10) u74 74),Z2435,Z2435⟩,Z3259⟩,⟨⟨(R Z799 u8 8),Z5189,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1656,Z6771,Z1656,Z1656⟩,⟨(R u116 Z2621 116),Z7478,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3463⟩,⟨⟨(R u116 Z1033 116),Z5751,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1961 37),Z6921,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,(R Z7841 u54 54),Z2847,Z2847⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3974 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u85 85),Z5851,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6973,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u116 Z2891 116)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z7171 u54 54),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z691,Z4984,Z691,Z691⟩,⟨Z1550,(R Z6663 u54 54),Z1550,Z1550⟩,⟨Z2463,Z7296,Z2463,Z2463⟩,Z3283⟩,⟨⟨(R u65 Z866 65),(R (R Z5466 u22 22) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,Z6837,Z1799,Z1799⟩,⟨(R u116 Z2694 116),Z7555,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4542,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1183,Z5984,Z1183,Z1183⟩,⟨(R u121 Z2100 121),Z7014,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z520 27),(R (R Z4836 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1403 27),(R (R Z6211 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,(R (R Z7196 u10 10) u74 74),Z2376,Z2376⟩,Z3192⟩,⟨⟨(R Z723 u74 74),Z5038,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1596 91),Z6723,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z7368,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3316⟩,⟨⟨Z934,Z5583,Z934,Z934⟩,⟨(R u37 Z1879 37),(R Z6882 u54 54),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2780,Z7699,Z2780,Z2780⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4746 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6053,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2222,(R (R Z7047 u10 10) u74 74),Z2222,Z2222⟩,(R u57 Z2950 57)⟩,⟨⟨Z608,(R (R (R Z4864 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨(R Z1494 u85 85),Z6320,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2416,(R (R Z7230 u10 10) u74 74),Z2416,Z2416⟩,Z3210⟩,⟨⟨Z765,Z5116,Z765,Z765⟩,⟨Z1643,(R (R Z6749 u10 10) u74 74),Z1643,Z1643⟩,⟨(R u116 Z2578 116),Z7435,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3380⟩,⟨⟨(R Z1013 u52 52),(R Z5712 u36 36),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1933 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2807,Z7806,Z2807,Z2807⟩,Z3743⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4765 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6096,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z7115 u54 54),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z650,(R (R Z4900 u8 8) u72 72),Z650,Z650⟩,⟨Z1529,Z6510,Z1529,Z1529⟩,⟨Z2439,(R (R (R Z7262 u10 10) u54 54) u74 74),Z2439,Z2439⟩,Z3264⟩,⟨⟨Z804,(R Z5380 u36 36),Z804,Z804⟩,⟨(R u98 Z1749 98),Z6778,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 Z2630 116),Z7488,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3472⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5767 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1971 37),Z6927,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2853,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1132,Z5793,Z1132,Z1132⟩,⟨(R u101 Z1986 101),(R Z6943 u54 54),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2859⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4783 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1344,(R (R Z6102 u10 10) u74 74),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z7140,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z670,Z4909,Z670,Z670⟩,⟨Z1536,Z6578,Z1536,Z1536⟩,⟨Z2444,(R (R Z7270 u10 10) u74 74),Z2444,Z2444⟩,Z3270⟩,⟨⟨Z816,(R Z5427 u22 22),Z816,Z816⟩,⟨(R u98 Z1758 98),Z6794,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u116 Z2677 116),Z7516,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3998 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1149 21),Z5872,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6983,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u116 Z2898 116)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1385 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R (R Z7179 u10 10) u74 74),Z2362,Z2362⟩,(R u121 Z3149 121)⟩,⟨⟨Z706,(R Z5013 u36 36),Z706,Z706⟩,⟨(R u27 Z1560 27),Z6682,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2471,Z7314,Z2471,Z2471⟩,Z3293⟩,⟨⟨(R Z904 u22 22),(R Z5490 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1817 u97 97),Z6858,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2699 116),Z7652,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u85 85),(R Z6020 u54 54),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u98 Z2148 98),Z7026,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4847 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R (R Z7203 u10 10) u74 74),Z2388,Z2388⟩,Z3199⟩,⟨⟨Z739,Z5074,Z739,Z739⟩,⟨Z1621,Z6730,Z1621,Z1621⟩,⟨(R Z2537 u97 97),(R Z7389 u54 54),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3339⟩,⟨⟨(R u91 Z971 91),Z5636,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6889,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2792,Z7771,Z2792,Z2792⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4751 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1236,Z6060,Z1236,Z1236⟩,⟨(R u44 Z2230 44),Z7059,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4876 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,Z6358,Z1500,Z1500⟩,⟨Z2427,(R (R Z7237 u10 10) u74 74),Z2427,Z2427⟩,Z3245⟩,⟨⟨Z772,Z5135,Z772,Z772⟩,⟨Z1649,(R (R Z6756 u10 10) u74 74),Z1649,Z1649⟩,⟨(R u98 Z2584 98),Z7463,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3388⟩,⟨⟨(R u116 Z1025 116),Z5735,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z6912 u10 10) u74 74),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2815,(R Z7815 u54 54),Z2815,Z2815⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1136,Z5822,Z1136,Z1136⟩,⟨(R u101 Z1996 101),Z6950,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2879⟩,⟨⟨Z293,(R (R (R Z4789 u8 8) u36 36) u72 72),Z293,Z293⟩,⟨(R Z1356 u74 74),Z6126,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2320 101),(R Z7160 u54 54),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u116 Z3096 116)⟩,⟨⟨Z675,(R (R Z4956 u22 22) u36 36),Z675,Z675⟩,⟨Z1542,Z6598,Z1542,Z1542⟩,⟨Z2449,(R (R Z7281 u10 10) u74 74),Z2449,Z2449⟩,Z3274⟩,⟨⟨(R Z825 u72 72),(R Z5443 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6804,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2683 116),Z7538,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z5960,Z1158,Z1158⟩,⟨(R Z2059 u72 72),Z7003,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u116 Z2902 116)⟩,⟨⟨Z406,(R (R Z4822 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R Z6198 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R (R (R Z7185 u10 10) u54 54) u74 74),Z2368,Z2368⟩,(R Z3180 u54 54)⟩,⟨⟨Z713,(R Z5019 u36 36),Z713,Z713⟩,⟨(R u91 Z1580 91),Z6713,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2481,(R Z7340 u54 54),Z2481,Z2481⟩,Z3303⟩,⟨⟨Z921,(R Z5505 u22 22),Z921,Z921⟩,⟨(R u116 Z1850 116),(R Z6871 u54 54),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7658,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4737 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u85 85),Z6028,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2175 44),(R Z7035 u54 54),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4855 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z6258,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z7209 u10 10) u74 74),Z2403,Z2403⟩,Z3203⟩,⟨⟨Z754,(R Z5090 u22 22),Z754,Z754⟩,⟨Z1631,Z6739,Z1631,Z1631⟩,⟨(R (R (R Z2564 u34 34) u52 52) u54 54),Z7409,(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R (R Z2564 u34 34) u52 52) u54 54)⟩,Z3357⟩,⟨⟨(R u91 Z980 91),(R Z5665 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z6896,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,Z7782,Z2800,Z2800⟩,Z3690⟩⟩,⟨⟨⟨Z175,(R (R Z4756 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1250 u72 72),Z6082,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2239 44),Z7086,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4883 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1506,(R Z6392 u54 54),Z1506,Z1506⟩,⟨Z2432,(R (R Z7243 u10 10) u74 74),Z2432,Z2432⟩,Z3252⟩,⟨⟨Z777,Z5146,Z777,Z777⟩,⟨Z1653,(R (R Z6762 u10 10) u74 74),Z1653,Z1653⟩,⟨Z2594,Z7474,Z2594,Z2594⟩,Z3446⟩,⟨⟨(R u116 Z1030 116),Z5748,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1958,Z6917,Z1958,Z1958⟩,⟨Z2830,Z7835,Z2830,Z2830⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5848,Z1140,Z1140⟩,⟨(R u101 Z2000 101),(R Z6956 u54 54),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2888⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u27 Z1377 27),(R Z6158 u54 54),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z7165,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z685,Z4972,Z685,Z685⟩,⟨Z1547,Z6628,Z1547,Z1547⟩,⟨(R u44 Z2453 44),(R (R (R Z7290 u10 10) u54 54) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3279⟩,⟨⟨Z830,(R Z5462 u22 22),Z830,Z830⟩,⟨(R Z1787 u36 36),Z6824,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2689 116),Z7544,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4422,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1173,Z5974,Z1173,Z1173⟩,⟨(R Z2063 u72 72),Z7008,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z2909⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1399 27),(R (R Z6204 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2373,(R (R Z7191 u10 10) u74 74),Z2373,Z2373⟩,Z3186⟩,⟨⟨(R Z720 u74 74),Z5026,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1590 91),Z6719,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2485,Z7364,Z2485,Z2485⟩,Z3312⟩,⟨⟨Z931,(R Z5543 u36 36),Z931,Z931⟩,⟨(R u98 Z1857 98),Z6876,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2738 101),Z7676,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4742 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z6038,Z1210,Z1210⟩,⟨(R Z2219 u108 108),(R (R Z7042 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1476,(R Z6282 u54 54),Z1476,Z1476⟩,⟨Z2412,(R (R Z7214 u10 10) u74 74),Z2412,Z2412⟩,Z3207⟩,⟨⟨Z760,Z5104,Z760,Z760⟩,⟨Z1640,Z6746,Z1640,Z1640⟩,⟨(R u116 Z2571 116),Z7429,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3375⟩,⟨⟨Z1001,Z5704,Z1001,Z1001⟩,⟨(R u101 Z1903 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z7789,Z2804,Z2804⟩,Z3696⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4760 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6093,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7110,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z645,(R (R Z4888 u8 8) u72 72),Z645,Z645⟩,⟨Z1516,Z6464,Z1516,Z1516⟩,⟨(R u44 Z2436 44),(R (R Z7257 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨(R Z801 u8 8),Z5191,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1657,Z6773,Z1657,Z1657⟩,⟨(R u116 Z2623 116),(R Z7480 u54 54),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3469⟩,⟨⟨(R u116 Z1034 116),(R Z5761 u36 36),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1962 37),Z6923,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2849,(R Z7846 u54 54),Z2849,Z2849⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u85 85),Z5852,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6976,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u116 Z2892 116)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4805 u8 8) u22 22) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z6174 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,(R (R Z7173 u10 10) u74 74),Z2356,Z2356⟩,(R u121 Z3138 121)⟩,⟨⟨Z699,Z4991,Z699,Z699⟩,⟨Z1551,Z6666,Z1551,Z1551⟩,⟨Z2464,Z7299,Z2464,Z2464⟩,Z3284⟩,⟨⟨(R u65 Z872 65),(R (R Z5470 u22 22) u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1812 u97 97),Z6850,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2695 116),(R Z7558 u54 54),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z4546,Z88,Z88⟩,⟨Z1184,Z5986,Z1184,Z1184⟩,⟨(R u121 Z2102 121),Z7015,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4838 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R (R Z6214 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,(R (R Z7197 u10 10) u74 74),Z2377,Z2377⟩,Z3194⟩,⟨⟨Z724,Z5039,Z724,Z724⟩,⟨(R u91 Z1597 91),Z6725,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),Z7372,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3317⟩,⟨⟨Z935,Z5591,Z935,Z935⟩,⟨(R u37 Z1880 37),Z6883,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2783,Z7700,Z2783,Z2783⟩,Z3647⟩⟩,⟨⟨⟨Z139,(R (R Z4747 u8 8) u72 72),Z139,Z139⟩,⟨(R (R Z1227 u8 8) u22 22),Z6054,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 Z2224 44),(R (R Z7048 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z612 u74 74),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1495 u85 85),Z6344,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2418,(R (R Z7232 u10 10) u74 74),Z2418,Z2418⟩,Z3211⟩,⟨⟨Z766,Z5125,Z766,Z766⟩,⟨Z1644,(R (R Z6750 u10 10) u74 74),Z1644,Z1644⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7438,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3382⟩,⟨⟨Z1016,(R Z5714 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1934 101),(R (R Z6906 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2808,Z7807,Z2808,Z2808⟩,Z3746⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4766 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6097,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z7116,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z665,(R (R Z4901 u8 8) u72 72),Z665,Z665⟩,⟨Z1530,Z6526,Z1530,Z1530⟩,⟨(R u44 Z2440 44),(R (R Z7263 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨Z806,(R Z5381 u36 36),Z806,Z806⟩,⟨(R u98 Z1752 98),Z6781,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2632,Z7503,Z2632,Z2632⟩,Z3473⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5770 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1972 37),(R Z6929 u54 54),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2854,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,Z5799,Z1133,Z1133⟩,⟨(R u101 Z1987 101),Z6944,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2867⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4785 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1348,Z6106,Z1348,Z1348⟩,⟨(R u101 Z2313 101),(R Z7142 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3052⟩,⟨⟨Z671,Z4910,Z671,Z671⟩,⟨Z1539,Z6579,Z1539,Z1539⟩,⟨(R u44 Z2446 44),(R (R Z7271 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3271⟩,⟨⟨Z819,(R Z5431 u22 22),Z819,Z819⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6798,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u116 Z2680 116),Z7534,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3508⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4002 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1150 21),Z5954,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2042,Z6986,Z2042,Z2042⟩,Z2899⟩,⟨⟨(R Z349 u72 72),(R (R Z4815 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R (R Z7180 u10 10) u74 74),Z2365,Z2365⟩,(R u121 Z3150 121)⟩,⟨⟨Z707,(R Z5014 u36 36),Z707,Z707⟩,⟨(R u27 Z1564 27),Z6684,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2475,Z7319,Z2475,Z2475⟩,Z3294⟩,⟨⟨(R Z906 u22 22),(R Z5491 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u98 Z1845 98),(R Z6860 u54 54),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2700,Z7654,Z2700,Z2700⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4733 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1197 u85 85),Z6022,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z2160 98),(R Z7028 u54 54),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R Z6227 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R Z7204 u10 10) u74 74),Z2389,Z2389⟩,Z3200⟩,⟨⟨Z747,Z5077,Z747,Z747⟩,⟨Z1622,(R (R Z6731 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2541,Z7390,Z2541,Z2541⟩,Z3351⟩,⟨⟨(R u91 Z973 91),Z5637,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z6890,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2794,(R Z7773 u54 54),Z2794,Z2794⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4752 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1238,Z6066,Z1238,Z1238⟩,⟨(R u44 Z2233 44),(R Z7065 u54 54),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4877 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,Z6366,Z1501,Z1501⟩,⟨Z2429,(R (R Z7239 u10 10) u74 74),Z2429,Z2429⟩,Z3246⟩,⟨⟨Z773,Z5136,Z773,Z773⟩,⟨Z1650,(R (R Z6758 u10 10) u74 74),Z1650,Z1650⟩,⟨Z2585,(R Z7465 u54 54),Z2585,Z2585⟩,Z3390⟩,⟨⟨Z1026,Z5736,Z1026,Z1026⟩,⟨(R u101 Z1939 101),(R (R (R Z6914 u10 10) u54 54) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,(R Z7816 u54 54),Z2817,Z2817⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1137,Z5834,Z1137,Z1137⟩,⟨(R u101 Z1997 101),Z6951,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2884 u52 52)⟩,⟨⟨(R Z294 u72 72),(R (R Z4791 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1357 u74 74),Z6134,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2322 101),Z7161,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z679,(R Z4957 u22 22),Z679,Z679⟩,⟨Z1544,Z6612,Z1544,Z1544⟩,⟨Z2450,(R (R (R Z7284 u10 10) u54 54) u74 74),Z2450,Z2450⟩,Z3275⟩,⟨⟨(R Z827 u72 72),(R Z5452 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6820,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u116 Z2684 116),Z7540,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4026 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1164 21),(R (R Z5962 u10 10) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2060 u72 72),Z7004,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u116 Z2903 116)⟩,⟨⟨(R u1 Z417 1),(R (R Z4824 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1391 91),(R (R Z6201 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2369,(R (R Z7186 u10 10) u74 74),Z2369,Z2369⟩,(R Z3182 u54 54)⟩,⟨⟨Z717,(R Z5020 u36 36),Z717,Z717⟩,⟨(R u91 Z1584 91),(R (R Z6714 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2482 u108 108),Z7347,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3305⟩,⟨⟨Z924,(R Z5506 u22 22),Z924,Z924⟩,⟨Z1851,Z6872,Z1851,Z1851⟩,⟨(R u101 Z2729 101),Z7661,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4739 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z6030,Z1201,Z1201⟩,⟨Z2207,(R (R Z7038 u10 10) u74 74),Z2207,Z2207⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4856 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z6264,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z7210 u10 10) u74 74),Z2404,Z2404⟩,Z3204⟩,⟨⟨Z755,(R Z5091 u22 22),Z755,Z755⟩,⟨Z1634,Z6742,Z1634,Z1634⟩,⟨(R (R (R Z2567 u34 34) u52 52) u54 54),Z7410,(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R (R Z2567 u34 34) u52 52) u54 54)⟩,Z3359⟩,⟨⟨Z985,(R Z5670 u36 36),Z985,Z985⟩,⟨(R u101 Z1896 101),(R Z6898 u54 54),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,(R Z7784 u54 54),Z2801,Z2801⟩,Z3691⟩⟩,⟨⟨⟨Z181,(R (R Z4757 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1251 u72 72),Z6084,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2242 44),Z7090,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4885 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1507,Z6394,Z1507,Z1507⟩,⟨Z2433,(R (R (R Z7245 u10 10) u54 54) u74 74),Z2433,Z2433⟩,Z3257⟩,⟨⟨Z780,Z5175,Z780,Z780⟩,⟨Z1654,(R (R Z6763 u10 10) u74 74),Z1654,Z1654⟩,⟨Z2606,(R Z7476 u54 54),Z2606,Z2606⟩,Z3447⟩,⟨⟨(R u116 Z1031 116),Z5749,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1959 37),Z6918,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,Z7836,Z2841,Z2841⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5849,Z1141,Z1141⟩,⟨Z2011,Z6957,Z2011,Z2011⟩,Z2889⟩,⟨⟨Z298,(R (R (R Z4801 u8 8) u22 22) u72 72),Z298,Z298⟩,⟨(R u91 Z1378 91),Z6162,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z7166,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z686,Z4980,Z686,Z686⟩,⟨Z1548,Z6654,Z1548,Z1548⟩,⟨(R u44 Z2454 44),(R (R (R Z7291 u10 10) u54 54) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3281⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5463 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1788 u36 36),(R Z6826 u54 54),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2692 116),Z7552,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4438,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z5976,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z7011,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z455 u74 74),(R (R Z4831 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1401 27),(R (R Z6209 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R (R Z7193 u10 10) u74 74),Z2374,Z2374⟩,Z3187⟩,⟨⟨Z721,Z5029,Z721,Z721⟩,⟨(R u91 Z1591 91),Z6720,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2486 u108 108),Z7365,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3314⟩,⟨⟨Z932,(R Z5544 u36 36),Z932,Z932⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6877,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u101 Z2740 101),(R Z7679 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4743 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,Z6040,Z1219,Z1219⟩,⟨(R Z2220 u108 108),(R (R Z7044 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1477,Z6286,Z1477,Z1477⟩,⟨Z2414,(R (R Z7227 u10 10) u74 74),Z2414,Z2414⟩,Z3208⟩,⟨⟨Z761,Z5111,Z761,Z761⟩,⟨Z1641,Z6747,Z1641,Z1641⟩,⟨Z2574,(R Z7431 u54 54),Z2574,Z2574⟩,Z3376⟩,⟨⟨Z1003,(R Z5709 u36 36),Z1003,Z1003⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6902 u10 10) u74 74),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2805,(R Z7794 u54 54),Z2805,Z2805⟩,Z3727⟩⟩,⟨⟨⟨Z191,(R (R Z4761 u8 8) u72 72),Z191,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6094,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z7112,Z2276,Z2276⟩,(R u121 Z2982 121)⟩,⟨⟨Z647,(R (R Z4898 u8 8) u72 72),Z647,Z647⟩,⟨Z1519,Z6472,Z1519,Z1519⟩,⟨Z2437,(R (R Z7259 u10 10) u74 74),Z2437,Z2437⟩,Z3262⟩,⟨⟨(R Z802 u8 8),(R Z5374 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1658,Z6774,Z1658,Z1658⟩,⟨(R u116 Z2626 116),Z7482,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3470⟩,⟨⟨(R u116 Z1035 116),(R Z5764 u36 36),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1969 37),Z6924,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R Z7847 u54 54),Z2850,Z2850⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3979 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u85 85),Z5869,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6977,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2894⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z6176 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,(R (R Z7174 u10 10) u74 74),Z2358,Z2358⟩,(R u121 Z3142 121)⟩,⟨⟨Z700,(R Z4992 u36 36),Z700,Z700⟩,⟨Z1552,Z6668,Z1552,Z1552⟩,⟨Z2465,Z7301,Z2465,Z2465⟩,Z3288⟩,⟨⟨(R Z878 u85 85),(R Z5474 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1813 u97 97),Z6851,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2696 116),(R Z7564 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4671,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z5994,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z7022,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),(R (R (R Z6222 u10 10) u54 54) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,(R (R (R Z7199 u10 10) u54 54) u74 74),Z2379,Z2379⟩,Z3195⟩,⟨⟨Z726,Z5040,Z726,Z726⟩,⟨(R u91 Z1598 91),Z6726,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z7375,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3325⟩,⟨⟨(R u27 Z941 27),Z5601,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1882 37),(R (R Z6884 u10 10) u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2786,Z7703,Z2786,Z2786⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4748 u8 8) u72 72),Z141,Z141⟩,⟨Z1229,Z6055,Z1229,Z1229⟩,⟨(R u44 Z2226 44),(R (R (R Z7050 u10 10) u54 54) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1496,Z6348,Z1496,Z1496⟩,⟨Z2420,(R (R Z7233 u10 10) u74 74),Z2420,Z2420⟩,Z3219⟩,⟨⟨Z768,Z5127,Z768,Z768⟩,⟨Z1646,(R (R Z6752 u10 10) u74 74),Z1646,Z1646⟩,⟨(R u116 Z2580 116),(R Z7458 u54 54),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3384⟩,⟨⟨(R u116 Z1019 116),(R Z5715 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1935 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2810,(R Z7809 u54 54),Z2810,Z2810⟩,Z3749⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4772 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6098,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z7119,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z666,(R (R Z4902 u8 8) u72 72),Z666,Z666⟩,⟨Z1531,Z6570,Z1531,Z1531⟩,⟨(R u44 Z2441 44),(R (R Z7266 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3266⟩,⟨⟨Z807,Z5402,Z807,Z807⟩,⟨(R u98 Z1753 98),Z6787,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2646,Z7504,Z2646,Z2646⟩,Z3475⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5771 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1973 37),Z6935,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2855,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25996 ok25996)
