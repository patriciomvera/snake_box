import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s39412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 1071977664975962154) (lf 57349)) (node (lf 7181131819) (lf 1144050654123114616) (lf 7181131819) (lf 7181131819)) (node (lf 184724396580942) (lf 806229004821676040) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 9445426597056309575692) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 110512261243017) (lf 3539327) (lf 9445732873716808532038) (lf 110512261243017)) (node (lf 1466519) (lf 900825489059872796) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 98417296883748) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 8781713105571002810380) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 109962438205480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399665309) (lf 1135017068535447592) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 1071971072536854608) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664395965) (lf 8707854072781503954958) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1843353) (lf 131954483134528) (lf 1843353) (lf 1843353)) (node (lf 8486466157489704943750) (lf 1135039059975962682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621353597059760168) (lf 1062924286098227208) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482761497348356702400) (lf 936838887815807012) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335431) (lf 3260753) (lf 1153024867290349628) (lf 1335431)) (node (lf 892989) (lf 8265006119719660945432) (lf 892989) (lf 892989)) (node (lf 8043744303020015894674) (lf 1153019920025387016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363561) (lf 990868890009813004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593105864873598986) (lf 131951597019160) (lf 8560289170271767347292) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 8265105201110486532124) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 12013043754) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238713) (lf 8117306060842591354894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569883) (lf 878300895061114926) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341791) (lf 1117024660258488360) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 7674476113383164837896) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 8560027925209495666714) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 139651400097918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695949) (lf 9298276011418640646208) (lf 1695949) (lf 1695949)) (node (lf 136904835899561) (lf 1044909887320522760) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260685) (lf 8707800041680603316260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3457381) (lf 1062958370958917700) (lf 303109)) (node (lf 130854635823246) (lf 1144046256949018648) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376054855) (lf 990890333708189708) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 936825693676273676) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 9298275991627431346204) (lf 34638576050203) (lf 34638576050203)) (node (lf 9298167940976408625308) (lf 103366106054716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 846754799835119630) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 878307492533633076) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575997) (lf 9298113871936450363438) (lf 8657575997) (lf 8657575997)) (node (lf 130307497681061) (lf 8707502788712033533960) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 1062934181703090202) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6912598055) (lf 131955758227542) (lf 6912598055) (lf 6912598055)) (node (lf 15906513101) (lf 1117018065336205412) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 8560280116893024223240) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 891816085010481194) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3473779) (lf 1071978764487606340) (lf 13355786375)) (node (lf 4094074917) (lf 1080959578549895196) (lf 4094074917) (lf 4094074917)) (node (lf 8120967253) (lf 98415820701710) (lf 8120967253) (lf 8120967253)) (node (lf 8121131061) (lf 8560226075896518934540) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080579607) (lf 109964250300446) (lf 2080579607) (lf 2080579607)) (node (lf 4094124085) (lf 900818892795314216) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862815) (lf 135805658841156) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852565098911132447113276) (lf 1152999578522910734) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122608365592719) (lf 1008908580441292858) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463387459588) (lf 9298023803242437673012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777095) (lf 6936714436824497684488) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904001) (lf 891802890870800420) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7046766601) (lf 131956697751652) (lf 7046766601) (lf 7046766601)) (node (lf 14027448519) (lf 1117024664016584800) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167116) (lf 7305550241306580729868) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359031) (lf 936857579513495594) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3260743) (lf 1071978764487606314) (lf 90119)) (node (lf 499755) (lf 7084252369413516525592) (lf 499755) (lf 499755)) (node (lf 15101206729) (lf 98415417835528) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452495) (lf 7305649320498383061004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 221195) (lf 878287699444989976) (lf 9445804931310846591046) (lf 221195)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 891811143516471332) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 693632412504244238) (lf 974951) (lf 974951))) (node (node (lf 120407194820755) (lf 963877533915988008) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472861) (lf 1080980470076440616) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838161) (lf 1112518865231642718) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345000124) (lf 8707863079980758712334) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2885984291) (lf 1135014321366990912) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 1117002671636545600) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 7305757404690416893960) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 1062939679261229092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3227993) (lf 8117504244514963456060) (lf 1597579)) (node (lf 1433647) (lf 131954818351128) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 1112473779751305228) (lf 5704933445) (lf 5704933445)) (node (lf 132507057856721) (lf 1071933684510441484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842271574514024582) (lf 1144021517937393688) (lf 9445777921807710224476) (lf 7600842271574514024582)) (node (lf 12416622745) (lf 1080987066340999196) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 114354578415658) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 8781388847497343172622) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 954858787842981934) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 8264979110216524578862) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8707493781512778776584) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106334) (lf 990876586591207450) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063557) (lf 1026937276360065108) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679499) (lf 131955624050772) (lf 1679499) (lf 1679499)) (node (lf 132506789159081) (lf 8117459179931387346952) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244303) (lf 8560280132286187012132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 999913472794427460) (lf 11074084997)) (node (lf 4362461225) (lf 6862945485923151052828) (lf 4362461225) (lf 4362461225)) (node (lf 122609976533143) (lf 1044912086343639052) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1062926485121695756) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 131951865454620) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 8264925058224903012382) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 1112510066856788028) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8191201123528620867598) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551960982613777367054) (lf 1008905281906409524) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559225) (lf 9371954891426951331886) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079461) (lf 693629112224530440) (lf 134706081079461) (lf 134706081079461)) (node (lf 14167680482238421467200) (lf 8117504225823265783834) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 138554572865660) (lf 15906480269) (lf 15906480269)) (node (lf 16846282987) (lf 8560289124092278980616) (lf 16846282987) (lf 16846282987)) (node (lf 3457315) (lf 1044938474622779434) (lf 3457315) (lf 3457315)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 1153049056546455620) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 7084360458003596869660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248956272724) (lf 936847138313863182) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7852564565) (lf 8191345237617185357836) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 131954482855966) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 9371783751342576058408) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 1112503470458011718) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768189) (lf 8560181040999756775438) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15100797085) (lf 1116999922454822970) (lf 15100797085) (lf 15100797085)) (node (lf 12027736550504854511682) (lf 1080987067951611956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143526567) (lf 8117306057544056471560) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751809) (lf 1044925280483098660) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128104447402121) (lf 131956831969382) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930598604) (lf 8559928838321111941132) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522871) (lf 1062958370958917674) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 1153052355081388074) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 900812294651707416) (lf 2885984269) (lf 2885984269)) (node (lf 5839167571) (lf 1112497968739041288) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8560027917512914272268) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 878307490654584856) (lf 8781641085360360095824) (lf 1269899)) (node (lf 1515577) (lf 1026930676673052700) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1112516662316040228) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 8559982882616152113166) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 1035935127954047016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 8412724196293774934056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490641) (lf 1153057309863182440) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089087) (lf 9445777878926756741134) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325832) (lf 8412724209487914467392) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404873) (lf 8560136001704948105224) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 8117459195324550135844) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 8781587031169715273788) (lf 7158066364012550996100)) (node (lf 4228243471) (lf 8265096191712208519192) (lf 4228243471) (lf 4228243471)) (node (lf 696389) (lf 846775145632071692) (lf 696389) (lf 696389)) (node (lf 1153054011731837136) (lf 7674692288364302270476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1171593) (lf 837755301926486044) (lf 9445795937305731367006) (lf 1171593)) (node (lf 16711688377) (lf 8486529180390187106332) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218701) (lf 120952453488682) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523849851) (lf 891790796242894862) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 131953072824366) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 1080969475362652206) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 6051171642093026263048) (lf 59930430971973) (lf 59930430971973)) (node (lf 9408965512754617893054) (lf 846761396904886298) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810740302977712260) (lf 131955623100483) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1695883) (lf 1117010368754810966) (lf 1695883) (lf 1695883)) (node (lf 9150666052578913616040) (lf 9445624753240890982408) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195157) (lf 8560289139485441769508) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1153035862406725700) (lf 1006706695)) (node (lf 483379) (lf 8412471988117571960860) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 1062947927746248716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 8117459182130410602508) (lf 2056403) (lf 2056403))) (node (node (lf 5704491027) (lf 1134992877333479452) (lf 5704491027) (lf 5704491027)) (node (lf 9224227824150620029082) (lf 131954818400286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 120958292295748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492573) (lf 9445579720543152078862) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966579355) (lf 131954483036212) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151800) (lf 1144046258425413678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260004) (lf 7674539163777948139528) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002361) (lf 8191345245313766752282) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503515783) (lf 131956429316192) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 8389501029) (lf 9445777875628221857800) (lf 8389501029) (lf 8389501029)) (node (lf 3195179) (lf 108856349327402) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 8560226107782356140102) (lf 1188963496369373188)) (node (lf 93696104730989123072213014) (lf 9297969746852769595420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 1112518859862933518) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 9445723834631716569100) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 9371810772940340330536) (lf 8389140541) (lf 8389140541)) (node (lf 9371954918370892693662) (lf 1112516664597741638) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719085) (lf 8117504219226196017166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843359) (lf 954870336271843392) (lf 1843359) (lf 1843359)) (node (lf 127008023060679) (lf 1144046258828066868) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 8781388844198808289288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250849) (lf 846766894463025188) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 128105521160329) (lf 136355549110392) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 1117024664419237990) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 6051225687487578062860) (lf 69826438291503) (lf 69826438291503)) (node (lf 3350935) (lf 999913472794427434) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 999902477678051388) (lf 1335429)) (node (lf 499749) (lf 900818891721572376) (lf 499749) (lf 499749)) (node (lf 14295916691) (lf 1112516660436992008) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 846753699786473484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918820095354028164) (lf 1008889888743620632) (lf 9445732879214366670928) (lf 918820095354028164)) (node (lf 4362543145) (lf 1144024266984898588) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 1153057305299779620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034793) (lf 6936714440123032567822) (lf 8658034793) (lf 8658034793))) (node (node (lf 4093878299) (lf 1116999921246863400) (lf 4093878299) (lf 4093878299)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 630578717441228808) (lf 15101305041) (lf 15101305041)) (node (lf 141304358985967) (lf 738675004102967322) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3557105701) (lf 126457260564582) (lf 3557105701) (lf 3557105701)) (node (lf 745551) (lf 9371954901322555981888) (lf 745551) (lf 745551)) (node (lf 136905372803301) (lf 891787497708224520) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 9445624768634053771300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 936857579513495620) (lf 2483101701)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 16376307922) (lf 891811141905858572) (lf 16376307922) (lf 16376307922)) (node (lf 1007715) (lf 8707709956493916209164) (lf 1007715) (lf 1007715))) (node (node (lf 14026907785) (lf 109964250284060) (lf 14026907785) (lf 14026907785)) (node (lf 9150449853405299277976) (lf 9150620974244193681436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 129754385449002) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 1044913185855193102) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861581) (lf 1135002772938129454) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 1117002670428586030) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 7674485120582419595272) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841345) (lf 8781496940485470027802) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1026919682161262724) (lf 1144030866671910996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1794187) (lf 1135030264822464608) (lf 1794187) (lf 1794187)) (node (lf 7449960547) (lf 8707800026287440527368) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 8781695104366632828964) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 1071977664975962180) (lf 4764852231)) (node (lf 1532083) (lf 9297915703657241051164) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 1153057303689166860) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 8781541968785162420236) (lf 1728691) (lf 1728691))) (node (node (lf 5704687645) (lf 783713205909569566) (lf 5704687645) (lf 5704687645)) (node (lf 35738222026805) (lf 1080959579355201576) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195735) (lf 135805256138820) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419804) (lf 999877188910612494) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14966579343) (lf 878307492936286266) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 8707556831907562078216) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 9445732849527552720922) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2751766537) (lf 1135030264486920288) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 9298276022413756923988) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091621) (lf 6051171644292049518604) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375413) (lf 127550328700970) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520455) (lf 3539325) (lf 8781641079862801956934) (lf 11342520455)) (node (lf 1515671) (lf 1080966175619760156) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 98416626008090) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 9445732841830971326476) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 878300894658461736) (lf 10268893321) (lf 10268893321)) (node (lf 8389107741) (lf 1026930677478359080) (lf 8389107741) (lf 8389107741)) (node (lf 53332690051153) (lf 1044949474772582480) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653501) (lf 8781587005880947834894) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1581213) (lf 1026927930309902400) (lf 1581213) (lf 1581213)) (node (lf 8486466157489772093634) (lf 1008916280176803898) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755045) (lf 936823494652805128) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 8191201135623248773156) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1044936279962468488) (lf 139654083993726) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 1144052859924365436) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 7674539165976971395084) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3195205) (lf 1153035862406725674) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 1153042459476590634) (lf 90117)) (node (lf 32438747488291) (lf 1144050657881211000) (lf 32438747488291) (lf 32438747488291)) (node (lf 22549364817) (lf 1112473779482869768) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735727) (lf 738667307521572876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7379454317793297612932) (lf 3277185) (lf 9445777909713082318918) (lf 7379454317793297612932)) (node (lf 1564839) (lf 7822284264148849655836) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 846775147242684452) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 9445795892225754628108) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957988797898440714) (lf 109964250382376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021045) (lf 1144024267790204968) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 1153035865829670992) (lf 6510321745) (lf 6510321745)) (node (lf 139104127525053) (lf 8781641049076476379150) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15101075609) (lf 1116998270033264704) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035271) (lf 954873085050912832) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598311464) (lf 1071931485487185928) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3162371) (lf 990882084149559332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3293521) (lf 7674737350748855124028) (lf 1597575)) (node (lf 892941) (lf 954873082366558232) (lf 892941) (lf 892941)) (node (lf 1744981) (lf 806222408020246540) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 999876089398771724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723245044522893318) (lf 131954482806808) (lf 8707863122861712195676) (lf 81605370723245044522893318)) (node (lf 94300641436780481642561560) (lf 1080981568782778396) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123709890978005) (lf 16576446506) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956185273) (lf 8191093037137563779086) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4093878285) (lf 864786795295408174) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 1144046258022760488) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 8117197971152999383048) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824415) (lf 846761396367867930) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517145063587) (lf 963886881576763476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679555) (lf 9372062987713613070400) (lf 1679555) (lf 1679555)) (node (lf 128108474212521) (lf 1062924286098440200) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326221) (lf 8781587017975575740452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3359079) (lf 1071965570347876420) (lf 565253)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 1112510063635562508) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 990868890010025996) (lf 2007251) (lf 2007251))) (node (node (lf 221203) (lf 1008892087766876188) (lf 221203) (lf 221203)) (node (lf 94905178124558541550665754) (lf 9372062967922403770396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 135802303053884) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 7305757407988951777294) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302559) (lf 109964250480692) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 1080987067548958766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081112293) (lf 8781289765007005958152) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 1071941381092048922) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 14027432077) (lf 131956832010342) (lf 14027432077) (lf 14027432077)) (node (lf 15906726115) (lf 8707854069482969071624) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 936852081955274794) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 1153043558988234820) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 9150368772665060474908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256153) (lf 891811142040076302) (lf 6510256153) (lf 6510256153)) (node (lf 8389566565) (lf 8707800028486463782924) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 954870333990141982) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1080962877890134056) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 140749501890628) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792886373586534460) (lf 7674737325460087685134) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1459221259480481796) (lf 954873084245606452) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407277777063) (lf 738665110243147784) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 936838887815594020) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 89464347826474012186542088) (lf 1117018065000661092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14966989007) (lf 1135039062526099552) (lf 14966989007) (lf 14966989007)) (node (lf 1135039063399416036) (lf 7674485122781442850828) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408183) (lf 990900775847247914) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 1062977062656868394) (lf 155655)) (node (lf 352269) (lf 900805697581842456) (lf 352269) (lf 352269)) (node (lf 16174948553) (lf 98415418048520) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 352267) (lf 878294296514854936) (lf 8191345275000580702288) (lf 352267)) (node (lf 2023591) (lf 954873082634993692) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 936847139790258212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 7305604285601620901902) (lf 974935) (lf 974935))) (node (node (lf 6862900449933387776138) (lf 1008898684836642856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 9150539916047970631720) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 1071978769118249054) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513899808129212) (lf 8781650056275731136526) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2886000675) (lf 1144019867797536832) (lf 2886000675) (lf 2886000675)) (node (lf 127557309112518) (lf 1135017070146060352) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608659657) (lf 7674692286165279014920) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326211) (lf 1071946878650187812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3277145) (lf 8191291220809935880252) (lf 1335443)) (node (lf 3154468879) (lf 1117002668952191000) (lf 3154468879) (lf 3154468879)) (node (lf 6241820741) (lf 806234502648332300) (lf 6241820741) (lf 6241820741)) (node (lf 141303419347153) (lf 1152998479011069964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597722761) (lf 756690508633669660) (lf 8707908159957497610334) (lf 9597722761)) (node (lf 16711622837) (lf 9150593952646429409308) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928845) (lf 114361222430762) (lf 123709890928845) (lf 123709890928845)) (node (lf 1121531563521933496) (lf 9445471634152094990350) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606860) (lf 1008913530592428078) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 1080966176827719726) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 8781280757807751200776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106302) (lf 1044919782924959770) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 1035944475614822484) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695939) (lf 1117009269243183188) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 8191246156226359771144) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293455) (lf 8707854084876131860516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 1044949469739221060) (lf 11074117765)) (node (lf 532521) (lf 7084306414808068325404) (lf 532521) (lf 532521)) (node (lf 1108007568553951430) (lf 1044933529236733964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 1071933684510654476) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 131954482839580) (lf 14161240211) (lf 14161240211)) (node (lf 138001528610971) (lf 1080959578684112926) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364451415) (lf 108863664209988) (lf 69825364451415) (lf 69825364451415)) (node (lf 9372081034554964132026) (lf 8560136005003482988558) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579287) (lf 1008913530995081268) (lf 10671579287) (lf 10671579287)) (node (lf 141300197728441) (lf 1080990366083891246) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008067021611234) (lf 6936669400828223897608) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680482238421270592) (lf 8191291202118238208026) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 139654084493438) (lf 1695823) (lf 1695823)) (node (lf 1126030764565946594) (lf 8707863076682223829000) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195173) (lf 1062952873400696874) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 1071986461069115460) (lf 13356032135)) (node (lf 1098981675520925874) (lf 900818891990007836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054145634328) (lf 936826795805245454) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 7852564533) (lf 8560280119092047478796) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 1116979578335592478) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 8265006128515753967656) (lf 4362575925) (lf 4362575925)) (node (lf 8265145767599913156766) (lf 1112510067527876678) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 8707754993589701623822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302681) (lf 1135014320964337722) (lf 1302681) (lf 1302681)) (node (lf 12027664488512300269574) (lf 9298167918430513791028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 8191093033839028895752) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 1062939679261016100) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 101716168319113) (lf 1117019164512288870) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 9372081019704308629600) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399366860) (lf 8707502790911056789516) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3309881) (lf 1071965570347876394) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 891816085010546748) (lf 1106053)) (node (lf 7315218469) (lf 1080956279746527256) (lf 7315218469) (lf 7315218469)) (node (lf 6107603027) (lf 990890333439754248) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 8707601870102859120652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 109964250251288) (lf 9445723872015111913552) (lf 1155085)) (node (lf 4362543157) (lf 131954818383900) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1062947929356861476) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 8707556835206096961550) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 131952670761000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671898730652) (lf 8486511172588747358248) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15101321425) (lf 5239505895649074839560) (lf 15101321425) (lf 15101321425)) (node (lf 70927023726687) (lf 8781713106670514438158) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 123158725222496) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 1080987068756918336) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404841) (lf 8707709954294892953608) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211529) (lf 8191246171619522560036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3342685) (lf 8191345264005464424508) (lf 1089541)) (node (lf 7449468943) (lf 1080980469002698776) (lf 7449468943) (lf 7449468943)) (node (lf 6241820741) (lf 1112492471449255948) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011731804368) (lf 8117414146134136815628) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14026924169) (lf 864776899690758172) (lf 14026924169) (lf 14026924169)) (node (lf 12416524441) (lf 1080989265364287516) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 120958292295722) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 936826793187688462) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 131954482987054) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 954873083842953262) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 639585916695986184) (lf 59930430971941) (lf 59930430971941)) (node (lf 2105473) (lf 7674692296060883664922) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682362613922) (lf 131955624009812) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1794243) (lf 1144031966519083094) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 8117504215927661133832) (lf 1925227) (lf 1925227)) (node (lf 3227925) (lf 8781650068370359042084) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 999920069864292420) (lf 4764803079)) (node (lf 417827) (lf 8486258964412544385052) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 1071933684510515212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 3557007385) (lf 1135014318951071772) (lf 3557007385) (lf 3557007385)) (node (lf 1126003273486450842) (lf 1080987066475216926) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 122057803939908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492541) (lf 891790796243107854) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671546511) (lf 1116999922052169780) (lf 10671546511) (lf 10671546511)) (node (lf 1597507) (lf 7084387492795500675124) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611172) (lf 8117261021547782684680) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002353) (lf 8560280126788628873242) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486285992611741450374) (lf 1117015862219309152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 1080987070099095636) (lf 5436465167) (lf 5436465167)) (node (lf 1639378441399517284) (lf 9445795890026731372552) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 114354578554922) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 9445669823322025230406) (lf 1188972292462395396)) (node (lf 1515699) (lf 9371756723147742019612) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 1071955127135223822) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 8560289126291302236172) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 954873083440300072) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 1153057307581481030) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8191291195521168441358) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075615) (lf 963877535526600768) (lf 15101075615) (lf 15101075615)) (node (lf 127007083520135) (lf 8265006138411358617658) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 9445471630853560107016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250817) (lf 7305757420083579682852) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 828755251310133384) (lf 136355549569144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 1144046262183510118) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538450182222) (lf 6936669403027247153164) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3522881) (lf 1044949469739221034) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1044938474622844988) (lf 1597573)) (node (lf 303117) (lf 1080962876816392216) (lf 303117) (lf 303117)) (node (lf 14698602707) (lf 1062947927477813256) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 76970377691148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 9445777915210640457808) (lf 1171471)) (node (lf 4362543129) (lf 8265096193911231774748) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 103358119960618) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121032761) (lf 738668408778031118) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241361947) (lf 1135014319756378152) (lf 6241361947) (lf 6241361947)) (node (lf 4362592303) (lf 9371954888128416448552) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 6936606350433440595976) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985951) (lf 738675005847797786) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6778331173) (lf 16107765955) (lf 6778331173) (lf 6778331173)) (node (lf 876623) (lf 1117024661869101120) (lf 876623) (lf 876623)) (node (lf 132506789388489) (lf 936823494653018120) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 8117504231320823922724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 990900775847247940) (lf 4630585349)) (node (lf 104465350049934) (lf 1080987066072563736) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283858) (lf 1112497969007476748) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 8781496932788888633356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1712269) (lf 954848892238331932) (lf 1712269) (lf 1712269)) (node (lf 1531963) (lf 1117024659453181980) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 130849266098218) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 1062927584633110542) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 1144024268192858158) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 8117206978352254140424) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808609) (lf 936833390257668122) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1026919682362613892) (lf 1008923977362178134) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1925259) (lf 1144037464077221984) (lf 1925259) (lf 1925259)) (node (lf 8255299691) (lf 8781587002582412951560) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 9445777891021384646692) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9597689991) (lf 3359091) (lf 1153042459476590660) (lf 9597689991)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 806234502782550030) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 9445624755439914237964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046451145162756) (lf 878300893987373086) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4362575931) (lf 9150368779262130241576) (lf 4362575931) (lf 4362575931)) (node (lf 140202833862875) (lf 129754385449028) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419772) (lf 1044913185855406094) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966841503) (lf 109964250529850) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 7822284277342989189172) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 8781343808202534502408) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969569) (lf 9445777885523826507802) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7046766629) (lf 1144037459983581280) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 1080987070233313366) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823949) (lf 639588115719241740) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391797) (lf 129749620391978) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342651529) (lf 3359103) (lf 9445723866517553774662) (lf 11342651529)) (node (lf 2023609) (lf 9150422815860589019164) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 135800021352474) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 8707908114877520871436) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 878304193193394216) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187765) (lf 1035937876733116456) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 1112516665268830288) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224522429) (lf 9445669792535699652622) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1843357) (lf 1035935129564659776) (lf 1843357) (lf 1843357)) (node (lf 7896134315035445444742) (lf 131954818629690) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 990866690986557448) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 8560136017098110894116) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1044936279962452104) (lf 139654084452478) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 806221308240166920) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 8117261023746805940236) (lf 140203907735787) (lf 140203907735787)) (node (lf 3227973) (lf 999920069864292394) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 1044957166320730154) (lf 155653)) (node (lf 90068884532267569981440010) (lf 1144052853146370172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448521) (lf 806234502379896840) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 6936714439023520940044) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 106507) (lf 3309953) (lf 8781713137456840015942) (lf 106507)) (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 98417297096740) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 9445804899425009385484) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897410068490) (lf 954855489308098600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557138589) (lf 7896161319033439420456) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838173) (lf 1044956071842349148) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131228) (lf 9445723835731228196878) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843393) (lf 1116999922857476160) (lf 1843393) (lf 1843393)) (node (lf 114912455614601) (lf 1008916280579457088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598295080) (lf 1152996279987814408) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195139) (lf 999889283538518052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3342673) (lf 8117459208518689669180) (lf 1204363)) (node (lf 4093943821) (lf 963880281621315608) (lf 4093943821) (lf 4093943821)) (node (lf 5704933445) (lf 1112467182681440268) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363537) (lf 1044912086343565324) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11745222791) (lf 1116999920173121560) (lf 8781650099156684619868) (lf 11745222791)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 108863664209962) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284712) (lf 8560027918612425900046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361933) (lf 878307492130979886) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 8190984947447971807240) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 84666959085594) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905424130211) (lf 1008922874092453972) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794253) (lf 9372081002112122585152) (lf 1794253) (lf 1794253)) (node (lf 136905372803273) (lf 1071931485487398920) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162383) (lf 9445669804630327558180) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 1153030364848504900) (lf 4630814725)) (node (lf 385065) (lf 8264852999531353325596) (lf 385065) (lf 385065)) (node (lf 122609976631447) (lf 999897532962947084) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 999876089398984716) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1008913529384468508) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 9372080982320913285148) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 891816092325429308) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 7674692289463813898254) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575613) (lf 9150593962542034059310) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132901) (lf 9445372551661757775880) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 1153006175592677402) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1117019164847833190) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 8781641045777941495816) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 990895278289027114) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1062977062656868420) (lf 11208351879)) (node (lf 103916265447589) (lf 9297942725255005323292) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 1112497969141694478) (lf 8120868889) (lf 8120868889)) (node (lf 8389566549) (lf 8781587004781436207116) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 963877533244899358) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 900822191330246696) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099679) (lf 140754065293380) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768237) (lf 8117459183229922230286) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1302685) (lf 1035935129162006586) (lf 1302685) (lf 1302685)) (node (lf 11953940565910645915652) (lf 1008916279774150708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 7305649318299359805448) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751857) (lf 990882084149346340) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 92919941079177) (lf 1135032463510175844) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 1144046261780856928) (lf 16040730831) (lf 16040730831)) (node (lf 1080994218402152652) (lf 8117206980551277395980) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424567) (lf 999907975236206634) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 1153049056546455594) (lf 286727)) (node (lf 892971) (lf 8264843990133075312664) (lf 892971) (lf 892971)) (node (lf 16175079633) (lf 135798813392904) (lf 16175079633) (lf 16175079633)) (node (lf 140203773255855) (lf 8117306059743079727116) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1155211) (lf 878300893584719896) (lf 8560280156475442823248) (lf 1155211)) (node (lf 2023575) (lf 963880281889751068) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 1112503468176310308) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 7674539167076483022862) (lf 2040055) (lf 2040055))) (node (node (lf 8043492070650799079562) (lf 1008913530189774888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787683484) (lf 8265105207707556298792) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345490653) (lf 1062977067421630568) (lf 141302345490653) (lf 141302345490653)) (node (lf 9335178535360133824700) (lf 9445732842930482954254) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87650737709102135901454371) (lf 1144021520621748288) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114362699792520) (lf 1144024269400817728) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108608659625) (lf 8117414143935113560072) (lf 128108608659625) (lf 128108608659625)) (node (lf 3547567) (lf 1153011673150816292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3195229) (lf 8560226102284798001212) (lf 1597587)) (node (lf 7449468971) (lf 1144024266716463128) (lf 7449468971) (lf 7449468971)) (node (lf 761941) (lf 98415686270988) (lf 761941) (lf 761941)) (node (lf 141303419314385) (lf 846753700323491852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171597) (lf 878294296783290396) (lf 9445777922907221852254) (lf 1171597)) (node (lf 12953526441) (lf 9298167905236374257692) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 114357195898922) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315186360) (lf 846754799298101262) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361549) (lf 1026927929101942830) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 7822284274044454305838) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 9445363544462503018504) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 1062934181702877210) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 131955623100427) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794255) (lf 1135023667752697940) (lf 1794255) (lf 1794255)) (node (lf 9150666052579048063176) (lf 8560181037701221892104) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326223) (lf 8781641061171104284708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 90169349832837) (lf 3441003) (lf 1062963868517138500) (lf 90169349832837)) (node (lf 167130062766120) (lf 900812294920142876) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553951382) (lf 1044912087350706188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 1152998479011282956) (lf 2023603) (lf 2023603))) (node (node (lf 945853788618670227) (lf 1116978478823964700) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 855787295844221082) (lf 900822190659158046) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451359) (lf 135802974158916) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 8707709957593427836942) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 1026927929504596020) (lf 10671579279) (lf 10671579279)) (node (lf 17248559293) (lf 1117024660661141550) (lf 17248559293) (lf 17248559293)) (node (lf 1062977070778040484) (lf 693629113969360904) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 14167680482238152835136) (lf 8560226083593100328986) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 11745419399) (lf 131956428857440) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 1144050658216755320) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 8781650052977196253192) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 1071960072789655594) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 1153051255569743940) (lf 7305658333200028598407)) (node (lf 1098979476296319140) (lf 8264952078723155656732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248285167640) (lf 1044933529370951694) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 7852433461) (lf 8707854071681992327180) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 1116999920575774750) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 1080969474959999016) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 1112511167039520838) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180221) (lf 8781541969884674048014) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100797081) (lf 1144021520219095098) (lf 15100797081) (lf 15100797081)) (node (lf 12027736546106338197510) (lf 1117024661063794740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 8560027915313891016712) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224686273) (lf 1071946878649974820) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165199) (lf 1080990369707769956) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1153030364848504874) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 936852081955340348) (lf 1138821)) (node (lf 4093992973) (lf 7822203197156533583896) (lf 4093992973) (lf 4093992973)) (node (lf 14430150867) (lf 1112510063367127048) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206980094170578948) (lf 954870333587488792) (lf 8560289163674697580624) (lf 1206980094170578948)) (node (lf 3825639449) (lf 1117002669220626460) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 1071955128611618852) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 131954482937896) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 1080987067146305576) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 17248821471) (lf 5682227753418909384712) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634747966) (lf 9445795893325266255886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 123158725681248) (lf 1351717) (lf 1351717)) (node (lf 127557309112456) (lf 9150593972437638709312) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 8781496930589865377800) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227913) (lf 8560181053094384680996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3162463) (lf 8560280145480326545468) (lf 872488965)) (node (lf 61026049810447) (lf 9150539907251877609496) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283858) (lf 98415686483980) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011597586640) (lf 8191201122429109239820) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1712271) (lf 878307490923020316) (lf 1712271) (lf 1712271)) (node (lf 16711622825) (lf 9150611967044938924060) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 122052099334186) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833435) (lf 990869989521440782) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 1116988374428614702) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 1008916279371497518) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483077) (lf 6936615357632695353352) (lf 64328477483077) (lf 64328477483077)) (node (lf 70927023841401) (lf 8117414153830718210074) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1026913085091496068) (lf 1117009268907638868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1925315) (lf 131956429357152) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 8191291192222633558024) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 9445732855025110859812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1044956066809086020) (lf 1543626759)) (node (lf 417811) (lf 1080956280014962716) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 1071955127001006092) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 8560181039900245147660) (lf 1859795) (lf 1859795))) (node (node (lf 5704491033) (lf 1144021518205829148) (lf 5704491033) (lf 5704491033)) (node (lf 1126004372998078618) (lf 7822203205952626606120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 135804584968260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889361469) (lf 936826793187901454) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14966579351) (lf 1135014320561684532) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 9445723842328297963546) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 9445804897225986129928) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178801) (lf 120952453627946) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 8191345269503022563398) (lf 9740061028098481635332)) (node (lf 1564857) (lf 7084387479601361141788) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 98416625795098) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 8707863078881247084556) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 783718703467708456) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 963880282695057448) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 990906279244038224) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 8560226076996030562318) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286297) (lf 1008911878976176192) (lf 1286297) (lf 1286297)) (node (lf 127008023109831) (lf 1080969476167958586) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 846751500763217928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 7674692301558441803812) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1044936279962468516) (lf 138554572365948) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125265038) (lf 1135043461646352504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503516619794991923246) (lf 693631312992616460) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3547567) (lf 1062963868517138474) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1062952873400762428) (lf 1138823)) (node (lf 892965) (lf 900825488791437336) (lf 892965) (lf 892965)) (node (lf 14430134419) (lf 1071931485487259656) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 891789696731267084) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593097067773902854) (lf 1026927927625547800) (lf 9445795929609149972560) (lf 9961593097067773902854)) (node (lf 8120705081) (lf 1080980469271134236) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 103366105989162) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 7305649321597894688782) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537051025421) (lf 1144021519011135528) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 1080989266169593896) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 630578719186059272) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887647) (lf 7305649328194964455450) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894308389) (lf 136352865214584) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 1135039060378615872) (lf 876635) (lf 876635)) (node (lf 132506789388457) (lf 990866690986770440) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195149) (lf 8191291207615796346916) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3514795) (lf 999907975236206660) (lf 106501)) (node (lf 130854635823270) (lf 9150593950447406153752) (lf 130854635823270) (lf 130854635823270)) (node (lf 16376365269) (lf 936847138179645452) (lf 16376365269) (lf 16376365269)) (node (lf 2023669) (lf 9445579719443640451084) (lf 2023669) (lf 2023669))) (node (node (lf 1712265) (lf 954870333855924252) (lf 1712265) (lf 1712265)) (node (lf 33539064422427) (lf 1135039057962696732) (lf 33539064422427) (lf 33539064422427)) (node (lf 9298167940976811278492) (lf 130853897093162) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 1071934784022069262) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832607389) (lf 1144021519413788718) (lf 14832607389) (lf 14832607389)) (node (lf 9371810785588751483038) (lf 8265096203806836424750) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307766132963) (lf 8190993954647226564616) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 990876586591420442) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3154452519) (lf 1026938375871692886) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478226382986) (lf 1035953272043389028) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449960491) (lf 9445669789237164769288) (lf 7449960491) (lf 7449960491)) (node (lf 3326235) (lf 9445804912619148918820) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10134560903) (lf 3391859) (lf 1044957166320730180) (lf 10134560903)) (node (lf 1466515) (lf 900815593455075356) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 78068748468238) (lf 6510272537) (lf 6510272537)) (node (lf 8389599349) (lf 8117504218126684389388) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182981059645284696068) (lf 864777999202385950) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 35738222026781) (lf 9297942731852075089960) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 135805524607044) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658288700) (lf 1062927584633323534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 954865384912748602) (lf 122606218076303) (lf 122606218076303)) (node (lf 1859779) (lf 8265006135112823734324) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 9445426594857286320136) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 846766893926006820) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 31338833158153) (lf 1144037463741677664) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989263) (lf 9150593984532266614870) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091597) (lf 6936615359831718608908) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473717) (lf 130849266237482) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490135177) (lf 3383707) (lf 8560289158177139441734) (lf 13490135177)) (node (lf 1564851) (lf 9297996768450533867548) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 936847139119169562) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 8781695091172493295628) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640520) (lf 864783496760524840) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557187741) (lf 131954818482216) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 1062963873282097232) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527069) (lf 8191345238716696985614) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075613) (lf 131954281373760) (lf 15101075613) (lf 15101075613)) (node (lf 8486430125394151096454) (lf 1080987068354265146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 999873890375516168) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 8781496945983028166692) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3959808043) (lf 1135043454868357240) (lf 3959808043) (lf 3959808043)) (node (lf 22549241934) (lf 1112466082901360648) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735783) (lf 8191048000041778364428) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260741) (lf 1044956066809085994) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 1062971565098647594) (lf 548869)) (node (lf 352293) (lf 1144052856904466556) (lf 352293) (lf 352293)) (node (lf 132506252353737) (lf 74770213584904) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 738667309266403340) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122891) (lf 702645114081869848) (lf 9445795924111591833670) (lf 122891)) (node (lf 2023615) (lf 1080969474154692636) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 135800692441124) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 6051225688587089690638) (lf 1040503) (lf 1040503))) (node (node (lf 102814874558611) (lf 954870334661230632) (lf 102814874558611) (lf 102814874558611)) (node (lf 139101174472885) (lf 8265096200508301541416) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 1112516666074136668) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 8560289127390813863950) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880251736216) (lf 1135012668542779456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 128106595147913) (lf 131954818678848) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404901) (lf 846751501300236296) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227907) (lf 1044925280483311652) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3211609) (lf 8560181066288524214332) (lf 1335435)) (node (lf 7315365901) (lf 1008916277895102488) (lf 7315365901) (lf 7315365901)) (node (lf 51132995625029) (lf 806229005090111500) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 1062926485121482764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745353871) (lf 1135014318682636312) (lf 9445732885811436437596) (lf 11745353871)) (node (lf 12416622761) (lf 8412724189696705167388) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 135802974158890) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445854497302812360888) (lf 8707601871202370748430) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6241624093) (lf 109964250431534) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8559919828922833928200) (lf 15772475619) (lf 15772475619)) (node (lf 140203773386943) (lf 936833390257455130) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1008922877850550356) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925325) (lf 1008922878186094676) (lf 1925325) (lf 1925325)) (node (lf 136905372803241) (lf 1152996279988027400) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211535) (lf 8191345250811324891172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 990906273405468740) (lf 9463472261)) (node (lf 532527) (lf 9371657643955939688476) (lf 532527) (lf 532527)) (node (lf 118211661586583) (lf 1112511163147206668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 1044912086343778316) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1026927927893983260) (lf 10403111059) (lf 10403111059)) (node (lf 138001528627387) (lf 1080956280149180446) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 990895284127760444) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 8117414147233648443406) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399830) (lf 963877534721294388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559295) (lf 9298167915131978907694) (lf 17248559295) (lf 17248559295)) (node (lf 134705812644005) (lf 6051225685288554807304) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926620958785) (lf 8560181047596826542106) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11342766215) (lf 1144031966183538774) (lf 11342766215) (lf 11342766215)) (node (lf 14832738445) (lf 136355549610104) (lf 14832738445) (lf 14832738445)) (node (lf 16040943843) (lf 9445723832432693313544) (lf 16040943843) (lf 16040943843)) (node (lf 3490079) (lf 999902477677985834) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 1071984262045827140) (lf 13355835527)) (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967193) (lf 936826793187762190) (lf 8120967193) (lf 8120967193)) (node (lf 8389566517) (lf 9445669791436188024844) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 1008913529518686238) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 8264979106917989695528) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579551) (lf 936857586157355078) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 8191246159524894654478) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12953313437) (lf 131954483085370) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 1080980470881746996) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751841) (lf 999889283538305060) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 128104447402149) (lf 1144039662764933220) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448463) (lf 9298276029010826690656) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399416012) (lf 8190993956846249820172) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3473719) (lf 1044943972181000234) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 1071986461069115434) (lf 548871)) (node (lf 4093992997) (lf 1080949682676662296) (lf 4093992997) (lf 4093992997)) (node (lf 8855446076609906966728) (lf 891811141637423112) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 8191093036038052151308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1171595) (lf 878304192119652376) (lf 8707854109065387671632) (lf 1171595)) (node (lf 9076653869361316282518) (lf 1008916278163537948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 1044933530847346724) (lf 51133398294557) (lf 51133398294557)) (node (lf 2089207) (lf 8117261024846317568014) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539944263818) (lf 1026927928699289640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1135012671898730676) (lf 9150548923247225389096) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321437) (lf 1112519965414375528) (lf 15101321437) (lf 15101321437)) (node (lf 9445872510601273245884) (lf 8707908115977032499214) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11208532131) (lf 116561655914580) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 8265096213702441074752) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803303) (lf 8191201120230085984264) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3244381) (lf 8707800054874742849596) (lf 1597603)) (node (lf 3154436111) (lf 7896161310237346398232) (lf 3154436111) (lf 3154436111)) (node (lf 7852433477) (lf 135799081615372) (lf 7852433477) (lf 7852433477)) (node (lf 1085498367919587536) (lf 7305757406889440149516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026924173) (lf 878300893853155356) (lf 8781713150650979549278) (lf 14026924173)) (node (lf 12953526425) (lf 9371954881531346681884) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 135803645329450) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 78069889318926) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 131953073414190) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 8265006131814288850990) (lf 17114341567) (lf 17114341567)) (node (lf 57731139264581) (lf 5682236760618164142088) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445881518900173848766) (lf 1153006175592464410) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229436549) (lf 131955623551060) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925327) (lf 1008923977697722454) (lf 1925327) (lf 1925327)) (node (lf 9150666052579048063144) (lf 8781541966586139164680) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178773) (lf 9445723847825856102436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3309933) (lf 1071971067906097220) (lf 1105927)) (node (lf 434227) (lf 8264898035527627112476) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1112516660705427468) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 7674737324360576057356) (lf 2056419) (lf 2056419))) (node (node (lf 5704458259) (lf 1116999920441557020) (lf 5704458259) (lf 5704458259)) (node (lf 1126004373065261234) (lf 1080969474288910366) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 114361222430788) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 8781496933888400261134) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12819095707) (lf 1035935128759353396) (lf 12819095707) (lf 12819095707)) (node (lf 17248559289) (lf 1135039059170656302) (lf 17248559289) (lf 17248559289)) (node (lf 1099005867797004452) (lf 7305604282303086018568) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 14167680481138641207360) (lf 8707800036183045177370) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 15503581351) (lf 131956428505155) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 8265105231896812109908) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478821) (lf 9445732839631948070920) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522857) (lf 1153024867290284074) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3187075) (lf 8117504250012521594950) (lf 1122313)) (node (lf 1098981675319574692) (lf 9150395794262824747036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956256280) (lf 1062947927880466446) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980582645) (lf 8781641047976964751372) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 1134993976845107230) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 9150449844055423057960) (lf 4362575901) (lf 4362575901)) (node (lf 9371954918371161129118) (lf 1044943977214443590) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067049149) (lf 9445624756539425865742) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1581215) (lf 109964250579008) (lf 1581215) (lf 1581215)) (node (lf 118211393167559) (lf 1135039059573309492) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 8707601867903835865096) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224555201) (lf 1153011673150603300) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447385737) (lf 1144040762276560998) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040845519) (lf 1117024664285020260) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 9445372553860781031436) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506491) (lf 990906273405468714) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 990895278289092668) (lf 1204357)) (node (lf 7315218445) (lf 7084360455804573614104) (lf 7315218445) (lf 7315218445)) (node (lf 14698586323) (lf 1044933528968298504) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 9445471633052583362572) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537246853) (lf 963877532842246168) (lf 8707863116264642429008) (lf 10537246853)) (node (lf 8120639541) (lf 1135017067730141212) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 1153019921904435236) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034805) (lf 738668407033200654) (lf 8658034805) (lf 8658034805))) (node (node (lf 1946378253) (lf 1116985075893731368) (lf 1946378253) (lf 1946378253)) (node (lf 1135012671898681500) (lf 9150593959243499175976) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 141302345474257) (lf 6051162634893771505672) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634616894) (lf 9445804900524521013262) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528088969251) (lf 125357748936804) (lf 55528088969251) (lf 55528088969251)) (node (lf 647235) (lf 9298167925027583557696) (lf 647235) (lf 647235)) (node (lf 128108608430249) (lf 9445579717244617195528) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260681) (lf 8781541981979301953572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73733) (lf 3277151) (lf 8707863105269526151228) (lf 73733)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 14765695186) (lf 135799081828364) (lf 14765695186) (lf 14765695186)) (node (lf 1007733) (lf 8560136003903971360780) (lf 1007733) (lf 1007733))) (node (node (lf 1155209) (lf 109961632899100) (lf 1155209) (lf 1155209)) (node (lf 16711622809) (lf 1080990364875931676) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 127555362160682) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 999877188910399502) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 131954818531374) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 639585918440816648) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841377) (lf 8560136011600552755226) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 1117015866312949856) (lf 1925339) (lf 1925339)) (node (lf 7315742763) (lf 8560226073697495678984) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 8707908128071660404772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 1062970465587003460) (lf 2617368583)) (node (lf 1482931) (lf 9150341751067296202780) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 1153019920293822476) (lf 8120885333) (lf 8120885333)) (node (lf 1859763) (lf 8707754992490189996044) (lf 1859763) (lf 1859763))) (node (node (lf 5704687641) (lf 878294296917508126) (lf 5704687641) (lf 5704687641)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 127555362160708) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68726792364093) (lf 990869989521653774) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12819095695) (lf 1144021519816441908) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 1080966177230372916) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 8559982879317617229832) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 8781650062872800903194) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2751782921) (lf 1135030260728823904) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1117024663211278420) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 5682236762817187397644) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309873) (lf 122052099473450) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972293469052932) (lf 3416479) (lf 8560280150977884684358) (lf 1188972293469052932)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 846775146571595802) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 8781650055176219508748) (lf 16980549861) (lf 16980549861))) (node (node (lf 204809) (lf 878297596123529256) (lf 204809) (lf 204809)) (node (lf 8389107765) (lf 1008916278968844328) (lf 8389107765) (lf 8389107765)) (node (lf 6510338141) (lf 999913478498795600) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653533) (lf 8707800029585975410702) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100780697) (lf 1008913531800387648) (lf 15100780697) (lf 15100780697)) (node (lf 127008023044231) (lf 9298023806540972556346) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 74771354435592) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 8117414159328276348964) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1044928033423917192) (lf 138554572824700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 1144050660901109880) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 7305604284502109274124) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178821) (lf 1071971067906097194) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1071960072789721148) (lf 1204359)) (node (lf 499725) (lf 7822284261949826400280) (lf 499725) (lf 499725)) (node (lf 14698569875) (lf 1071955126732570632) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107217) (lf 936825693676060684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593105863866925062) (lf 1035935126880305176) (lf 9445804936808404729936) (lf 9961593105863866925062)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 135802302988330) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283625) (lf 7674584203072756809742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 810743599766863918) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 1080990365681238056) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 7305541231908302716936) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887615) (lf 7674584209669826576410) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6778429477) (lf 138551888470140) (lf 6778429477) (lf 6778429477)) (node (lf 12175328519692063621130) (lf 1144046259633373248) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835899593) (lf 999873890375729160) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 8560226089090658467876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 1044943972181000260) (lf 4630618117)) (node (lf 130853629116558) (lf 9371954879332323426328) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 1112503466565697548) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 891789696731480076) (lf 2056437) (lf 2056437))) (node (node (lf 114358739894408) (lf 963856091493089308) (lf 114358739894408) (lf 114358739894408)) (node (lf 67624059232283) (lf 1144046257217454108) (lf 67624059232283) (lf 67624059232283)) (node (lf 9298154428528259072156) (lf 140754065293354) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 1152999578522697742) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 878304193998700596) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1080980470479093806) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 8559928836122088685576) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023611969) (lf 1044919782925172762) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 1035945575126450262) (lf 6912548903) (lf 6912548903)) (node (lf 14832771277) (lf 131956697792612) (lf 14832771277) (lf 14832771277)) (node (lf 109412288176133265261609002) (lf 8191345235418162102280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391773) (lf 103358656905258) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3424627) (lf 1062971565098647620) (lf 11208302727)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 98415820488718) (lf 8120885273) (lf 8120885273)) (node (lf 8121131109) (lf 8191291194421656813580) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981059645553131524) (lf 878307491057238046) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 68723839311931) (lf 9371729708147047514152) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862863) (lf 130849266237491) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852675792889672121417788) (lf 1071934784022282254) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218043535) (lf 954870335869190202) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459221260487139394) (lf 1080969475765305396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608643271) (lf 738665108498317320) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 90164517224484) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112224777) (lf 1035953271707844708) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731087) (lf 9150621011627589025888) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590605) (lf 639588117464072204) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522869) (lf 140746078847018) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490266249) (lf 3408255) (lf 8707863110767084290118) (lf 13490266249)) (node (lf 1466535) (lf 9371783744745506291740) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 1153057304628690970) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 9445777877827245113356) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673631771) (lf 878307491728326696) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 1117002670025932840) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 1071971067906097203) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527037) (lf 8560280120191559106574) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1581209) (lf 131954280783936) (lf 1581209) (lf 1581209)) (node (lf 8486466154191170060422) (lf 9298167921729048674362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1044909887320309768) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 891802890871013412) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 3959775267) (lf 1135043458626453624) (lf 3959775267) (lf 3959775267)) (node (lf 184724396580942) (lf 806222407751811080) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192058031) (lf 8559982881516640485388) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293509) (lf 1062970465587003434) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p39412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c27951ab874a0e848cec6930d1e13a28cdc27f0cae15ba2c0c58106c5465e2ee83168deb142428186f52336416c83683c704463932350c6a10cb5465601a80728deb465437a919b07a6465c76e82271d81465e8d59195a32a0f441e984f5074a0e848cb83c71bbe46b47255197a32a0f4c27a83a50742465c8d6919ca3631c7427746f5a32a466c1e883d309ea140c8d58edf2362088c78046e98dd21bd432d51b1874a0e8438e84e90df60d3409e877b22e212ea8d7c23b0c3146ae27a9195074a0e848d591ad8e3a056427751aba3360f44111906a868f0d1c1a7828ea3530e8c1d491a784ba096c01851a582a643028d1c5031cd146568ca83cf2336417c1e391a1844639128cdc3cf0792466c8cfd1991c89466e8cd83c507a613d41d383a50742465c30e871d09de1854053919d8a063b5a8cdc3c50a06142482d519984163f5a3ebc8390fad465e1e8850320b146561e7850320a5464e0ac84eaa323209441983fb0732126a84cd191213213f428190a6a133464484984f72131464627f85090a0a422a8c7c025002e0f2404c513786b2431c147837d06fe070c1d883e900621074226415382a6055c147484f837e42ca278c839109d13b627883ad09d9448e1d783b709d517ee30085fb07794466075844c940b1a3c19a91228e5b1a3c39649fd856a07e24c5c257055209aa166c2590599261e4fe8a05130e1cd44c54a058e7a1d0c50249f593ea27c24c1c0710f4b1e94437879091bb2374477c983226e44644e948eb84f209d40b148dd82e22374477874311d5463628784bca3171e74438879300e1206640c839ea3130d5401f83fb06c2461e3fc881ca30b0fec8c1c7a30fe22092166c33305991aa634686a8961b1a34586479590c61e52356c68d0562169435651818d1a1ab28bfc423096d436e34690daa2fb0adc86d517b8b4e45da161c25101fe0b0a8bcc251058521ee43e887a930744dc4c151778d1a0ad4353517588ee051408051738f4e1fe643887f8a2e319cc887516f86aa45a601f916901292c362d58b0ca2db03bc8b5c415089d45a61b091678f461fc44005165900e218c3d447f38fe61fd443c5163866e08ea89ac59d2269164e2c9915ea2c30c0c886515f839215c28aec32b22a5456e29e865aa2431a348905159828a4172890c2b52241455e34685a10d4d45563469120a203094419080ff0d0a0a840709100a2a7071411d51518d1a0ad433785a70d4d453e3288708a29b0ce4309497d939a27c43a3897ca27319dc89c513f855a0cbc1a84b0ba27e2c2a4fcc9cd0e7627e28a1c67b04d944060a3827122021f1289fd13f2285451e0938dfa8fbf0cd48a3478d8f1a1f7a8a5c68f0d721ca28a4c257060e0a9433d826a93eb27d43a1897c8f9b21643e651478122451612c86c505a9450e4c5874713b5450633b870884df095c137513f8e761cf44ba512984b244a289ec6b90e0d44ee12b82a504d544e62ec87068fb71f6c4335137a26e275c3a18974a26f1d043a38986a26b19dc2ec854b2267193c38251318cf61c22897c67b0d721c22896c78d0fe544ae08b8e68a2530ca416651278d1a19c489282770d4d216e346867505561a9a3c7c78f10b618ea892c5250ae11f6e43b87daa2471b1439647e18f1e1f84138484390fa210a2b9c1cf0bfe15ca890c66f0d4d447e329828ea23b19fc136511b81e60a3a862c2592189280612c868f0d8a196a134c25704d109b612b826c93fb27f450087391305431636290c4a2331d144fe42418d721caa11fc23f05060902888d11101b5445e159911581ce03f2889c18f03a544463fe87b590aa1ed2887c41508711c3e23f810c8e171c3c31f870aa21b096435f82d2a2171a4c073841508992c1634686711469245e12c82cc8e1b19e438649059216245c230890495e31a3458245538d22072c294856e8a9b1534320855295df2bc4575873b15dd2fd65cd8bf50e722fda884c67d0a95212e15981f88b031ffc2c087898f12212a3fdc8630ff5441e15681f9220b0a0c1a8510385621ab2880c8690fc90df61ac837c961f1a34586c2b50d592c2e50089d30e7e260a51cca39050a1cba21ec6930bf60ef420d84e30d861134142872c886f10dc321843c947b097407490c694731a3c22686510e5107ee0e4857283ef07dc13b81fa946b0ad43554a31946228d451c845514792c1e15b86ac960b0adc3554a37946e2c3c58b8455161528de51b8b0d08ae2c1a51bc45b08c22c12518ca2f146e115c5184a2f88b6118451750ff8a2613c287ec6710d4943ee07784e706761134328872ca1f30d54298803b06c543de3d090f590aa20c2879c03903be01ca3e9c7890fa543c61e0802f004e0f94877c5c1077943b6240865aa1d71bf432d50e98c3e17042f247d190e21f42873c233013d439624283bca1c718a42f250e1808a437e0ec90dd80a601ca86dc66f0d51027e043809ea1b321dc42e480390de200a86bc2710fb221f43f050d580b2027a865c33b0d72432a869c86f0f49434607c828ea19f21bc3dc50cd8f7621c43d346dd8922199436e50cb8d1e13843aa872ca1930fbc30b50c78d22072414750c5866a0b52861c3350d8a0b42860c3f3015142fe0d281ad006142f6347860b2177073c2ba4bf197e215ec59050b9839215ba85bc1c90b2e0dc42b850b581ce1132859c5210ab1) (ReplayFast.packedGroup 6 0x14dc1b1525d83360d8a718ce3104163f0a92dc79d0129496633c8708a4af200c3c8524b8ff647ba91cd24b01d921a631088690e3a48e292ac71d09d103b6061811b020103a607480ed0061494e869809ca4a3053c08882cf0fea194431f924f887212fa926c67d0875492e3dc922e8f7b15841bc478b8fee11d43e44203807601440458355022a04b4799847501861f9c40c87a70f7a1e2c9148203013d492627b849aa1cb0fbc87252478f061e44039524580c200c2921d21906c549063c8880306d546de1f791b6a47f02b476251ef808648d2817d1ef205d48f602890e6a47748d480a5239876e183a29fc1910a7d48de049806f017d48d62158360a467063c0185231890a21a2917c43306c948b638e877ca457215c2fa522988ea489e0618102a44b155c1b6522390ae202a910c05100e1482e01a8094a3f710c41b051f5807e0d828f0c441216547461f591cb8ac2184a8e4c051013946ee1f5837a8a7f14fc2ae852aa363014404f427187da019c054418d831a09c28d2c6c5066a0b3a8cdc23321a945d60a2885f001602728b7c5b5046617da8b4c43110dd43fe2b0837ca16701641b54a39a1a643541158fc28b030d542c04a2f811e469221ec6010879221632391f4910702148b4487d879a482a43bc3cd07f921d611091fa90e302148f0486f810a45ba434c3ef2361218e1f991d090c30fbc8e5485f811245d2427c689109d2176340843890b30f8c87f48558d1e28e2428c467145d213634490b28ab71a242ad45598d1215621b0c35506c10816045820486cb0d541b2435f86aa0d7a1b1c35506c51a76342869c8e2f1a1c38b47158d0e1c52082c0890209040e044810286d30d5c1b4436d86ae0db241ec579178d040604481008143021c0504263849e098a051c08701450276043809c86d70d5c1b54095810a02523fac25923911fc61f791ba8f9f1fd43e7463b90d218ea3c2c8690f091e2e3f8878a8f7b1fc43de47b78fe21eda3d6c7f10f591f9e43887e6802321c400847cb90e21f2a3e0c83d0f81063642c818c90832164420484990ee217241fc87710e920e643b883e8f7f21dc3df47c390fa1f0a151c839054520d641c888490572154441482990aa20aa3c3c8630f0d205e4318848902b218c414480790c6201a3e4c86f0f911e0e4378782902721bc428481190de20d231dc85f0c75203e430863a8b7f21342df439f902a0e7a3f5c813073d1f9e408839e8fcb205c1cf47c9901e0e7a151c7eb054509c63f382708f0b1f94138418d8f920632008c78500211e2e3c580108f0f1e1c00847838f06004286ac3d9010e43528bec68d22f91ab63b986aca2bf1a448af45938d22164a88cc41d223109063478240a2af0ad48ab45738d2215ca893c589224d44963489124a27f1d8489f470f81221c3a87dc68f21f52c1e3468b06a1fb1a3487e51038d1a440a51ac68d146907ee34881fa821f0244087410b8122042a088c0910221044e048811287030d641c0437986b20de2860c08f218102a604780a88e531a3c39442d584b20b52169c25905a51cc634787308e571a3c395410d81220432210c35b0841026604680988d571a3435546a78d1a1a9a352c68d0d491cbe347872e819b0974066426b84ae09aa2b8c6910ae142ee34890ba8aeb1a442ba456d8d2215b285cc691217115be348856e86ff0d641bf437b86b20dea295c35d0a5542de34990b6a16b1a4c85a444b8d26112a229c69308a51136349844c88a31a4c228464d8c9a466a8a8c76522a12c162d08b04a43f108c25c483790aa20da90ec6990b09486e1aa80f7086201c41b092198ff21e4a90bc3eb0779482623e9208900b11041cf836b102221c4402521587420eb425c48579072215a909c7130bed464e1f884790a1e464a908c05d2421482e042920aa423017c147520f8b6a17da906c3ef08f2143c27550d9806e43623d1c03f0f45482e01a87a28f331fc43cc47a3812a1e8c3f8882507f9436607b80708fc7014c8ca41bb84e218ec86c87e2836707b41474019837600640d9520988f6196a0f8c1f1051d1fa613887f50fd11eee43887baa40f012c0db5205809207bc0dd51fb844647ea901c1e100ed1e76438879ca4030d6c1de51ff8446082c7e551fda02e1b4481051fb841a3862861c259218547e64bb898d0e7626121cbc04307320e5c219849f06c220c641888550ff947de23c84b89ea33d4473481211bf93d4608e81291ea12c9e361872c964b2c9458c873b164d47d632785c90ae21862168c25905a146de8dd91b6a3e7048c0938e5ca3e3105432d51ef841a3f0a8f6c1e121b9217642e863aa3d700840d847c7907a1f1a8f4c42d0935479e416881ca3cb108c25f51e38f261ec643887b0a3c310ac8b7516d8d2645b2311c623081d113e34980ef089d477e06f87b390c61eca3dcc7b910de1fda8eec1c50479476e07b8077806e01da167c259059d4766316840ea3af0adc147518d88f246328ead1d3077945ae349916aa3a717242e3865aa3a305648d851cf802600840da51cd805a0ef28d8c5152361472e39384eea3931afc16751c786ba196a8e2c4fb0939470e1568350a3831fc43d1482d90e220b28dfc693089d46f623c84eea37711e438e850d09dd46e62838402a36f143c1e3813b08f213bc25c84bd0e4646d633c8706a367142420151ad8d26)) (q (ReplayFast.packedGroup 6 0x43da9cdc1251f51135e0a1843f09ad4e6698a83fea72f050c275537388563ea2946d28d1f3e0f0c70883bf254e3ea2946d39726e64a347d450f7824a4da487b849aa72f0f4c75280ad1c224e561058f68a497126c925882ea72710cc9c8c49b271f43d441083fea71b10ac24c538b88e60f3c3f352f581164bd29c4d381103a4e1e3fc91eea51b140c946535fa6be38429c2c3710c31130602c836c897712ec1d284c0a7070cdc11e53818a060fea9bfc71309a91c3e098870ea6fb12140a884ea893f48a406f82e3093d03b623a80eca6f710b492453799062127a269c3dd09a54dde1b0883109354946928810ca6eb01448d882452329462627e9188a51b4a347d49373878e0f14708937184463eda946d28d1f0d4dbe1fd936d903a4dae3ce9369807a4d9e0928094a51b0d5494691ef1c221fec1e1881f07f63e7a1b5c05306d54d96281842b07f64d8e8c38360a6c300fc04a535f842e3da29aec1b1036a166442d535b8e5e1ca413a863f0d5117ae2d58a348bc7178c1d385eaa6b3073c2b75357851215c29aac485021d1aee35d86bd07790c961928714a6a7004c01081b89b170e1c0308d8aa6a30f1c09d84b8a69f1ae43aa8704978b1d4c19c860304812f0639c831f06852ef62fe872e8c7b18f4325843895ff19ec4c54afb977a2bfc57d857915f12ef65e0857f0afa2ef25e0cbc50af62f029a6c81f07f94d2e1e983fd104a027a9a4c5c10bcd4d1e35c872ca68b18a49a1c3c1081d471623991c4a68311e499fc3ef07794cf61e883fca1931c74864533b80a64ce69129337a61a21da99ac33b0e614cce28383f8a2470ebc89184e906761caa872c5c121ca0ef23e6c7cd0fb94c2e23c930aa6630edc2f2532f82624cb623f84b8a6570edc25c53298a1a4952993c82507f547068e09190a64b4c4c1fd53238f2a4362990c05321b149561f79254a4a7494c3c8439f873e4c7e87a8498a63b1a342d752c18bd6179435d92c0a577121495d531ba292006298cc6f70a3612f41db85e08b9719542e540118312004298bd253103520963d68824a62b1f2440d4e31807238c443b93138f322092983d30706d94c4637b84b6a61f1fd4089530d900e207a985c3f109d54c2623a87e6a4d7056493553078af643723ead0d30fa947561ac91d4a60b0fa41be5303847e2cda980c01f010548d601d9234a5ff170430a521b8076486a8fdc03b23f54bde01d92f6a5fb1b342f452ad87ae4ab297dc79900e549869308362a5ef4bdc87052f980b20f6404e52f78f2614e43fc8362a5eb16dc3f352f38e3a183a8eac3eb23a94bc611980a09eeb04447ba810ca537010c94d50e787be439a977c2970d394bb6144823ca5d34ba406d52eb897a12e433c86bb0cb54ba60058070a5cf1b14972c3350e554b8e90c91ee83e30164912880d0f5a466a0f4c1e903e14b861ed87c8a5bf1edc41952dd846e08e4147415f82be058414752db883a46fa96cc03d012949061ea844124814b5e23c84b6a5ab1e4c3ce920aa5a7111421052d188861082967c1a70061018e0318065051d48961eb922491070d5c44152c5804206da91fc447084148ee1ac92cea1ff01ac14750e586ba4a42817c357250140a62e0809121c93dd619987f49c63077c86e4a39a58a0252101c203147240a26c5c3eb21fd080e718923f205e080c71890231eea02dc6c581d925a2014403987930ff248ea51cce31247e40bc1018e31016e362c02890231eea07649688a38a0470f24799c04b013128e679980731472408a799ce31016e362c96880511e661e9403952d1a05e38c41e48203206300cc04c4f3386b240bc71880b71b1601441e4808d202a3ccc81892cf8b82485a8b3d167245d4b3633a92a4a58f110496352cb87ba051405052c98a3612f2963c3d70aae0da2962d16706c54b0e2e292c18b86196a95fc1c5256d4af62f383bd0d9a11c424f426f8cfe09ba95dc15102194ae6061811710bd4ade0d881b50a9209aa060c02b018206c412f80dca56b0db411485550c254ace403882e8b0b1e242c252b188820daa875c3c5077a12f42e290eaa55f482432d85c507794a7630d85c10a8a4a72956c5bd0fcd4aae2968362a55310ac93752a786aa4a328e5c5c120570fac30d91ca9e6711e423f902b1e664a2e1ee928aa54b0aac35452a3805606d2950c2ab04d528e651c8790a53f0db48b290d4a53b14fc948529b8f4e4a663fc91faa52f05340545295890e196a949c521037e15643348839908a20e429d5291878a1784900c6fd0dd64824900865aa51f014c8c5c035024a03dc8c58094a51b0494441c43311054a2e0a2809c8c77434c80a45bf8c7616fa944c6f10cb54a1e1e292858dee178203ac1d901ee01d2941c2a704d54a062188882a4ff1e043bf927d8d721cc293dc165015149e619a86c50e61456e2a1915aa4ef14942b752758a76210440752738456435291ec7510e1140b61d083af0bc93f0e20a844c840738c405b8d8b04063f0a80ac3df2479080e10182071ee93b1629685e484073f0c718902f015a3b140288037027640a41e49015086649bc8168545040640c4938c5c10c361792101c13b20520f7c2de8202a4df0784039926da4320d82935c3f109dd07fe0ff8010a4d31a044c550d181f64342933c44901e549262399248a4cb470404a526386c2498640187f6a4bf) (q (ReplayFast.packedGroup 6 0x1feca62519180764d923dbd1910f321edc97454d7807253560ec9440a9a719cc35254d1a90e1e42a67c6130c220cec2e494cd89c21cb2a65c795103e4e02a64c05325614e3e24d83cf271d531e20191dba626476aa62c81f080547062819369024a10b48e054c383be00e4a2154c18ff247ea996c3c7265952fe1ee809ca5f74bec40054bd80a2486a991c0512646439a43cc41508951f6e23992e08c2f0fa41f7856c895712ac21b46118c2e0ebc30846618cc21f6c43c54bb87920262919c35900d648ca958c3d5256152e609281231b1952de2a583c5087518363978a05065e0c4a303c6070c1a0ef23f9c6b10fe62f02a5ac2f10ba21b6aa59c65f0afe52c614f869ca95f03bc0b154ad82f20c52a55c6730bd50d0e14e865d05be1acc1a187f38fe61b6aa54c5a7161d19863308262a94f0a94a52c67b04d1528e3b482b121b5528609e9490a93f19bc352549d86721cbaa4dc7390e2f1ac438b549986620b52a4bc3310c2952560138015259a2c3c0db48d9828a2362a26c3df2899524e2878186a9231bec25e49f993f227c296ac03500a24b54039548f854e19fc0d5826ca91b14b451c548b8cea0aac3555489855619d4134548787b24ad2a42c72d0c1d520e340913aa9031c0c2f3547f86b20d6ca03547d8ea2436aa3dc67315e151e6390815b09dd20ee3d6883aa8ef207443b547581623b72a39c3410daa1d2aa2fd2731fb550eea1d8e4928be02dc6d15281a5024072a38c13f1e6551be1e880590466027ca36d0d3103621daa30c81b21a65182a35c3d300a207848ca546983ce159488954678e02196a080c3d30a0e4dba062c0c501c20402a2fd43d0176517c8265465a8c650caa2fc0ad1dba0f4c028945f015a3b741e99463a1a64f3aa30c05128bd4c8e99187a8a3930f748e4545fa8663f6aa2ec3b50c31516e9898402a883014ca208876a8b30764a21542f80ce208ca178857073a17caa26d44d013d515e02c9224a3cf479c24e5455876a00c2a29c503085a2e9a929d25300e151467ed8e49042a4072a27c73f171151363d588570bed512e3898be8a8930f841c2944780c20df2a22c5250ad9510e1e9805107fa51069898072a32b0ff498991948fc721dc98987e2a87f08447ed525780a6437492b9224a87b3924a1dc20b1fb54dae9b587a6a8730af40908102a86f031c0a5810ca86b07940c781b0a86708ac04f540b8b7a502aa18c5490a82196aa17c3ed1046206c42b881109aa13440a1843f01520e0411485550bf150b60b880a8a76f13e49db46f587fa1bd4201542b869a18caa14c3d1079e4182998c3a52661509e1ca83e1072150960df85210ab5508e1f980670ace0df2983c03b103a206c40f87f910061e549838362a84305ec81151cd8122122416491cca1670f64859541f87821c0c28c813d0bd212f42a48541241116ee2da85bb24e94f369d993cca83b15141e49270a56b01648698803256a027aa0dc1b500320644133865aa72f00ec1b050b39006434c02c90b3013a10fc9cb541988c64f62a0bc3c5076e175425f436d80a60db290fc115243d50561b085d390621262278c7ff09e2174aa09c641087549962a285e2906712749328832a823032c210540f83b201da417c82f0ff60d7aa06c6f90bc54c4623c850d262143fe03490fea30700f404a918310ed4cb609a932ca8171c4c2f953f982d613aa940c2091fb51006284840097571a645d5521788f20fa42744a17823a45d2504d3f91412035450b5185a30a02525adc35502464a0250bc0d316b5282650b8a08943f0d6490b4a17942e036450f41bb8a4206eaa04c06707da0dea3dec3eb0f79501e07391bea39b4734088540580a20f4c992d32500e1500e00992c4a8030db498683fca7ff00ac0db53fd887e4fee1ec90b2a7f3282453480d715054fde1e983faa39305148e453f583aa01da9f9c7030e02152a9f8c4ad0cf21c129f7c4e106761cba9f6d3ed1d363a942988ea6a7db4fb429b85391e1d4fb676e85331db54c161e3813f01311a168df930508990a8634282a101c21e129f5c44d10a14fa617782f505ca2d4a9f3c05124a601ca566c145057a2b329f2c4fd07f54f8e2b086130476019c2268380a7a3096412b93d0a7c304f418953df8442083410e8f5ca7bb0d8c9edd18707f54f6601d8070a7af0f4c04f53d587a6260e0288983013d4f4e09e86fb09754f4609e834d0df60c429e7c81b07f945d686790d307ba45d29e6c53106c54f2e30e9348a79314f490453c780a2016468f53c5a432437251cc03f14714f0e02c934aa78303ac018455d876e0eb4310855d0c254efe2b38380a77b1a443478618a7771a041364a2b8de619f425d4a25944a2ebc513845b14552ebe22f845d176d28965d78a2508ce2ec29dcc4fd276f0f3c20053b587a60ff29d9d18707f94ec60218360a75f0ff40219362a5df0edc1d2861d0bc121e633092ee8f1b1e3443c4ab78afa2ada9d6c3b7075a4eae348868f0c1d4ea601c93a780a201ca937c06906f92f76028934a97a300ec937406d87660ee4140806d234d2f3e0618a3095a32dec54980ff15a128c6965885fa19a217a428ca3110a22f3c22e845917a92f3e5e8846317b92146232885108be2f3a9d2c58b22494e8e9088082a7432bf45df857f178d4e7e1f28625081d4a369468f8687330e641ff539d885a) (ReplayFast.packedGroup 6 0x464c21f95650f26207441391b327621ff43da821d0076436407b8431001601dc06e846d03c2088414b55c7ab7e57141e883cf1d02571c3fd881f2366572c1068e22ab9705643f895c9841a38aaae3d1fb2b7d3a0601d8e811cea571cad28e6cab8f056401d87f11d0655b6284956cab8b5304adf46a1851e06cc35085aeab874b8471355c188fe50daadfc0b12b7634a22e7c42b0a060d549dc881d0ff2173c1b08003271556f60a6870eab77083468c55b9903e4ee2934d26904d619ec25d55b7a2320e020fac1c503e956d6195835082a7311c6228152ab670cac11e55b188822642ad7c32f0e5d56b621f836aa7cb1fec40f93e4ab57014c90d46c78d8e0b4aad4c37b070215841ca55a78ad60e02949c053079a00ec40e881b103e4c1c3fc88030f2a4e5c1b1836d252601caad2c42b0a0654f2ad1c8772b4320743fc9397103e1e5440d8803079a0dac22c93d8ab3f563c40e959d8ff248d2acdc03b079a4d92accc4650b055306a6083fc801300243ed559783aa5102acac1910a55564e91a8ffea5c3022c97055918aaa0df2a7bd4f723dd563e28184028b9f0e743fc882d06be173c24c558d8e461b2aa81c02b0371033e06787829073148441c8558909f0224a81484990922114427558b83aa06d2ac4c7f9272d561e21b8850ab0b114442852ed850a4bb2063c0c70061560e12b825b036d56061e883cd210955fe0229364aafb21dc8c3d1872a2555ee1c58082aaf307ac0f2828e95af092c1238ad6aaef0f34abad56707f955ce1168b36aae3559c9dc556faace4cf2a84c5bd2a1155b6218953caad700ac0d8416182c255a611c8270aacf2074ab2c7f92761553e1f6954eaac7083470e5561845a17daaafc20d1c3d06ce0f381b2aabb031c08951138ac6444aaadc47f021d53f604494fcaab34bac1de5509845a17d28d3c3c72a11016e047805b0092469a967c1af259d4a8e00b92a2aaaf095c12d81b8aaab08541128f6298ef4fa408b8c76aaa71a3c349815909e555461d283b70bcd553e348869300ce0e02aa6c14d021d552e1e285e3282e17a2925c4332495552620a8434aa8f0f442004daf87a20f346d74dcf89f2141c6e75545879a0f3c6d555438d220e02957c3c5255d55061e285e1076e12da60ec3a1183954fe1eb836aa60f0f340299306aa070f3ca7ec4770f914b8623985bd25c14a5602992249e9711d42398f4a9937095c12c831498bb097412c8110980f326c603820b18b932c633e8438993702d464d8cb129f932d62449294996332c4296803f2a060f14381813d231a543c1e7820b196932c664d8cb1007e540c1e28703027a17a41db9417097a108c27a94fd2a7b53141b0553b879e4d92a9cc3a52a6f0edc2f44cbb903a4eda658cc9b1976178c3818cb0aa6b048c51c55338d3211baa98c67b04d554be1ca837caa5b006c01781b0aa57099400c552987420ebc2f442698cfe09a2a93c12f05a9549631f864f0a9d548e1c08390aa431a4c077828eaa3f1be49a3531d8d224c72a8ec3c50e0604f48c648139026206a909c3db24252fce2ab871317e5546e33b854ea76310c49d85519807e541c43b551786c654568c393b68fe71ce43f95239808648e2306d14b0c1952d633194b486871d0c1a1540b87b6502a98cc3c526314ab604592ac90d30f44999466187de21a214bc2970cc150e623a9438a92b43f4a4a54798a2a51e28f0c3d923c101b613f806caa27011492f54ff8072497a933c06924cd48be021922ea86b0124a1a549b863e526a260c3d9098150962bd9424a77f0fac9df53d38a364f4a918c151246148a608d9228909f15ec42754f587e2058419c80a8a8e30f1ca3854a7860e529a9ddc76722f9479615493baa2af039c8b5453f8b8e14fa88cc693223132a63389156983b0ebc2f34c07a3ca326c01f83552a060f143818c0700a253d460e85c1269217a430f852d1951301e1058c06a3cb479429694ff1953082c01f95131951479664d95030e060f142f4820b0b8230741db8c9b2a061c0c1e291e529ff0fdca7f51e599524cf440e879d0ff24d848fa811523c9544e1e9950eaa2314b4a7c550faa0e0ff2a40c3c52901326e10f8c9aaa1b09ac00c550b86b20ef2a84c47f143d541e8c38362aa0b14b42f45503997632c61058cb0aa0311fc09884bc9937082c64d518988624622a7fc0bd29fb082c65454fb8656090aa78c70329e153e61b194f7a30e4cf2a7ac08704aa094ca7a47878f0e1ea2a7ac7870f52439a90fc67f0a9545368a6860ea3bf13d41fd5167807e33fe1e99364997700fc12a824f26d210cc67f4c53807e459c9b44c1d983a314c1058cba99ff04948ef879e99bf47d490f9360983b337c01b8c1c99bf337c0288c1d816e307266fc0bb19fe337c1aa83d3010e095412987870f5250cc65d53d980a64f62a79c3cd06d953c623f8137097d53be09782c5029e042aa76c151090a04bc08654eb8a8a06d27e7c2b70d5138f640e94e69b2f365c7e78e3ca9d350dc14754e787a64e02768c03f26c9365e76880b71b2d539606194e3846628c2810c3e907793b46a7190211da1538e7e780ad1c794086a5e9020a49310ac92454e18fee2004869879926e94aa601d92a8a9bf12941de4fcf84163f3aa6ec3bd238f0d6c8e3462387ca188aa6dc1e125f643e2a60d4c11039536606c8a18a98b)))) (q (q (ReplayFast.packedGroup 6 0x30bab4ec21b04163202b4dc20d185d5a66628820b19715a5e2b88618993b09fc13e865905023272979c051286532762b092f327c530c6618820b043e3272618c27f04fa09cc1408c2f041230c2902c54524095a5601d9440ad2751046525691806e5a3e0f09440ad1b303c0ec8c88ad1708ac9e1568985da0b7c5ab5687811a011c9225685878a48eab41c03d2309491612d825d06b24912544ca8905c629d2b40c47f18b959fe09f8703193559f61e292c10dfa178a957c543255d59ee0ef80768d471e043be86a30e420a3a293c5270add59e619d8270a4c349841b553dd8a5a4f729e4c543279120ae4158820acd713e4b354cbba71632ea934c2a924d159de40e881f0f3a1fe43ca920b272e03549ec500b878a402ab3ac05321b24c4c99e5673a5c2386ab38c2d5062559be9619644a6f74dec3d055b98b7a386aa25c69928954b1e96388072b7159b6b368225042a3d7ab36cf7104223efa40bc817103d4dee87a937aacd711cc9bb4c2f985e30b4147551b86ba0e8c1da85e72a361792b34c3d1079e39dab33c26d0619599608b8f349f933f247b482151ef5453e321914eacc7559c6cb554b807e1e743fc809506c60d8408a954aa8cf044c086812f059d402e381900a951b2a3454a845b151d1bbe3779466acc32a145568739155d447e323911eacbf2f1c5e1857d15f9597609181171a95596e33e84350caa153aa99c5052a65584e00c92a32c253f2610882251f9159661b183612a9714b4211954aaaab55541015657879a0feab2ac0cb0871594e07b8431144503d607a8215044a3a5aaa0c6f70a365502a85c02b021952361e285e32aa2523425e44278cd2109c2dc409d80a21fdc40087fb21a61e6440f809ca84f509ca858390ac170bb45354dcf87c6142cb054dbf9b9e36fc2808dc698cb318c632865aaca31784b27c3b7097d59361e88f0aac971b54250548d822a52328fbc50b23ed592624084f2ac8f486491a54c5870e0dea8ecd4c506c503d674c82111d59027691083d327ee027407a84f523b1591638183c50bd1590e22284eaac83434c8d8537f87be11dc0a2937eac7f1c0caa5522ba4561ffab1ec32f0c2958ee22a93faa56b0f641f792b4ac730b54187563784ae096c0d85635a54e3e6a050c3df014158ce9538d7aac630444b17c0cb0cb557ae86d86a90ce612fa889c2572bd501960329112ac5b1d9c966562b8ac218443ae85aea5334a641fe5629825204747a45307a60e21daab3d5672a8d0fe628083f8a4df112c07947bd8ac21ef4937860f229a1134328872ca2870c4c8a1830cac4f0f743e4562590b606dab11c67f13155886030837e8f171e2c8f74c179832305c147561fa1fe11241c0561d8a0e573ab0dc519077e12f2b0cc1230405494e0289252ac2f11cc24c5299a5322072b0ac1171d19584e1818110a6eb1e4c3d39374ac2346543d3560f84ae0964186560d87a64ed441280a0ac1711e48595609a59a06da5c4c7351711581eab393b4ac0b0dc442855f38d1a1a3c3bf55f18e221df2af4c80323c156a665a8112ab27108c9b1d36307f956063d4880723c153e63fa91a50ef94b5e9538feea4b710ac7f751d98286061a8cac79d0ff2337a8c4c27701f942161df8517273d17ce34386890be5402e23f8137097928a62198dc48fc70efc28b91d88d43553c67541fb877e142c96b40c1802e03020b0c04f06f9002e005822302c257d400541618016088c00595e303f6002c10f820b0446058451480b12bda1a8403395f3007e1e743fc809523ea0454ac9842302b20fc423c850f097613bca7a824127a63f2a350d58107fa56847f44161844602c40b0820b200e0f3c8c44161807e56941f981590fc609c4033954f02c208dcad4820b19721a847ff41fb8016088c92d81fb1453559caf441fb8016082c805800b24b602c4af6839502b20fc431781e115fa07ec033827106f60df40e290b9109627f43208a29178e443c2328ba883f72bf401f94410162560484281fb232a53e45e1804f107a575c0e289fca4b7002c111800b2c0a00fc058820b2016360480381e127722074af8925aac0b002c058839502b202c41f9803f2b4a1f8c033827106fa182c1058fff2c07143c8de47e38bda57b43f195e4ac0304c4aad55ff869a04bc0c342ff86520bfc3fa55fd826211fcaa640cf819e01c2a7ec3d529f957ee0f09256abf308347f855f786ba064401841e9991632340f44ab38afe2acaafac20b1fe9574e33b8550a5270f44ae947e3aa3221dc3f1819b252516ee09e84ba8b7316e42dd55f3903a4cf480755f1903a207c3fc879523ea57be06a8076abdb082c6c055eb854a0a3aaf4d33d07fa0f3c85755e783de16c2af2c20b1fd1578e10d95e184163daa91cc4752471002e056800aabbf1fdc9d855dd81ee046c06d55db8a1e11e443046a18ac214fc28784790892110c27787230c06196c2a386a08017002caecd55f1cc5575e1f8815901514f1601d90f903c24f12aeac6030c1616baae9c5b50be9002e056800aaba30f449b255cfa3de20c4ae555cd90364edaae5c4750866046c24d55c7a37e13ca98ac08908ee16f498a93b8ab8b4ee498692b0ab7f1a4c34784ecaacb155c4f44e818fce214a236d5a51cdd002eadf803b2b8a0f441e78e810016569406ec20d1c41002eadf95c507a20f3c74095c71cee) (q (ReplayFast.packedGroup 6 0x3e56a1d821d1c0d027604e8f9f272a565a076c14501da433497c4f87a6d204949bd4f7b80a653247b4c80d0f324362790c47309fa4e72752c7032cb102767c3809d2ae23ec2708c4fd07f64c348f04d6d8dee4b22648c4f908e64e3a04ecf69013a08347db4c8f801602fa04ecc8f013a02d4752409d991e027405e8d6c813b02743cd90d31f2a0144a5f4c8f9f3e02743ce881d1f2a0ff2494c48501220d64810409d92523ea404e93691c21027604e80b7006e35b2494c09d00664a3401e8e110276026204ed28d1922323c04e8fa908f23c84708808d015a04ec05b850f231a3a946b684b90dd61bf421191c712523ee480a87a70ff24e5c7c34f21813a3ea404a8115251a048c8c687031ef502767e4809d26ce384204ecf9f091a02b405b8ea51ada57bc790943902723e1c9b993972b9e0274283834d1f7550e6af780b71ada02b47528f7b1e4201447ca80c31ed250cc8669438abdf12140a8812d231e04323dbc42d0f6d3f267e49597817638429cdd0d321cd3f2604a811527364a3423c850b097a1c0c7e44c77807e0d5404284750f921e6c63b463b8c761e6aa88c1510e1d52fea198f68a45b145491654658fee47ba9b8c45706d54d7e37c93ca9f2b5194708928d26be3a941e98f9f07ba3ec41ef8fb91f2a0f2c289840f0c3e4dc2a32d35f1d4a0f4c05d8f9e9f2b4d7c75283d91f2a0f4c7cf83851ada52f47c3535fa8ca3edc056935ea8cb02d47cf9465015a3842a32c08f251a0f341e783d11f2a3ec47dc8359125247047d453e987a24e02099c1331e654c461e293108a53072c2948570a6771dcc2cc86a68f9b098c3e681e2a66f166487e48498d12148442453158cb2191421a52c5886210b480b5189957e2aec39d8aa894eb4fa453a8a6705b629a253ac2eb05c229d2536d18914d94956719811b1be5462617082f514ed45b62e1852aa0570a248c44d0b88f249548b687f099df439c4128402998b0124962808289bf137c26d83bc993b01240da82a72af248440634c89878a1bdc9e54c77823e0252639c41d01d60332636c051297d31162e08fdc98374cdca79415382a6306c6228c3518da02dc6054c6d80de328404b8c63840e321204bc27f04e6304c04b854503f1316e09c9022988b054c613c20b19413026022953a812f096c12b9023012e06e2494c5c12681098638185ba82a724a460d826104fe09cc2bb81f902a6304c02180ad184e081c60494c318bd309e6028c5b183f0784a214c1384b6095cb5141538086304c60f8c5517f64cec0f08c392886054c6114c1f9826010c13f82730aee07e412b969d04160064a888cbc9827304c618820b2d4a4a9c6594c13808609fc139857703f2191432c8bfb03c2510c6118c312d4a5a9c620843b184e10ccae785071612187462b42619252098460f8929183609846098043015a318c6228c6d0a8a4f92622c27f04fa08f41aa827304b60a0412b8c5517f6312c6178c3907a24cf42a2808b045a16f4a20881d1046206c3f381d510ae200c0db85f72a7e004c26595d7188931b6021969298c7010cb4e96aa9827304c0568c1f98c655bc60f4c63aade31cc6078cbc9827054c6098c5517f6308c610d33d104a4052609c04317fe304c610820b1979308612b933d103a207cb4e879d0ff21e542a2809506c200640ea95ee97ff082c6044153808609fc13e806707da08f493d82712bae05bc0a6815317fe1e7440e83fd267a0f3c6854bff84b2095c04a830d18ed054e0a6835504fe09f4139828118aa59a46178153262a309a130c9290086306c32282730cb20a0464e826117fe3084625861b086210e407e80f7146530862e0827f04fa02b411d902b182732dc6368c0f87a60144a324bff8b8209fc13e82730502305c5fd861b23a202b411d42619252306c64e825904ae565cb558261027259fc18a830d015a1be40b796a917fe568c6098c212c3a30025ffcc0f2d1a510c63142619252306c64e95972d5609cc13f81f304ae2ffc6778c892d1a331430d826115c52ffe49483cd07fa206c86995a3181249cc0568bfead572fec61c94d51855565e4948c1b193a095cb558545283a00645fd959718715aae13f827304b6095c0fc8c4b2d47012c0d84c9d807e5a7464e93e50a8a5a4e12b801903aa082cb498c08993b5a7401f85c10c8a196412b83eb27ca151430d8561193a4d4c00c837d07022c3488b843108722f5c51984672a794f961058cb6925324a4024969d27c95a7e0989680a7cb02dcb5153878b820f149a04c75a7ca4ec2494cc1b016e24a463a80b12d3a308a63ac0b7270e31d4618820b2d4e317a63ac25b04ae30c410596a5037231d4659852d023e28e29c3c0b1184524a660d80b704fe09f41398281270e24a4b55969f18555aaeb4e892987a602dc322825b0cb2095cb5281b9087614b4b56827f013609f411d8273050230bcb558c41045649142198928ad5b00fca8756ab84fe09f41398281185e5a2c61c5387816e30c2637d3870f4d306e63796ab183531be6379698ad53096412e812d0215481e23183fa98df336c01d83f704b6095c0058c6f07a60144b54809f0f4e1ea43fc879506c64e9c29681d503b2481c64956ab816e5a62b54c22b197100460618010ad4f096412e814d025e042ab52c25904ae1c0c09e8314ad4730acb50c27f04fa09cc140969f840e) (ReplayFast.packedGroup 6 0x2b7ab79c1e52cc93d4e7a981251c021a646ff56f18236045c73856ef807e5692a9bce0d28bb081c7104ab587520eec2f44ab187460ed42f44717aa525b9ca9b84ee83870ea41d181c285870c84161432789920c9c38b4a7f949a091452e4a53916e22e40184a5194a229fc55a4a51956229442bc8a52956315f42bf8ab0957b0eaca2e4a798a8a16ba14fcabd05ce29e20f1c29f037a078a561c7410e6e2b0ab76cd930412389a550c5770ae22bea548caa115212efe5558aa70afe293a41ec83d177d5bae1e485e0975b2eb4249849717712eb65d3849517595ba60c8865a9ea73d4c34c8f54adcf0e841d284ee9ea33d446c756e59b2e363c2808202a2270cac0e69112adbf5b7c4664ac58e762b12b71caab155a1cd455755a780d60facad356e18e822af2b6fc8bb08c2230ab6ec8bb119a115c45f56db9bfe38dc0908e6aaccb063c0da550d87460ecc25c52558cea5434a444aa5954a49540929664a4ab2a9492a56d9823a04a47a9564fa02e04947165147874e593a5f8c68d0d1e1dda2d8c5450b612fbe5f791fd1b252fbe36a86d320ad2f0e5458a9709222a3a58fd2330add2ade55d8ab714a92ae6347832f222520f641e8bc2948f291c4f94aa5824604648a34aa1949a15fc54a4a7f957215ec52b4a7b94ee29ec39d8a7e948f15fc48a4a45963e2fc45f74a4386520b3a263ca43098e2a842678aae898f13242638aa49487291452184c5148d5146a288221044638b20e3c21f044239d20e1c1c703854e0e0e29382abbb00dc21695dca5b3045496c56d790ee4c349fd5187a30e4ee2b6ac47309f25b1ab69c5c907795b460228cfea573016495c92249f9701641ec8fcaad9f1a9487e866f0bc15b361e987f70ff6434c401881f25f24fec26383fa8387070c01856cb895a10da360c6c10e515ace1e284790dee4c4425e84232d6511a622084ff08d15b261aa92e0ad8f10cc87b56c58c3e4d0ab61c1c5048543be04783f321dd4cae1d3932aa3ff5b048ff8d68ad83076c0ec8dc08a6714e42999054ad7f2dac16c8b96ad7b1954327848a905f0ac435544a1885620bc25056bb8c7e193c2a854138caa504a5f6c3592d752c7e5f68b1d0af22c7a5f6c57f0afa2fb2b5dc3e107793d6e6cb8f5b057a4032b5cc19d01395ade141827503e55ad60a293e6a9b700eca6d54dda5f22094b2b45d58dd6175437e94dcad67045443756b182aa056cabc52b9a61a4ed2866d2b9219a472296fc0c308ea00dc96f56af81fa061a992c05326495ab628596ab87c6103aa7fc679221d01c603891950f255366061811901b544460618043022e44448fa4a0b94160354a6c4a0b9416035c53552e987a6010c04a886f2d064e543cd47b384724302371c79f0f2a1ecc97442f5a74e1e4c3fc94fe85df0bbc17c82f516c11b7e15394a48c6f1b7c31b86e2ad53095c153828ea4fb0ce493e56a78b1649dab51c75122955a4e3ac928c96b32d6417082f705ea29f25acd69314ce0be45ac569385ce0b945384b5385ee0b9c5a94fb787ce103a489c913048a24ba5fcc2db05e20bac5ac4bf59f6e2fd45fc8b9ea48f0d5c0299246acff04ec811563b80ce575a86fc03921bd578e0ec91ff83c202727ddc21f23fd3ede3888fba9adb1cf47db41e7878a35b2032c1e700c953f61ab94fca34f02448d3434386320d0a956c357255945be1ef916ea73b143c9ce4fc78a823f1a99dc2b12675576e1e4935eaaa7056caed542f8ce6552296dc3f12aa503ae07592da99fb054c67e53e387d64f8a872c3c521c944de87f9136a8370f6ca1752e9806e4ba2a0cd58328354bae1db92ea9c731b041de4a318186046c5184d939c72364c05d8202a80b02d410152df885a47a496f95dca3d3140c8f4501d806e140c07b94049b27364c80e534da34a13b2957c053079a4364766c7952699364e9578d9307ee3b329cec47926a14e56401963a819f207440d881f0ff21e549cb836300e6065c06752af816e38e68ff8e38a53f131c6c7516d80b21c741f78fcb8c2a183c1148555253d3b36101800b1d9a00ec8b683d307f601447e587a70f521fe43ca941906c13f2e1e98fcaa2db01441e9881b21a63f2ea198fca9c230f4c7084e35841635d26c7cd8f273a38d26c7c0b71b1d40de0218cfea067461c1fe4ec9808a14dc8ec4075807201d26c7cd8f1d924e74b4950198a7a4aba7e3c1910ace45b27bcc6f72aa235b26c7d0191f8e363c01d95e30406026c05f805107a64e5481b820728663de43d390230ff204ec8198360a72b578c1018d8f2cfe4e529d4c1d9275159feb3f9693815a38d2b46c2332695497601d87950ff649749d3567f842e3f1a9cacec900a24e549a55325879a4c923dbc0370a0603dc3db5647a29a08eab0ec561247657be307914d164d578e9ce80bb1c695676b2390e0ab2f4054a5fd59d0f4d50e697d9234a52b14749cf5033885640ca1d7c3af0bc13da67b49294a73b082c7e346238706188a978c3df25e14e561158fc6a71f09d411d537b8446578a9b9c65501994d9e86a9165a2ca4fea964c20b1d75220e0928882a51b180c19c872aa26719dc8998550a28711445125021844650ea7e4c431085a390a7ddcbf51f762fe639e8bf89f771cd45ce4bf98e862fe27dcc73717293ede39a873b172d3ec6140865908993ea615695b49f3f09d41a283312285))) (q (ReplayFast.packedGroup 6 0xefc5f48117022a02f4600965d1806356438186292c360ecc1db973d0bc1556629b858088d31a64234541fa1a650ca748d53909792fa65f58117024604545f4805124363a44a0f8f1b040e3c92a0fc051243631e463d8f311e4a507c10b8f40a83f1c0ca0f83b72c3548de904955886f31a4c34883789d23026c91b4be9822e3a445f4921b016a3a225f4cbe9022e4d0a748cbeb17d2045c748934384163c9a748c0b51d213ce690c92029d23014c79c80f71d22078403b87930ff247ec7444f398a32088c05a8e931d163a3e31483e107064d0a5f5cbe9022e04947a480b51d1e014490d8f3c97d33ce47944b9997d22fac3a18b989e73045c09197431e713d0e328863f0d92493a79cd7451e863ce48fd93b31d295d1699e881d04161fe49d88f249e730fdc79c8f43001655c4a8e8f56ae87045c111820b1e5a32247978bd51e493ca608b812504163ca2ba0c6f90c4e178a871c3c121c55cfe2eb85df07795bf638196fcae7b11ec1dc83ad20315cee2439430ae7300eca8757378fa22ac2b9ac6790869203e37286f1238d1f4637686ff238d17ce30f85e688271f442de822d0be61f9c2fb84130d6a203c129825104095cce0ec80390f495cc609f963e893f030c23a843323de1fdc3fe90cf0f6a43d424f51b58d7646d2b97c28304ea07e2b96c3c7013145e60e085f110991f1e1909179028e1f1c3f7572b96ca0bac5c257298e26484c2fc839d0aaa134421f9620ae4f17041e0861f2d9d528623c94a087331ff43fd90f5103e0e6424c4ec59d8a48bab92c3d319fe4e0498bc001262d5c8e242810cae4313e49b7571f80c20e1c041571da6264e9aa11c39528454ece1e993b2ae37106c271848aa8db51b497c57198d660b0ab8bc7f70ff642cc40f84f52cad1ee691487b9245d5c5632d80cb2b515ae620e8380ad67110c1c056a187c612041de569d883650c2b4dc50707a24dbab4cd54b10395a1e28696b2a4bb014492e87a927ad589e02195a4a9bf2cdca4e8bcaa9a30f7411987130bf143a61e090e8a8cb0144a6d544980d615ac1be54098c3e18529c8c50327214f9699e883929e51e9602893a70f4a439a9e0c501271b048cb415377a90e519217ac1df05e94c3634c85858b0a1ffa950c05329a201ca92ac8572425489601f811f231711d49bb50d7872a5022686c6ed0cb532f60439626863b093c18e90d7193512c625894de99731d449a34cb785621a9a652c32f164d326e33382ed04c532561559254992719cc7e74c81890613a262fc30b2261315633a92a098a319d4155826c81e303c49e04c39960e2bc4337877c8d0b10543424c2f8d82452c2f34837802e0432410c39d09ee4e322f7c3e1070a103a1cdc441073a0e6c27e8821106e13442f793b906d34c341b4482190424ee2616c3d307a237b2615c4ad086920662da83df1031304e61e968719cd301623984f91065195e06195dc84b701448c541fd83fa195c2e6815304b6081c65b86291955096e32b85cd02a6096c0fe809d0c52322a32bc25b0cae087456ec20d1901195e12d8cb91925096e56e825b0b9a025c0a986570c522cce61e8adb841632aa32bc1fd27ca312a12dcadb15ba195c13f827d04e6096c1408257180a167459981b8980b09fc13e827304b60a0412b81b11667012cb4d8c508caf09fc13981f90cad2b760ca81fd009258dc0f78b331a1a08341118add18952cce0fe85cd02a64f9467c80b9189507f62bb81fd166617340a9820b1956187c3268cbd180a51240598ca503e2317a602cb3303fa5a741058ca1012630c42bb827f04e6095c0fc80190a5a176451c811519352cce0fe8adb8126088cb4c41fd8aee09fc13e827305025a840fe8adb185e2b7613f82731902195c05b81f895b7083413f827319fa324c6288657017207e20fed6a1166607f46408c2d0172025a0fec5772d422ccc30f864d180a31540fe9449016630e461183d70aae016491292232a1107f62bb96a11666187c6028c55045a30ac3158c5704e61914353827d0ca61cac13f823d04b2095c0fc8bfb003207842ec81fd15b61cd456e4c058aee09cc322862b0d4e09f430f827f047a02e40fc8097192a325c602822d0d322b6a599c5cd02a6191413f827d0cb230f46558c8b0412012c609809704064c14055807f199e10ec67a823b2e0e10cc59956a1ad7217340a9970b01765a82b5cc21d1973081c65c46578cae191412b854b003152c603383ed2a5d46f61f8850f02b246f2592c3ed00ce50242c8838095df15ecb5c486d95de2c9439c87430e8a2fa23e7c0352bf5078e32e81e30e6a1f3c43694b0ae271cd439b8b44ae2301fc0fc570f8092560a9cdc05927355c3612c8257069a0c42b85c2071955305e09e84bc980b578c13f827d04e60a0460b81db18094e6623b9398ae0f31a41158caaaadb139c19d80ef0e5a19442294bd5808655b2249d7070926125c5ea570989c62c9ab83cbe32e0b1cd45f257038416400ab80c20d0446386ab70caa92dc22aea574ca5f14ca1d045314adf835e069c33f8257259e2ba456f96ff8d96471ab7ed147290154dea9b96fb8436082c7b256f9865e1cb2b7bc6c321d95bce6fa811b1c852f0e02496f2975b2eb45e1525387a6494a5ecc21d28a9124e5f3849317b15bd61f4838ea8ab08347014ae98776515256fc3b9076600c20fecae903fa) (q (ReplayFast.packedGroup 6 0x10848ef943095170dd49ab84509417185c87e965e90cf143c25684b307ce196438181af0092012c2a28867221a2a3453a81710306282c6f48e731bfe2b347124a0b9802282c5454a8d9b1e3cdc7658e37219a3642433c017096612943818f7487cf196400d80150bae177c2ec88671f6e0f9c25848678dee151487e86590dd61c0c02481ad009600cc00b86770bb214b49cf83cb07e60fc41f6944523be597c678910f095a219c54693c11caa39cc2208cfaa78356f4600539f8dee151487e86590dd601240d6804b0036005400985410bae177c33b85d9077a477ca48969d24120dec348965f1831477e2e68d1182a62cca687c21f1b2d33c62a28049075a0f2c0258033002e14b460c9431084210fc67d8cf11b2e54d48344cfb9caa349c9308e4699e30f2c678905d20964f0480d4cf186c61fec40f83cb14720454b0c91df2429306660c8cd919f634446278d0f19e259dcaa346598cee177c2eb8545002a012c024865900261504a1383ad2d3a482434895229967101405f4c2787ce0fb41c74bff8dee15142eb85df0bb25b3a32cc703186115be2a285d70cee176429686070add193632c8c0a8c0f0124025865917fe2fea2b7c6070d721a3c0d78049035a012c00d8033002a15042a285d70bbe19dc2ec852d286219342b786092d3a121c20b8c27164e32949048a0504ea1c248aa8cb306194cfe024804b0a8a391c5098d1ca4ff10cc95e4df38092012c2a28d23142639aa659c17b188305d44284c278d9a1be437b875702822a948618a751b1e080479890171c5a361c8668c05280a3b02100caa506aa28e47198df31c320e5c04487b904021e2a304c3bd143e0f941c7456f8d721a3c0258017267e452c99a873124f21be437b87572b5215bc0a08aa514ea2adc80d86091c6d193634796f72d425bd41de46098dee1be435c868f0096005c99a92792b522a9451c46078d721a3c0d781ad0096005c2a085450cee1764296864d184e1be437b87550eae1d44303927f266a49e413e856f2b52597c0a08a750c11181e61387550096175c2ef85d90a5a17349cf8c410bbe193435c868f035e06b42a085450bae19dc2ec8606984f193435c868f035e06b42a085450bae177c33b85d90e5a09f4303c6072861193635c804b003600542a085d70bbe19dc2ec852d0b9a137c32683ef0e4e1c74b628c271883054c61e8cb3199d19362eb85df0036005435c868f009206b402580130a82151433b85d90c9a4cfcb2f8c41048209f4a7a94312d4202fa99fc75122aa09d4120464d8d1e006c00a864d0c2e5bdc1de4c418e421d5c37b86f90bae177c00d801509be1ae402585450bb214b430494f9035e012c00b8a75028212140a894668c13406c81a8c531c6d181e35c868f0096005c0ca86072d46452c99a873124f21ccc37c86f70eae56a42b78141154a597cbb946078092012c00d8015186a310499f87330df21bdc3ab87510c0e18241de84872eeb0504bb8caa51525181e0ca965f2ee2181c243814121862a94bb9ca9514ea0a5c53557718c265dbe1f980bea67f1ae40098c2706761ecc05f4c41803600541f296c5077a1d5459382830ae2453261ac01500260fac1bd841b2475309e9a3801b002a1a3c39596f7267d284e2ec81e1035a175ca4081af15c610dc58480d701b2284c0ba8a548cb301bc32c827304fe025c0fc8c27189630d40f08c31290210ec62084331611309e6138cb3841630c4a408c5319655db66828c4b254e335ab4ec6930d7a5a72a5ac55324ee06da2b7c2830e3e15ba92cc06103a215c2435c6b90cde1d443834867896a4962331c3070eda0a94ada463983361744331857f296621ac4338841107e14ec31c94b4aed719c42a5511792761d0c49b4bcd8ea60902063c09100ba031a5d9c67d221d18de31b878d04c52c0e2068634945b2f345dd8a2d171a2eec5d9824b16052ece22d8bb300f6445a386c4b50e1928b62338a2caed3066414b533b8ce24ceabb3c4790979131e0bc816f098d5d963e087eeaec743fc1c05761a20628926fdcc011bf55d7e600812aaebb03fc3e3406380c602a2070c0ff01c15d6e2318888918f036406a888c8f9b22b4457819d118d19ae335819d0f995d6615886a881c303843e35757808a4d8abaac691039e0a3aba9c4070b360e2aba8c60f039e18525bdcb8717920b7c5bd574f8a5215c41ae8030ae4b050cb928e60ae9b170430d860eae9718ac2f24533a0ae14cc7c144138cd2022ca8485210a762104209574984365d1e1038e1aae8b08ac7af574384563f629bdc22b04663f725eccbd926f6389c1038e1297b34dec5ec54918b820f141f993ab238e4824877544ba23221429e4c42b28294d0e2c28364a63311f435d84be87f30f3c1fc522d97c22f8c3a18b92866b0cd416a4f578a3652426a9c1e70c4e354a796c18509793006600811717d24d0a791c1810105300660081170416088c7964d578bfa1dea6aac34d2459354e9e493189803048c08b8f291802082c7924c038c364d22600cc012a3a00f4ab8843117aa4d8c7ac83d119123d5a600c20b1e452fa65f48117024a300405e8d529803088c60047c9a1a616d43e4800f21cd300605e8c01022e14645f481152cba355c6ac87032a3a586c2dd8d55076e11ec23e8c030c56187c6ae94d30e52356c27f944a98070efc65885e09803) (ReplayFast.packedGroup 6 0xd8c3fe90f5151649fa304c61706ea0db4038856f0092012c00d8033002a15142eb85df0bb21b3429683bd0c122fb46139445151a2a2c50e4a8d9cd239bc5f98e50943b0d8c3fb87fd100643d48e28a1c9517185c024804b00661b342198127106634945098d8e906711cc27d94148c2f0dd4038804b00661b3430b8c571c9a316473884330cb239e423984f72829196600d80150bae177c5f5461786ea006c00a85d70bbe185cb5083e3077a1aec242865919c63394a18465980e2012c2a285d70cee17642968607147250c4b788c7e8c2f01c4296861718a65c0a30bd0631f0e416a250c6bd2e750f9e1b680490a8a0e54204836c86eb0db4024854507290db60d6801b002a004c2a085450bae177c2ec837509420db428a83e704e609fc8aa965f0c2e44941de84d906f50f9e2ec81ad06ea12841b685150a8a175c2ef865918090db62ec81ad09422d941ba80710096005c1b686f90dca14748ef9431079605ec54943cb822a2a942438f7486db2a341ba84f500e2012c01985450bae19dc2ec86cd0a5a0db430383e71c8239745c18e5e86db2a341ba84f500e200cc366836d07960f9c669883319a10f9e2ec81ad094215bc2a085450bae177c1f38bff0ada30121e5d047106641221b6ca8d094201c42b78049035a00cc2a285d70bbe19dc2ec852d06c6181c3ff87f710ae200c5d78c050aaa30645458ba917fe0f2c6d9836d20dd30662aa8a8d00e215042a2856d07ce3fbc845909328164242602d6cf2cbd2ffe1f28ba8975f14b46294ba9aea244943074a8d86ea01c45d485d9035a0dd42508013009601242e6815307ee01c437287672cbe2ebc05f942d086e0eb45464baf8a8215149ac81cf151644925d4c3f70a3d2e0e23993c889430dd427a8071009600cc2a286cd0a5a12845c18b6320aa42841b183cf27b52e0e2e684a102a601c4024804b0066005c2a2852d175d12861ba804b003600542a285d70bbe1b342968b83175212846258c4f1cc22faeb5083e30d7650c2250c4f50a26412c09284a097532e0c1ba80710a8a144c8464b8386ea13d40388049009600cc2a286cd0a5a2ea45ff8b8317d6341485083e71ef641da1f3c0150026175c2ef8bed07c20f9a5f5c4f51752314c82e883388e604944194ba99cd6391c73984730ba710cc2e9922e86eb01c4024804b006615142ef85d90a5a0dd45d48bea97ff42348259095024a10cc2398a1897d72e0c5f58e6b1c8e39849178fb7081e1fdc6f483e107ca434c72a919b1cf92fae5f58fb7081e0f2c1f083e5180a41545ff8efe980b314c8338edb207e4da49cd879a97ff53841b14beba11a314c8254ba986ea01c4024804b0066005c2a2852d0b9a054c5d48baf94462e0c5d78beb1c8e574473e4beb970647045d7d0551cd628e408a92bb17d52ea63668b6320aa39ac85083cf06c628e43fd8123103e40d41fd86f90a0242a25b1cb631c8e39cc219922f09f20e625b1cc5316c641725c1cdc11a4e314c6d04b658d221a34b2f4a8b802a175c2ef85d9143e4eb45454a238ade175c2ec865914452d8e0928c04951700542eb85df186a287c35e943094470fbc3074a1d9ca639dca2b8de694334de49174a0b89f620ca1bec769196d0dd6038856f035e01242a285d70bbe19dc2ec843706ea1a3435596cf294630e413c82730df21b94a18837d1416080c50e8a19085a411a50cc42b143128765b182eb17052866b298db29417006c00a8017081e5a841d683e108a210821bec5d90bbe175c02481af0ade01c421b837529461514b678c390df20df4505843100e2012c21b81af16c62e0c51182eb01a621bc7194a0b88662ea21bec37d086e514a1becd9d202e03dc50c82eb14390dd60388437035e06b402585450bbe17642e6965f06fa0dd40a98ba9086210b4721865920a613f41e78b6501b25a0a32cc691003600542a085450bae177c30b83bd0d761296240943087cf5a741bd437f890650c21bac43706ea10c45d44375886e411c2168ba880e317640d6865917fe01c4b2f86910a8219dc02585df0a8a12941be91df241200542eb801b077a185c545837486fb103c1f083e528890dd62ec81ad0cb22ffc038965f0d221294024804b002a15042a285d70bbe19dc8ef920906ea287c505437586fe15c2038c3e70cb2012402585df0bb201c4b5680be80e301c434884a50cb2012c00d80150a82175c2ef86770bb20dd41de840f23be48221bac37d00e22ffc2528659009215141ba83eb141749dc1bfd02b14490df603883e70ade012402585410a8a175c2ec8571288a5d441f280be80e32ffc25283e70cb21bac37b87030ade0124025801b002a15142eb85df0bb214b41be8071077a103c307847b23be3064a184071809201c482e8da11ef640fa038c3ad07960124025837f232a33c403893751dd101c61d680331416014c5d7807086ff349c7398f7b1ca90df625283e70cb21bac37b8049009600cc00985450bbe14b41be837f07d60eb41f0869323be50c420a84b9022a33ec6c88e471db63684833863b241536461b187fb103e28e46f48e731cfe13fc9fb4cfb9dea36dca5e904a99e3349c10f8d9094170f2c9304867a6f63b7a252c6f70a8a175c2ef85d92d9e17642a28541035a1bdc32c801b002a175c25888671416146425684a50dd6597c546c6910096005c2a085451516))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebe0ce8f8c8f43265422a846309a72644a3f8892893f10c405e835901b6263c1c882250ed216944d942258a26089406d8409044f10c44c7422586b60d64225904520c611042048990832f046424f40db86b602ec06d843709a604f425a84390cfa1a046cb802f00360894113821503722ac47b540db89a6393405e8d2d00760d6472d805308460d4c017801b06b6045421b81311c0210e404480c301ee036c33e86810f5e1ed43c187fd0f2e0d9486e81d5032e06dc70b4769934e19644da449f8086127a32cc35b06b2119c22d8895280e268a304c6770a95181e215922489ab13544e184591149135622b8465112d134e1d9835b086e10e433c961a85d322d44ac82e9131111ae1f8808f09065b4a164c06129890b0611a8e20852b37e408d8e5c84c72a2416c82ed14f9062e140827301f90576048847f2d09052623a811b23d104de21680f70a0611aa06fc7fb103e595a050c52d0a8a15242a08c4b1c8e313c30382c92862028473980df1cd648bc23987f70ffa204487a8437249213dc08a811b1bfe0f2c243810d0842050c0a6843f09a637a206fc545014239cc2a086071c8e0f149f981371cfa4d2430f80de826f181c2a0854527e6313c2a48c4b24120f1460b8e470a3639fc28c95671cc1037eab88e60814315140508dff0c0e313c29685490a820b241e594ec818b10dc21040a181420aec30385451c8e14b43dc951d1cd50286261860705ae1514723804306aa313462481950a5a389404580a11bfe030ca8e8e6b086648bc3dc923908ea046c3fb87fd0582286486787b501b6037c06282950cce098c3ec87c30fc2052402b818b0f0502862a28e25189e312c29685490a82181c16494310902471c72383cb022256a409b814302ba39ac6f4922f0fee434c0508e7d20520f04b9240a19bd208d405042c99c8e17143768e2505921824735922f0fee1ff487a84d51ce6120c365871b1cfe19646ff812f02a24d5232cc5052b95135640885c52d9239f426a86cb074a12249e58dff1cfe13ecae544d588e610cc38886c30e3239fc27d95cb093637fc08a954d021e37a40a183dd09a918266278c4b24121822164ce4705761b241648dff0f7239ac304c13d0c11193638c86ca8c7717041f294088c2f141cb254609878a1944375924e8c0f151471b82091c4915be654935c880b00eca8b43e7904a4cf21e5c25d019650c21bac27704d650d21b6c14b2ab908062268929237d01c6100817907ce08043b483cb0ade1be403881ad009617641b68691188630cc0938ab686db0f9c10087690a5a176433b85d70a8a0db430380150036177c1ba8405077a5a7420486e52862105c250c17f10a1080629685d90cee175c2a2807106da0f2c30380150036177c1ba8405077a10241f386f9035e012c36695f3094205048868a75040238b2263c05117a10f2e2a2804906da0f2c05a83948797131c1e5856f07ce1be4038804b043e593c76081e125a9131e1e583e70df201c402494b907ce1be40248d87181a302c1b6804b017e32cc2048659098e367a1e5d2a707ce1be403883cb202e08547ea43cb8a5a28e429685d90cee175c2a280710c0e0f9c37286f90096005c0918cc9079650c22b7c3e70df201c42a2852d0c2e15bc81a81230c1115be30b83e70df20db402580330a8a1b3429681250c761934953901b20ba2d8c82584050812335c263c0150bae006c2ef83bd07ce1b9437c80710ade06bc0259431090e106c8868141098e29d2326c1251472336231dc61700e2012c2a2852d06ea5db46298cd90cb1185e1f386e50df201c4025801b002a15142eb85df0d9a14b46258e6b189e391c71b94310866049c50c84731ce65a841ba43e780e2012c01985450d9a0f9c30b8c4b1cd6313c7238e7f086620cc739865906e9185e1f38071009600cc00b85450a5a18ecbb68617022a049482a8d0706c63ca43fb84a1021a05448698143029a42846368efe8c2f0db42a283e7009601c431d976d0092006c00a85d70bbe1b342968a3920aa336483493690c2e1e8461390f5077a1aec8e294310902417231dc3e700e2012400d8033002a15142eb85df0bb21b342968dc11b4237441b1812508661ff441990f51b924af41f183748c2f151466b80330d9a3b6c04a87a10c7643d483391c514464172304ca3920a90f9e29685d90cee175c2a2836d07ce181c3048375003600542ef840514720ef430b812500e2012460a84a11e51185e33b80710bbe006c00a837506da101450e43e786ea0db40388049003600542ef8677080a1aec1f38709142630321f3c01b002a15142eb85df0cee176429683bd07ce181c25043e786ea0f9c2ef80150bae006c1de84710c2e18243268071009200cc3668f29151636745058d9e951701c433b85df0036005450ec6bb14261c22326c071009206b400d80150a8a175c2ef86770bb214b41f183bd090a28747948a8b0c9a1962545c6910d1a56fc0b28ab6943b00542eb801b0bbe0f8c1de84850a5a2fa451c460986ea0f9c038804b003600542a285d70bbe19dc2ec852d0c0e18241f18659077a56fc6218c37090a050c91c8c288c1317642a2861706ea15bc02586091c8a28741f283e1288a392c5f98e3e943b19dc038801b002a177c35d933f0e11182633b80710c121af43848df30c120eb400d8033002a175c2ef85d90a5a) (q (ReplayFast.packedGroup 6 0x127e24f857d0aee2ac48908c4f08163322636c293193515f624f81fd0aee00bc00d8ab1036a15f4487857912321a3442d91550fa223e4158819f11fe2ae61758f708afb15dc2bd857d13c64554158824b12f1127e636857718b2176406d835d06b23344319849f0a9e19fc33e8ce50afa2ae44a989b5071e01f406b88a499cb036c34c891899a3102c2068ab9123632ce48c874112192ae62be899c893f1554636857718b217640fe80db005e0d6c011849f157a074c3479431157230d41228c9695731c8c1ad952d004600b41ac8ab902fe05bc9374c399fa2082c71f449f8c3e31b4a96857718b2176406d860318720a94ada82fb093d30e661a857d13fe30e4501449f8aee00a4011802d06b22b7c651849f041630dc63f80ab071d31b62ec80db195231b430f8cb30a9206ac668857719920d741ad8a011852338ea56913e99a315dc06d8c7f19930d6403f838e997f59b471682191c0d32ce2bb81f71952176406d807f133a267c3a1874112de06144ca4c7f933a267c39a89a098db15dc31980bb18fe082c6364c9986b233342ab8ce0992f445c4924c35986a246a63fc3591c7e155c7254c6d86b23f442ab8fdc98b30d74017801b26ba19c42a74c4f932e15e44ce4c4d995206c2625c57d122931268338fd9046a3b6a621c3b50746455435386710bc130ce61989ec98731ce44c24c3591fe1d0c48c4c3393d61d0c4bd4c2992de26743a1899e984f27ec4f9873d1301306648a819d12a1305e4fb89f30e862602606cc0d13a130560bd89d8981b27dc3a089f298171ae4602c9fb0e7a27ca5ffc94b0e7e255a5f9c9fb0e7227da5f6c59f133517ce1da83a30fa217ca5f5c2091c552fa63919430975f26745c1c45b13212d96449846713392a3646284091171260e01a8982944719ec0db4a0b8496266c494c5a3122922760ed8d728f730b6c17089408f431e844aa82e7127d1e8617082f712d5127e1da83ab08271a44143828b0d1e46ba06dc413015a0d6406d8a0b093e3bbc77d80b71a8a4c1c788803b288207540ec8eab143a3afc1068f1488270d6406d8a0b0f72127c1a98e671cb637bc1e680b1001634b42e6803b260e39fc3d081951c56227430d83fd26c6543c742881d0826208a44ec7b901b6282c1ac849f1bde002c3d08e5b1cce02c469693071cfe151444e8e2b03ae065401d85cd079a0d4c4f083fd18364d8c334881d104620e4209c857082522763dc80db14160d6424f8def1cb6399c05896951a591e8650587b906b2036c24f8def016234b401d8e671cb6535470b449f9416036c1ac849f0aee1e8405b838f144622740fb892903b6240a511c57701b618d44cd49299f4a3e649838d72913b408c096813902f2365c4b782db05e20bac4ad899f22c2250a3d0c7b901b60d6473387a11cb5127e3dc8a0b076600a41d5849f113a288c62b8c591cfe3a144948a8d1c2e011410e83631d0614b430d90e519fe39c2546c3590f72288c72d849f1d0a39fc04d80db017e316462b81ef151a57247414a8d876a0e8c017801b00520eac050861b2e6e4a740db8fcb225e1782511ca0b113a127c1d98029075602dc5118a8d0b9a054c5b2803b27660d8c1b0852d17063ef404e8c990c3643942198fae970700ec017801b2b16510a5b2cdd51ae650746e84a8d816e2a346e9820d1b092a365468a0b2b4622725b1c80d0f5a50ca546ca23093e0d648418f9921125074843820d1fd9288e1ac8a23040e3fb2511c89d1416087402280b7144651646e94a23816e06545b18a2315192d8e06d83591ba20e3caf181f712052a3624f82072021288e5058045076a0e8c1d5861b290e1fdc1b1852d24e1227624f87b91416036c1da83ab06b241cc733909b213e02dc6de803b113a3e9497b81d9213a186c950489d9416036c3dc8e67016e36f401d835920e6288c3d387a90ff21e541b193a70a5a075444e4a23a4e63fe244ec02f003606d224fc09b1416036c2f68233113a00ecb9990150f4a434c0ea881b267a127c7d28a1d0c6208fc4994a1d805e006ca75489d87be1ee406d889d2336434c40d83fd1b7a02dc73347b98f72288c5058a1d08622a261ec803f26c51ee61ac80db20e61ee45054a2386b2288c544821b1f312a265118a0b007e036c544800b04363e9464c8c97079a343c3e88ab1151714b4a874a899446086c7554a23943a288c1058ebe94470d645118a7d84163fb2511c0db1416002c2e681530162288c9838d0f0416403465f85452e6d288e1058d84943b036c509c20b1ff1282e5058e4d04163f7a505ca0b01b641441ac9045079a02b477080591fbe0834a19906d0f4e408c3dd8115025a04ec09c8f4520b6365c0618475057a040a505cf8d040e3f7a494c3591cb60ecc1d596cd2e2e39e244ec3591cb602dc6d847c38312076492347b9805a0d6421891c12ae221bc83d90812a2230023d7c35907151e869e1822b1c55127e319835906ba15b4839909b2aca427a112c1e10f49036e11280db017a00bc00d8359093e1e844c7876907224b34586859f128a241c0db87af13511e861ac849f017a369c11287a107221ee407b802f0036226c23088a5259a2c342cf888d036e222c3d7889c8f7302f41ac8225093e41143d0839107660d6c1d594070f7211049fc90628f7300bc00d89bb08c2270c9668b0d0b3e251c0db8909137a) (ReplayFast.packedGroup 6 0x36c61a89150b4a240a126c1f303ea036c01183ab049a23fc47b88d7123634143a28915121a186c9f787d491af093448a80db03ea07cc12688ff11ae1a34017801b03fa17649ae87d1192a23ec17588f891af23dc47f8023075630d448c87470e7a243448e89152196186c3eac0a910cd09360f981f501b609343ea892511ae2af464b48d781b6235c49e868f0fa207f449948d78e7a24cc2d389368fab09340f981f511ae334401183ab0d1e1f543e880a9194208ac6304cd186ba0d641238981131a07f430d85930fa225ec2f88ce08fab17341da83ab0d1e09043e8861b0c2609fc3ea88ac84830cec12048d783e607d406d80230756235c55e88670152326c66889ff0e8e1cf44ec93ef140d334606d8c7f0e861ce49f78a029937036c4c489850e6a1d044c693ef12ed09360f981f501b60934631cabd179b305c2d48c28957b0ed41d185a70b421782433c86726f608b475746df9faa08ac76b424d849a32fc36f87f5016e5ada36fc24d03e61b7a55cc2b521b51b7e36f88fb12231ee44ac82eb127d23ee7df82071ee109360fa81ed0a8a07cc06d802f00360934a9881b88fab0d741d583590aea165c97f90cb268909362a283b5074617842d485a7185107ce0fa824d03e61f5246bc3b507460eac30d86130b1a17823eac3b50746179c2ce8ab083e7093415681f5005e006c0f9835106120c1ca5d87d503fa17643e881b9190e086c61b47d5876a0e8c2f285450faa1f446318ca08fab321c1038ca283e709f414387d1055a0a0c1958023065a0eac05487d5076a0e8c2f2854503e51f5631482ad03e607bc0bc9023017d07ce0f980b7197d09360fa835d005e006c1ac824d0faa24540fe861b0bb2243c0da94a711f2067c64387d106a20a0c2ba8910915b054c66747d5849a07d406d82750562246448a861b179a247439d8ab8849b07d406d891b122a186c12689190e6a1d0448e890d065e1cac39793ef0d5e1b1426184dd11ae23ec48480e50faa0abc22f888a8fab0cbc1a8817d05ae5d74456424d83ea24541da83a30b3217a20fac1f5049a2af464d833f0fa9326e06d8c1719a2245255ec24d03ea127c66b8cd901b61f4480d83410fab24541568980849b1f5455e8ab1049a32a462c424d81b6127c0fa8c9b15620d741ad8c35054e341c4c289410e6a1d0417b898d12ee406c1878a051402137433e824c9a0f0d0463f901b196705ec18b4c9b9236262415a82a7068227fc80d8747182a0c5a63fc7430e8a2752621c8a50e862242483c0d7120d2af60fa82ad054a127c017801b036228be04e89df840e3f620fac1f50fab127c66b8cd90fa2198e80d82091fb109364b8845712e507d606d81f5188630340c28c1683eb127c06d89df145e187c8258663049a180c0fa424d867e0d6481f83cd0fae3b6c02c8fd92e8650cc3ea824c8faf008c1d5816f0151198e4ef8a2f0c3e198c30187d7157a091c49d4abd93be28bc30f86630c06127c3eb80db0e8a2af476d9743192e32a45584abd80460eaca168cc913291f5e664896e8cc7127c4ef8a2f0c3e412c33180db157a07d60fa81c503f202c41148359207e335c66c83b507660d6c76d805927ae1eac3eb8ab1049a50c41a086cb20360b1c11d4c49927624f439a8936945f18cc24f80bb1c8e082c7ec49df8cc6127c06d80230756246c4ef8c3511fe1a9c68287450c7e5a4c48688f7145e50b462449df8cc6127c06d89df145e180c48e8737157306144864a2f99ae3364017802311ee074c51797431db5277e331891101b618cc4ef891d0e5656bc31f85130d4e32ca4efc0db0e6a460448c49119222008c1d5832b065e0cb447b891d157a02a42f888668cc70d741ac915f122a0d741ac915f0cc6246c2b881cf11ee15b42aa849f01b6008c1d585fd1ae61cdc4869743285a3b6a331c555093e335c66c80db0fa236f480d83411a0d127e1ae83590aee127c64d8ab918fe37cc4ef86630afe26648af89029be70d741ac89eb0ada457c2ff8dd39232091449b4663993631fc2ec81fd093e15dc1da83a306ba00bc00d802907560d644ef857f0cc61a3c35c92010fa244c40dc8dd31bab17f42b64dd3922201fc0fb46638bb207f406d8d730e7a1cec6838dbd1222272c3318407157a18ca331c2ad005e006c33181b903e936f61ae83590d2215c43e88d9184ee44126b9c35d06b227bc8af891c9a0f0d741ac897b22be23fa4efc5d903fa036c1ae835913be1a442b685710bfa1f4413b828313ce0d4439e897898ff0d642bb835d093e326c55c8d071ae615b430f85fd01b60e2c63f4d7381b60d644f589ed0afe1d044ef89992ea6272a683cab91936127c2bb80db1a0e27ac61989ed0e8206144e54d0786ba0d642b6835d06b2457c2fe891912361cd448e4ab98aee0d741ac8ab90ae209dc8c04d0592361ce448e4ab98aee216c3468c9b03fa127c017801b129e34142ec91210cde1f440da891106fa066455c897a9a0b15dc24f80db13da34144f78739220625ea682c49f13da326c2bb83b5074634144bd933b0bd1341606d835b06b21d144e58b0729a6227c4d58459137e33ee26e844a993715dc24f835d06b227a42b882771886326a672c1851819312e62589f2893f127c2bb83b507465b3c6724cf18af62452672c49f1937326c4f94cd1856a310a64dc69901b515f634786b9238d))) (q (ReplayFast.packedGroup 6 0x1c2c18587cd036206e489a89808f9b198c299898903e61c2c185894122661f344bc45338cc607cc06d893d1e5215344bc85330da250ea794c66301b607cc366943b0ba2318c4bc493d81b61b34331802f00363ca460b8f95127a318c0da4f9581b607cc3668663182e26143a0897712de101c31a4f2983e60d7473e8ebf2ed639f4017801b295206d275fc02f003616642d381b49cfb198c4c04c0b8b5606da465c25f1816232a6f9cb0d133533ee1ad835919f5302e06d81f317de04e42f948cb84be07cc06d802f0036232c6f9870b061639f475f81b90cee44d460587049d7f07cc49d81f302721c2a742c8c11f1139f66f9825f03e61c2c017830b003606c4899824b005e006c0d888f90f9a243a6f9c8cb04be305406d467f8cfe154260ac91918293346339843491a70d7466848cb919600bc00d88d31be606e40da885b0b4e27da6f9c02f003632a496681b091a707cc1ae8c5111a63346338855091a7232c4f281f30f9a2552465c25f03e61c2c185802f003619bc2d081b9027224ea3e6c7cd033e23061068f5e8f9b067c7c445a186ba152c2a885a12a59097e33181f301b622d44608df3119e097c3a2873f11a6235433786b90e09097e6f988cf04be4b34457425f918a37cc46788c106b6097c3e688891196234c337843b19a1232e12f8df3119e230433188b503e6036c1ae835b0d9a1ce45f788d5062228043398cd08f9b37cc46788c103e6036c017801b160e4eec7e788d30ce2232ca1d85a70da206dc3e68f829be7230433188b503e6036c3a187470e7a234c46288d5269e19e445e84651112060446248c18cc622d406d8dbd1182233c3a388c5095a22f423281811111230633188b51b7a07cc06d835d06b61a3446088c50e7e232c46a8dd583fa1bbc43548c18cc622d46de93bb111212b445e83b307460d6c1ac95eb04f246fc22c88c09b7b036c1d983a306b6234c25f8743119e35ce33984389a0f11644e04d0593a227cc23089b299cb1cec4f94a23805e006c33b8a2299c30cacb1e4cd181ae22f2624c17f01052af6195823a948f0e8c00d8ce0943b1384502493ba0423e5249bd43f1f1124b61ae83591ba91f5e4f085d113ed1f5652389e08cc705e40f983a3003602642f9d7012875127e79496f2848719e421c41f381b6127c3ea81f30486412c3318cd719b21f441d983a3003600b40bc816f030a52ec25e810d1c8e415479f8507023e2312121c7d50fae0cac121849f03e617cc6c88abc8be7335c66c85f28faf127c1ac81f3207e1f541d983ab005a1f5c76d817902de06140868f3f125a412c43b881b21a642cc8ac92f8925b127c3ea81f30486335c1da83a30756187c3098dbd0bcd090e0f9849f20ce090c4968edb046624cc319840b124d24b612187d70fa9090e24f81f319ae33643ea83b507460cac11f823d1b221f442f380b50c6507ce6688ce50faa036c1ae835b03e62ac42a18a01124107ce0f9824319a252b43ea4921830a23ee47d892113ba1cd44ec49218e761d0450348fb93fe280c39b89d483e7090c16b8cd119ca23ec30d81fd0faa07cc0ea80db076a0ecc1d1801b06b60bec1828a1d156202642cd8d0512421f5c11e828b02fe456c35786cb2b5e130c8c68159030a03844cf8741119e1254a9b40e191ce23144b180e11135248611f8867127624dc3a081851255090e6688ce511f6186c3ea80db04860a941a895b5065e1f5c4338c4884871f546c88cd111f6186c0fe89210b3624b4682824310ce249a682c3b507660d6c143832f06521b2c8ad492d91f61f546c8861b125924860f981d503ea23ec30d87d51b223344672862901b62484496d5b30fad24861ac823f10ce24b4490893b126e06743a08f7f1f023e2c74d805919dd334647d81fd0faa07cc0ea85d9143a529c0cd8c870fa23342672c8fb03fa1f540f981d50d1a4cec67287d1143a32540cd8cd199a23dc2672c8fb0faa4cec55848fb8faa0ed41d188fb0bc2150cbac88fb0faa339406d48fb8faa07cc0ea83a30036287447d827b04e61f4465f8ce182f2026247dc7d5294e07cc4a88245033224cc6428c870fa256d2445c5a512dd1f5633187d503e6075424f80db048a24944c081fd11f633643e88ab1131231644c287410e6a25dc445898c91f726040fe8245124a186c0ea8a1d047e23ec0ec9749040e02ac6bb48fb990e1f445f68ab08cc707cc0ea8663143a23ec10c8cd184123d7a331c49f0cc531fe1ae83590bfe42ea4a6c0ff1e61066e0cc819b1299318e4b78c610b3e305a5f6cbed18c3166c2cc8c28985730ac503873f13b130ae3a2873913b92fb65f68c16980b27fc4b589d902f605c40c088d311e2440445349198e8a1d1c4ff490798fe27fc3a389d89117180c20686328fab092c0f9424d88ae26ea0fac02f003615140db41f38faa07cc337868d076a0e8c1ae835b00520eac86d92cd22fa09cc15a888b240223e421a890683e707cc3ea824d01b60d6c0fa8bc506724d1c4f9874713a213744e0845711ee26ca0fac0db03ea07cc6028c2b18c224642d4899c98c31cf448e85a9134130ae1da83a30bc930160f987d501b6176460287d503ea09342e6835b0d1e0ce435c915b04fe22b455ec0b5047507ce0f981f511fe260449ec5a912dd23de33c8c2a8fab07cc0fa80db18c61f5246bca030e7227fa3eac1f303ea) (q (ReplayFast.packedGroup 6 0xd6c21c453392b204541d983a306b603fc7988f3d06060c42136c1f301b6198c08b8c1703fa097c08a83b30746241c380868f11ae103431890c50a660c4413687250e4e471c34084bf0a3d14ce478890684db036c08b870104be045448388d70a660e8c8628663182e07cc20686310c06445c48c83111e66253431f9117049230d4153826c929b097c08a86630622036c60b81f3081a18c430185fd18660704347943b03fa0ecc1d180230756471c39686810986138425f80a90dbe1b44602453384be045406d8117120e1c0446b90c50a66045c12f81150cc60c444a6453384be045406d8117120e1c0446b8532929b097c08a80db022e241c38088d711e305c4478874312d20b7447648f192d60b7447848d7876600b40888a1d02191c0646b87430e7a281a299c11507660e8c1ad849f0607217425f411784be04540f980db076600b4299870104ae19ec18181110afa253439e88ff12be127c08b84ad115211944dc495f822a0e8c00d8098929b097c08a83a30036026433180db04ae19ec2be898d0e7625dc016825f022a0ecc0f9830302220d6c1ac849f022e12b4287889112e2112c22c897291c719e41ad84348e03198c380894111c610dc4b8846508ae2244a3f897291c7036c331825f1276238c4c6873b12ee12b446d493b83fa2602471c6b90d1e471c33c88db81b225c2380c0db06b61cf4121825f03e61c0438585d111a7097c08a81f3076600b43e6811129da28123e6c7cd041a415c08d8f408f9b3f5408d8f248e03097c08a83b3074612e43808115076600b42e890cb021a430c38382dd127e03644af42dd85ba2532383c8db01b2238a380c3b30746045425c835d06b600b438085d10d1e432c50086ef021a07f463c88e901fe259a2e8c9b901b2255a299c25f0cc6036c4c285d10f9a12b44da853301b6097c33189850ba212b44da811503e60ecc01683030222045c154c0d51149045e33d8257022a0e8c1ae835b0552262c13686ef1e6631ec08b8c36860719ec35f83030e0d1f361ad973503e61c2c12f8115076a0e8c00d83ab0f9a473404c849e8f9b26d40f9825f0e0a19ec29945d191fe275434786b9157207f48e386790cf626d4299c0d912a5097e33180db06ba00bc00d835b04be14cc3e685d11276234c5818bcd096623fc34786b91446275455c81fd0dde44e40dc4a2381b6198c12f85330f9a174449d88d316062f3425988ff0d721a3c3a389d103fa471c51185a913292f36017801b182e2f3463081b6960707cc06d893b0cc62fb41ae854b0cee305c3e68b03120d2fb646985d1005e006c0dc49e786ba487a469c1f301b624ec12f85330f9a234c49ec17b120d24ee2e881f3005e006c49e893b2c120d7433885990a9524ee49d87cd0a66097c0f980db13ce12cc435897893cf24f42e8866303e6036c1ae802f00364b344f381b6927b52a46f9493b9276036c49e85d10cc607cc1ae802f003606d44f3c67117da152a49dc5d11d7e37ca445c02f003631340dc45d18ba231442e887cd0a66097c0f980db11161d0c60a88d381b612cc185893a911717443e6853304be07cc06d88d3111612cc49dc67b227a23fa469c13f1275222e06d81f3287627fc3698f7104263efa2e8c1f31116234c4f3943b18c617444ff4c6391a6222c29689e704be14cc06d87cd120e12bc341866306ba0d6c3a1873d12aa281c500896b05b20c3c0cf8f7093cf234c3e6853304be036c25989e717ff274455cc74713e5279e06d87cd11a6097c29984b311fe1a3c25a888b06ba0d6c0fe86ef123a1d1c4a9819f11fe0e8c7b882d912d24cbc861491d934e27542328457113651fc4dd48ff91fe277439e89d491ff1d1c39f8a0291a71f34299825f03e6036c46984b30cde23fc49e886b13ce45ec486873f1239279e55c891492f327ec39f89d0927b1a34299835d06b61bbc13990da91ff234c12f85330966222c29687cd03e6036c47f819b190923fe337868d06ba0d6c37791c710d61afc5ff819d1ee20b644b1873f12d9234e44588d312aa267c47f8b0d123523fe299819d11fe02742d289f691ff0ecc1d1857729a627dc46584b691a707cca1d85d111171f34299825f03e6036c445835d0966234cae989c90e8e278a469c35d06b61a3446989c90e7e27846ea89e691171f3406d888b13ca1d0c3a289e113c627244cb88cb86b21694203838a9117036c0f9854d0cc62fb23e6c66303e6036c1ae87cd111615442a6867718c5222e299825f0cc625e473e893d131212cc25a897712e2222c47f91511195222e3318979127a26240f98e7d287607f43e6853304be0d741ad8f2911161bbc0cd8c869e53198c12f8533127a262425a8971096625dc46587cd0cc624f44c4825f0a6612cc4bb8f29128206747b881f30cde1c1c35f87b912b13ca633181f301b619eca448707130a1ae439d898c927b07cc49e4ebf9d7e2c3a445c30b0ba226223e6c6630f9a25e40f9888b131224f62e8943a91171f34299825f0cc612cc25a897712e22604331802f0036222c230898522425892445c6631116232e23089848f9b14cc12f866303e6036c1ae87cd119612cc33b870712ee152c35c898d0e7626042cc89849197198c0f980db18c62624a1d86d306ba406c2a586710d3226123e6c25f0a6607cc09f85f28a67097c33181f3005e006c46585331312) (ReplayFast.packedGroup 6 0x944142827d065e0cb4194824f068a27744b688f309de19d42298957138e0b8c94f425181c20ac41a8825101c2291c18e8ab105ba0c1415042dd81c20c7455882dd259a0c5216eca4706360a864458bd884a3038452383b50746179c5ec92cd1115038606d83190e8206ec0b680e1131a25dc1288a0509ba25cc22f81811121094606d83190e8205b4070897702e205b407080db06321d044bb817b005a0ecc089816d11be256435988b505d20b0c07f87ef0f825d7c2468497086e25c2070c0db06321d041d9802d080e04540c288fb181a0cbc0b7817f11ce043444d82f905ba258c12886b306425c6407087ed09860a84ad78bbd0c06272c0e0892a880f06140bc88c486370ca415282fb06a10c660dd816d130a280c197831b054a0d445238305119e00b41d982fb022225a41d1818502de275425e88ed092a0c6218dc16d130a254c18d88a501a605e4467431b82da05fc4c2431981fe37ea16ec32f228906ee0b680db0e2206ec47d82dd0e6a06144c2430388ca229a16ec71101b606ec0b689211311093e1da83b3050e0ca4b7f41bb83760bcc4d98431022d06ee0dd86ad133e06ec356824f05270bcc4c7424f83764b344a1824f132251fc06b8892849f036c39b899508b2060c44941bb8e2205b406d82dd1302232c4b7416d81b60cfc0b687110e720b743808bf31196267a0b6c16d140e036c1278907067e30a460b840706b206ec3018c97071616a418141bb82da281c06d824f120e0cfc4ff829d052627946148cfb138a305c203835b06b24b9c4b58457071a0e2c4db806f0b2216a442e8c33186a06ec4aa429381b60cfc1278c29049e036c483833f182e0d64ba9424f82da036c127831d0da6267c2cf8292849f05b412789f685e70d6c6b9424f82da093c2d2899e849f05b4503824f13da216c4cf8b0d12aa2794017801b123606dc577424f8b1e24b20dec5a529a506ee2bd81bf05b219aa0b6c0db0e8a05b418d81bd037630ac369928d0c7e45ec29941bb837a05b418d84af05e6093c4658c7f134233ec946863f0d5e1b147e7917b1206263c4cb88931322256c4cc8299037e1994071868b0822094418c81ba849f0bcc06d835d06b22fcc4d989e119f642f4332899b138227a4586868b082233c42908915259a2544127819d18da1f643ee878f10821b3c29d42f381b619c47e7831d17e626cc4518cfb1a0d06f60b6831b01b606f429c84af0b260bcc5f988cb13410bce1da83ab06b233ec50e93ef05e61abc33185d1224e0c74309466387560a4c4658595299d17462f6899b1206263c4cb899112b617f4332841104a221244cc4593961a2684179863f22f6266a29cc0db0e8a164a299c5390a6506f60b6831b01b61d140de859398561b4ca5485930a6714cc18e89c88b27036c36985398b4a2652299c52d121a00bc00d885b125a06dc4a58aef139512be1ad8673095e36f421a41bd82da14cc0de431d9952166462c41bd8636036c5f9893311d233ec4e0868b01ca06f44f08ca9049224520dec99b161a24549668299037a25440ce831c8a6705b418d88cb02f622e2257c35b095e334221dc35d06b226642c989028637036c3a188cf127a036a181c24918690bce19d94cc85270d64204838a83e711644c8416d82da4b3406d8743022e07cc11384311369089e1ad8681087507ce08a83b307460d6c181416d85e6045406d8743067e045c1d983a306ba0d6c1ac81f3091a12f425f88ff182e1c044a9824f0526199c0698c4322ae270c21c868b0c7e19f494689e3192e0c6c1248c350b2630cc0e0816d0fc21fa43ec8873108e31b429c85370dc2213435985ed25ca25a20b6c0e502da23b20f9c0db0e8a14cc21b81f311b6045c46582268a671d0c4a980d9086e26d212fc8c7128a034c44a41f3936603644a8411784be045408b88d30a6607cc47f8663086e1742331c0db03e6198c12f85330e72255438380d3114d1c1e08b81f30a66255412f8c931231198e12f81170a66198c4a080d301b22244649897085bb30ac4c689890e6e25da0f9c8d3022e1a3412f81150cc6036c1d983a306ba006c1ad802d0cde07cc16e8707238e1bbc35f811101321c123e6c97913011c1e0fe897912751c166008e2d023237d216ec1f3022e19bc299868d04be045433183b307460d741ad93bb095a05c4af58273238e1bbc35f8115005a0ecc0868a090e0e0b7449f80d3111d07ce08b866f04be04540f983b507460eac3858705239a1f3246dc94b01b2269a469c5330cc623c446989411312045c12f811503e6036c1ae835b11fe2fbc1888a010ce6236a478c11704be04540f983b3074619bc35c857d0e0a09ccaf548d3822e097c08a81f307660e8c4788c93097e234c12f8533022e23c46498955123303644db48f18a66097c478825f022a045c47f81f311a7234ca1d48ff87660e8c1ad8d73097d234e12f82f311a647f2478c8a701a62552369c9f70e8a2742299d2cd022d09b647f91f8822f097c08a866301b6045c136898513121cd43a0898d12ee235c862825f022a198c13680db022e26244c2874112ee1cd44c688d703e6305ca1d86d10da60ecc1d1853311be326c3018925123223c425f491980460eaca1686de91e3097c08a8663022e09b44c480db130a1cd44c681f328761b4c368874112ee235c29988df06761384396863f0e4b)))) (q (q (ReplayFast.packedGroup 6 0x323c09c80988613223c23086af01b61a3c35c829903ea54b419f83a300361fbc184809917b11abe34786b9053207d4a96869d03360d741ad86e915ba33f2230c6af0cf20d641ae833f03ea21ac32f868f0d720a64a96869d0b5e42f423046af83ea1a3c35c82992a5a15f49ef8cfc8d3b0d74ae9433f83ea197c34786b9053207cc1d983a303fa16a43a9859b0b4a1ef4a96819b067e1a7438591a5097205e435787b9049a25a2357c11506b23dcc10182f90276381234ec33f0d1e1ae414c81f30cbe16a42cd819b0ea6036ca9681fd0f7a16941ae835b0dde247428485051f350cfe34786b9053207cc32f85a90b36066c3a9952d03fa1b341ae835b0d3a1bbc0bd84f501b61c441d1801b0132235c34a8403104620d43a5833f066b0cd4186469d8d1e1ae414c81f30cbe16a43a981f500361c2c259972d2a5a2f620fac1f306b207d403f838c83eb07cc1ac81f50f7a0a04139916b052651f498a84ad08b5199e1ac838c85270d6412741f583e60d6412785cd03ea199c14981532e15199e0fa868f0d720a640cd425f983227820fac68f0d720a6432f81f50b9a1c4436683b507460d7401483ab0cce203c3e8920101b6097c34e8f9b040610cc0938341117a05e44b8469d86b2010c1cc8f771f2235a41a083cd07fa4d8c411881b106a200c9b8874884bf1a3c2e6865f0d720a640fa8667101e036c014835d076a0eac1d192010d9a02dc34a835904be0e647c8902f1c190e6621991ef0a0e0e6234ad6351c15199e0a98c8a8cbf1ebc0f945a787660eac38d84e88b3b199c636878d0db5134e269898905ee2502269c2f105d62552264c54d13ce54b2230c24d1ba510ee46a88cf0e7a22d2193c19b01390c963ee89fa863f1fbc3bf80da853b0a7447384c511c90a7626484cf13750a6e0c2816c85330d741ad8872852719dc2be41f3933607f414981f305320a6c3ac87d902d90a6e0f9829b13290a664b7899513420a6414dc99d16ca26541ac8461131e455c5c142998e7e036c3b2899f05320b5c1768c5512850a6639f80db0eca267c14e8881225a21fc41f86b10dba263c5e082990536240c44985a728f50a76a4d83270986131447086af13210a4e0f98293053a05fc4cd81fd0d3a15f214ec29303e626544d0899b0eda036c39d94a313390a4e4cf80e105261d844cd4293933e03840f9899501de2ebc3b9899a83e7266c0f989030876197c4ce84d30e661dd43b5875f12de267c4d086b1053a16741498325063e249a269c1f31206197c4ce81fd01b603844cf818512de1cf44d0857d0cf2134a32fc77129510a4e07087330cba0d741ad887f107e0a4c4c7867d086a442424685cd0db10c7e18f86b101c21ccc1ad8359293622bc38a429d863e1ac414e80e10e661a541ad8359132e313c32f8865108621ec8bc949b0e2a249c457c4c30bda112c9c18991099e23820f9c1f3133a22e4462899f0ed6036c457873d049226845e28926918b07cc4ce899706b60d6407087330eea1d7ca59896f13422194124884310f6249ca4d8c7f0986266422595b1284922e645c899f01c21dd4125896e917307f43b5867701b615f44d0873d115f06144b744d3931e0a4e22b846509a507ce1ad83590ee20a4c070899f2776436c4498279237e07ca44dc5d90b36152a447c66f111b15f4445c27328f9165e1ae83590b2d21ce12b884d8cf6196a424c6b90cde48f2420c0ef11c611723f7cbff130109362f8876928fe1184126469d8cf219bc2f8465f8cbe15e434e47ed8d1a1a3c13647e1954a22f23eecce513a11f66337857c8f830d6c47b47bd8cf215f20ccc1d5005e006c0d8835d033619dc2a885d9033225423d1c35d06b21c042b6478f851609fc407473786b2189c315838a8e0f27cc22b89c08e030ed400d802900460eac01683592ea25d3c307467f86ba19fa370c68d0d1e1de20dec1bd13811b4e4f989e90af22782367c233045a3aca2cbc1c90b2e15c232cc279051207e22f8c7690be2119423189d48be3226c32c88a488bb117444b85f11129117636785f108ba269a367c9bb08c6268a356c0ef08b7116c35689bb08ce270a22dc89b114a116c44b40ef87660d6c1d58359089646fc07784ee8d5f0d6c1ac80ef08a51ab622f845d13a917c622c845511350c962f88324889f0d6c1ac844e82db05b40708988837703840dd8a06852f27dc1da83a30bce15344f3819512a20bdc14b46a3876e448a190c28106410be604282f88b4319c42d0465988c2196233ac13d1ead19ae1ad96a08ccb1434a5046638d1e5bda2e8c3c90bd1164e1788b528b23046c96f42e98e660ba2193c737064d0ade15b91148a770f94b624539877e47da032c23700c901ae035946886fb19bc1be453387d65122070c6cd01c112be12b8c9c892f57cc351449587b245b2208c3eb0f790cb6310962a864309e4b0f41e983de07a218cc3a725d50be61e687a285e70f147bc42e987ee426216ec50d1a150a8633e94b6849f01f41c641bd88be228a0cdc19b121e067c47c417d88be2242070c16d01c205f41278977130206f415b896f0b4a46020dec981112206f42318970837b06f44b7424f82fa05b407082f30376263467d8973030225c422c889082fb0384127817d05e6060c966825184a2223445780d51289094612f88bd01ae2222127c0e103760ecc1ad83ab06b2) (q (ReplayFast.packedGroup 6 0x45c37c8cc11986203a18fc1f301b61cdc08b431d83e6036c08b83090e6e15dc06d8117076a0e8c1ae835b0756312c2f3951b0cee1be40d5831d27561c04407875714022444660431d81b6045c3c7857703e6326440782732e210c262bb81f3076a0ecc1d1802909920aa603f9426837b59cc721419b90264a4a0b6c3cd21664f3a070c71b237e0a048e340db83360a6c06d80e102da06f434f87248337066c35741bd8336036c070816d037a1de214dc65f00520ed41d983a303e602f4a1341f5881616a20cdc1f5033616940f941f583ea197a0cdc35b06b2066c14d82a9089607cc1498309112a229422b8896861310c44da845f13450aa60cd824c8537066c126817b01b603840b6851505360ecc1ad83ab06b213aca0381868537113c0b5845a84a300ec9b141bb87fa4c5c9b1419b886e07cc06d80e102da066c28d877a8337102c21180db01c205b42d483b307460d6c3af84bd022a21bc21c86810336038409e81310276430c154419b833606ec2cd81f28377066c0dd831d037b036c070816d03e61e044f9829319f606f20ddc19b01b603840b6831d0ef1066e0f9865f0336036c070816d076a0ecc1d1835b00520d64204840b284e1e0403e86710d5609e48df845c83370d6c65840e181b6061407083b3074605e425e843681c306ec0cd80db0536094418480e0853706ec0f9824d0527102414941bb81b6066c3ae80e1136e0a6c0bf81ba84a309444ff43098ec617c2181d52d0a9a0c9a136c1c50c2506ee453846313b1066e06d81bb03361dd43574251860626da0cdc1f303360a4c06d83b3074612dc0cd80db0cce06ec1d9802d016e0d340bc816f021a2a943f0975b080d066e06d83b3074612dc0dd83b3005a02ec0bf834d02f205bc0868aa50fc222242318a8c82fb0d741ac86d322be1f5206dc17d033607cc20480db0cf209361ad8359049a1da42f889d508aa501c4e140db82fa066c0f9840908160d6c1ac80db063e15f414091bf04a20e240c5845a84a30d6c1ac8281237e0ed41d983a30052509c03e845a81b705f40cd81f30812036c3ab80ef02fe116a06dc17d033607cc204840b07660d6c1d5835901b61fbc19286b92df20944136857c84a309440be819b03e6102c20480db0fde19e40bc950c84a305f40cd81f30812102c06d87ef11c605fc2f8424386ba18220cdd4a30cde22340be819b03eb102c0f9419b8336036c0be82510f99066e0cd866f0d1a090c0be83a306ba006c1ad83ab0ece1d94374840f08c217acac180bb17b1066e337817d074607d43b383ab0eca103c2f583090766090c43580ef09d211842d08c9504861b341a9802f00360d640db819b12223d746c98f731b1e3ddc04585b707aa10ac23984f7073d0c26337824302fa0e8c0fa876707561d9420784610b421a3400d86e706120a6413986ab0b56560c0cd891119050c762cf81f2855300bc00d81b70336244470241f582fa090c43580db03ea09440be424382fa090c128c40903e5090e12186b904a2222c184425184a2036c12186b902fa07cc20587ef2df20aa43de8d0485530ecc1ad83ab06b209b6140816f237e13aa128c2430d721a3c14c835d06b61d5c3788a0112221bdc121868f0ea21be440788e3198e10ac3b4424384861b943788251061209cc355824304a205f41d183ab0c56103c1da859f2e9509460be82430c561be437b831f11c605f405d8179066a0aa2121c17d01b6090c0f9840b0649090e06d817d03eb07cc20586da82fb1b341d983a3005e006c01483ab03e607d40be86dd0486036c13687cd0fda45442d2831d0b4207f442d81b70336244431a85d50fa23ddc1cc8202848705f40fa81f30cce01f412186f71081090e0f981f502fa10ec36e831f0cce01fc121801b0cde1184ac183090dce0942230c35d0b3e152a121c17d03ea1b7421d831f0b4207cc333807f04861a74a44891103363d7448884608b43096435f830888c308346c942438dba05f421d95f303ea0c7c12181f306ba00bc00d835b06161be437485a1037233f4230807f03362b7221dc1f306b210ec1c646d98cee1b6221dc1f302fa01f43b2843a8dbb05e412146dba9461f32356c2071fe1093e1068d78848705f41ad824f0486543221dc1f50d590cfe13d828706a1093e0f98359049e05f40fa8840866b0ecc0168c5d0222043435f816f06120c7a128c07d108105f6128962d02f90aa621887e082fb07cc0fa825102f605f4154802d0526006c3e091490746026433d83b3184e036c19a826b04f60a6435f86e702221f84552888908ca233a19ac25102f607cc8a481f502fa0aa461380db0cf6095c1ae835b0df21ba434883351416152a154c2930f8245243b588cb01b610ec19f86db0e7a0aa236dc0d5115105f612881f305261f048a4867b112225c40be92a508ca26122d4c5a919911b661ae889a82fb0a4c8a4867b04ae0d741ad83590ece26140be89730d2646fc374827904d509460bd82508d5f10c44d9425183e60a4cb658250867f26e44da873d12e10cd61ac838b071a01fc2d743098d1a19bc8e341f58612061418487550d721a3c14c81f5067e235c19a433f82f60c220fac3090eaa07d435c93f119f60cfc4d9886b0e0d0c2619f81f50cbe1ae40f983a300360c2403f85ab0d5e323c04c870d1a091abe0f9830900fe07d4230c3a30036) (ReplayFast.packedGroup 6 0x6c8da44b1803612c2074c01b01d103c600d80f08b37006c8774597803640a226fc01b09bd12be00d84ae8afb006c9c34559803640622a8c01b259d016e00d805a8a9b006c35d454b80364d022a3c01b21d5135600d92bc89a7006c2fd443d803610f2264c01b217d0ef600d83bc8063006c01844c588f611f4a189538896f1c0c230d54b28ed11769988f7488b7006c30d83c521de5cf499844578a52186222ac85f2515113eac0927287670ecc939443b879a4e2221ac81d080f20b40a443e7824e10cc24d43b587ce49ca1d9d0d30757206ca7343a3a2ea206a1ccc5c10c3a12521aec6c905a50d6e23984f909390c8e31392868527107ca1841dd8d9a5baa0a3c03900a60d5c40d82931036051c401868929e5033e01c80ce828f021c01c8053079a0d5c40e881b103e434c401879521aa4be4a79836b00e6070419180e503ba1e143f487c5108e156429187e7271611d40a34359865e1d5c9a343538e3a2ea20afc15f00c50cd623c9328864f543c9b1866910710c7e01b8503063d0c960eb93e4863f03dc992431da996437a184c3cf2d690c0e98993b68587190c24542a98dca4a2214ec19103710a6e305927c853316f41168e8124250a5e7bd8d208527094c12a878284d307242c6912484bf1bdca464259959e2b1c1248aca849b024424491d4844f106c20e923b163d07d633e91f083e7006c97393871409074e15381ab04d1072e6c894fa833b03fc0959765058505f600d81cb03a200c208bc589224903be00d8b271c721cb2070c3cd2801036e9d091252cbd02661ab8473100900be02f81d28053355c3c0402385da167200dc0db022e008c00d81f306b210241c5869f06b600a428d8434805300a406d81170046006c3b881f30526228c22c89b28053036c08b801b06b20d6c0148515089500a6011801b01b6045c3b889c08037026401181f301b6045c14d859f0b4a1a7c0708029003600bc4e089d106b6115442e89b28037026406d801b06b2095c665958319a63214220817c80530384011868d01b6045c2d38029238d0386011868d01b6045c1ad8359089603840774099804607cc1ac807f0b560e42017c0230d1a07cc06d8117005e006c1ac859f0d3e06dc8e385a701323dfc7c284411381026606d811700461a7c0f9859f06b605f421c809882fb251c4de819d1211026660c89c908aa26a2014c02303e6036c017801b04ae09cc32281fd0d5617ac2cf81b704be3212011c1f3076a0e8c1ac80290132008c0be840903ea17842c5838a83eb008c01480db022e0d741ac861d0c4e15b20bec023013205f401480db022e1e043bd86271259008e04c817d005207cc06d811700461cdc3c04023805207cc06d81170e6e008c0f98293113e27ac0be809901b6045c3bc8cfb08be26fa04cc17d0052008c192809912f607d412b8259129e0b644b241f5804602640fa89cb0052036c08b86f107660eac407857d0d2646744f789bf098a33520fac023013227ac01480db022e17340f984090f8222b44d5880f0d26115c4df40998052036c08b86f70b9a07cc348880f115a102404c417d8052036c08b817d0ede1bdc0fa8691044d07d606d811702fa1d5c01189ef00521bdc3b781f5044f026440741f581b60ecc1d58693233a33540b7829c82fb00a406d8117076a0e8c0be87610bcd05f601480db022e05f431383b50746179a0bec65f03e6036c08b840b08121dda014c02903e607d406d943b005e006c14b82268053008c0f980290b2e27a2014c17d004600a40f9858b13d105f606d802f003606d40be87d703333e241038fda82fb006c01781b500524c7406d811706ba0d6c0be8cdb1f121ba46c9820f1fb505f600d802f044d00a606d811706ba0d6401484c90faa05f40cc8cd906061f5c2b687a30e320a620ccc02313d105f606d817d20c900a60f983b507660e8c01482a881334c54126402d869a1e02011c1f3005e006c011802d033202643eb81f5044f06d41134243843a08847b8422781b60874742409981b60e8c00d8fdb0be6082404c81391b250666011802d01b6045c1ae835b0332336c66e86e92501066606d802f00360884106821d0332555c0dc83351f7d066606d811706ba0d6c6428f71190e1ba2016c0db022e0ed41d185cd2e9617a42f288ad0c3a189c4078c9919b1008e0f980db022e0ed41d18023005a008c12181d503e6036c08b801b06b61b643728199189658dc2a28cd92861066619280db022e1be437281f30db20d6ca8d832722b609ec64394a5033100b639b85e68047090c0ea829709920c74184952d0a8e0c7c19a802301b6045c1ae835b14020bec3bc402383aa54b414b831d066a0d4c0f980db022e0e8c00d8029004600b456f8399013251c418282270f0226cc1498cfb09a90e6606d85f286a7036c08b83a300361b8466e830501325c0219ac0db022e0e8c1ae801b06b61ba41858cdd013230dc10b8ca2863f090c0ea84c9052e036c5059451148e2602184c2970612090c34e96bb0cfe0c7c16b84d314861e8218fc0db022e1ccc4f9976912a10c761ae801b0c8a58dc2a84243863e090c14bc1f303ea166c2644243863e090c18e81f301b6045c39989150b460a5c4f9424383e61b644948242863f0c740f980db022e0ed41d1831f0bce24542d18cd719b2203a193c0db190a083c650432581b6))) (q (ReplayFast.packedGroup 6 0x2b43c284b908461dac9d78edc84a31ebc0c48251028e04d423f8367015a1f143e687630fa31ee40b888368ec71d8c3ea47cd826a11fc1e3900b097a463c7ba4251815a09423c2c1470a1e1e1469e95a31db11dae9d787bc8ec755c47bd8d3684a31ebc0a3825108461d8c9ce87d08ec71f347bd876284a3094476e876b008649b2128c3cd043a1d8c1288e9a8fab3adc1048d8e8f0b02b43e680ad1ef61e123e8cea329ae34f23e6cf7b1a811f1609a951d08691ebe0a38189026a11fca368143021a005cb9646e9acaa3dd221ad5110a1e05449aa80eb26990ece92090de863b1ba47804147816e10d41d9831d028e04b405690231e02370c8118c0f1ffd10d605b820d086a0c7605b87c50f5e051c18e80ad025a408c76e959b1a811f160a3831d025a408c3d783cd271240746d147c3841a35da3d7c0ad0f5e0f341fe881d0ff247bc3dec20d1d5d1ebe1e6820d07fa20743fc91ef0ee740746bb47598196044a192c47309f2479c9db4147815a051c192875929ae0c940a3865f815a3a820a3c325028e02dc056865f079a40cc3b9465f816e197a36cd1ef1d35197e0568e9b260e34c20a3c0b70cbe02b4192821d0db2051c76d959d1a7d1b6676e92e30ed5197e0568325079a4e2474d4455840e3ab2192c3cd064a0ff440e87f908aa08749d88f8288ab0c941e683fd103a1fe4106821d23de3d7a192c3252d220c9405b857708a90c963de83250f5e066404d865f0db10c961928f830f83081c7ea43258cbe0c947b2465f80b2021c1ab865e8f5f01bc81b87ae8f7b02dc1e687bd00860ff49b1881b0866434c9398d7a8f7b368c3d78d9c8f1b02b474b476780b2486a2f8c07d1769062695783b3031202dc2f880ad016e1d9c3c2c20d1a651d9e1e683fd1036200c8698059041a5a3497c93fb25161e146c145f1841a35220c4c189016e17c46ac95ab1e8117c605685f1076604ec8118189006e1d9ca6a8e868ecf1d9c10383251e351d9e043805306ae3c9478c865f819e197a2f8c3b30276408c0c480b71a8e081c6a4418983120ecc09d80b70be20ed41e6943b20664c1c6b745f18766062409d808d2046030c3b39307006e07848f692570f2202b486980890e6e15f42f88eaf0f863a6a2f8d1c90be11d9e0c483b30276408c05b8577015a1d9c22ad68b08a91d9e698957d1a6d11563b38d7683130ecc09d8189076b012cb964189815a06240618089076602dc0cc83b508aa1b667b583251d4d1156029804306ae1f0c067865f1d750ed63c6968b1a81062605680c3011202dc0c483b508aa34c4ad58e9a88ab01043e18752876b1ef474b418983120ecc05b808d2d160ed4a378f6c876b0ed47ee874b1aed06261d980b7011a17b40c484550db234c40df8e9a8db302342be80c3011202dc02087c31a6e55c469e44559a6606fc75741898afa0624b458d5f1ebe115436c418980b2030c04483570082062402083cd076a3f5c3e08d76876b016490d83b48f830764b5a47b781623ad221ad2af1af50eceabb831d1faa02b4b458ed6863b0c74abb843507663d041068f248767408c08a80b7015a0ecc3db8d2e8f7304e4a5d431d816e10d43dc831d015a3a1a18ec0ad079a0c7469747bda9ae34ca21ac3cd08691ee605b840707670ecc80e8d48880f101c71e4435886a0ff23d7c147145d0e8e1d193b68f4717042e483ef0bd20ef418586ff09025ba40dc4455818600ec22a96cd028a4e5c06a925288ab016422a47a1aae23bf20c4d27303121e1a3c7c5010d750c96983803b276649cc9cb83630f52434c3348795100e206c19293a68f1b0fdc3b08d4900b251bc6c188771036434c40192f925164fec3c2c1431afa10fc90647679afe55f46af46d38dee2fc46a943b59a66357c6a4946f1b0615f46be86d3028a53720a3c0ad079a051c3b3959b07691d9e1e68d37063a3a6a1dad57f1a61051e3b387850f1a0ed41e6814707f91e361038d628f0b31bc9394767a06e3d7c6bb97330e6e186c3b3465f8cbe595a3bac07f16291dce74d8e311a6d1dc61068fd48edf21dc412945e8edb14c4917465fa766197a1a9c3ef06a51d9e2e085ed028e4edc9fb85070ece1db41038f848edb17041f78399290e3e343c890de828f021c40d814721a649cc7af476b9a82437c7534769874a0e84393815b09e51d9e7eb84951fbd1d967088fd68ec7087469847619a66002c6bb475f841a35ea2e4c3ef0b911d7624183bc8eb302dc69d4753840e34ca3a5d7330e93081c75747379fba081c7c541bf8076306ca2081d9037d1c961228b2e8e37539c40d90d324e6389238ac5c10c364ad2386d2731c411c2e1068ffc8e0f00eca2145c9890617241de4701841a376a377d2731c5106fe01d83cd288206fc19344cb845a4bd4265920e8dd3002c82b46e78792415a22dc3f30b82186c9d5845a8dc334a468986dd811e15f236dc5c125091b667b5857d1ecd1b4e1e6975710ee4e5440d46bba8b601d2357c703260a04fc01996588d3f03c4279469d840e389a33fcfdb00163aea333cea700163e2232fd39721be4e543c84609802e4c022d5c8031bb24ac42d545fb87de15342f545f1a4e63f5a2f5c3ef275616de87683bc8b57521c1f78e0e83bb16cc0ee45a9840e3462063c0892611006e00d80c688d7006c23545a780365cfa2d2c01b2631168600d92368b3b) (q (ReplayFast.packedGroup 6 0x6fc37795c50cce0ff20dfc3c50b82054c2f680df026a15dc29f85450c36178437586fd292206fc6ef4401878a187436d4399863e0fdc09a8327078a00241b384290b7e0e64423857d2a3a02c4aa985971bba376c48b8dd708020af4218895c8b7f04d4ab8887a885304d4004831f1a3a1b84ab88d24857f10a408c9227057e0af42df475d806e4f9a386ce7507de11e4287884121663a0c265c81b236510d6004813521a6200c97c927327f6050c21f920d1c4510063f6857d2a3a143c21a80b12aa60b746ee8dd7122e21ac15e850912c10e660588de6863f04d418f84cb01b90c7e18f813500120f3470884cb1cda39a41cc8e710e1a1002265c31f29ce206c869881d0ff24ec409a87cc863f04d41fb831f0b9a132c6f2800b1c85132e09a831f079a132cacd87c4899717341fb84cb0f5e4e246ef431f826a002406f83cd07ee054c19385c10eba14fc2a2861b10fe014cae2831f1bca390c734808f2b4210047388863074a220697786f10bf51d7609a887f0eba04d4acd96911c8d21fe09a83cd0996140c1fd881d0ff24ec443dc8471a3921e609a95bb10e702c4380474d8e9a37aa435c0b11bdd219627c96168fdb02c46ed470d9036434c38647cda4e6386a3e2c20d1c350c9e1938e488f5f002c3e6475d9cd64c1c72146ef9bd24c1c6ef44cb9bca02c46914009826a00241e683fd1036434c2658135079a0ff440f879501624c8469544cb8dde37b21cdc13509950026004839a899756846ef439b8736132c99e881b21a604d48cd8700899704d46f580592d1a37aa1cdc3f7001604d43e683f7001604d4724933d1036200c4118857103a0e6c1e6835706d610fc8c98e450996386a1cdc0b1026a0e6cb3a95ba873704d4736839b0e9b02c4694439b826a0f3443b881d1046206c42b880306d610fc3a683f102b20e6c713474d826a0d5cae18e748d3b1c046f54009826a002434e8ded026a219234ec00928de04d41e695751bbd199e09a83cd1036568440187af1c8916ae00b93fe80134abc00444c38b8a1d721cdc5bd045a4ab42fb84710e2213ca0c4c5c32b2900260c480b100110da62de95608013002409a8d2b06d21f646924369826a037c69385ab06ce0284261844109fa0e6c20183691046495469645ab845a34621b4c51b0c4e199c43c8bda801302c40048135079a0d5c1b38d2b1a4634941f88159267a2074411882d10ae34642de822d255a031c2fb84711a2a1c44279926b01d61454a769723085a34b43f68d1a801304d41b493b7103a1fe400491ef1c950da609a8e6f2ae21f120c4c1890b5602c409a83cd1a5634942ab9193267a10fc1b445ab816204d49638d2a831306240588135079a34ac6928557267a4ce4411804f10ae575c11485f50b7a34620c4c0b1026a16ac69540df831204d43a680df0d3a5a4468b469d826a037c3a680b10d3a37623b1c17d2e9d1a76b458e0281bf0624718876310d6062434e850301be1d3409a884690d7062434e850301be04d43a68d1c90cb5a2c71447638e9a062409a957d0ec5217e72283991c99211e0588dde8d3b1d3409a869d1a3a55f40c440df81be544a34ec69d108e1d3409a945d00b257143a68135040e388ca8e82191c31211e058884690bb081c71148478e9a04d4421c2071bb521063f88335028610fc8b292f88d3b1d3409a821d0d391d363a680352d1e062221ad51d026210d23a6d1c10e9920fe9b688768e9b210441f968b1c22062495c8059043621dc9e180e1104608a42aa883510863eb47d385c107320fbc7d786190a121a6438882470e99210e0c488771036434c97c81432dae10fc70892b904363db49068842907f2104b45883e9087086c7b348418416086c74b80b11abd20fe10d82231ed520de28d900a904b082c6af48138c3a5032407c74716bd1fb608a86168f8b04d40048e428b57348c9db8473103a4ab468c4495a1a2446a1d5cecb2a3a3c1a17ccc01230906260c482f90fda203c09a83ab2b46345a1d5c09d026a204c70a85c10c36125470680b11bb201642d583aa892b027409a88131c2a186c2e083cd0f8a376402c85ab1c22206c7078401092a385a409c13528de02c46ec480f8fda0be409a8805a8aa384a3f7d3651cdd1fb60c483cd008a4a62333c6272a810c9e0058dea85f3062417c83cd007e199a17cc2f90312086c04e8327078a11843819519043e14b49388f7c864f088caf0422f879a21dc40d90d310064354260822f064d0be60c4803f05f206241e68667a6ca04d4a9b42f987ee51bc1e6803f0446086c33393630846546429682f9022a087c105963f1eb91fa604287db2b991f8637287788313062410d876b03111f761058f6c8fb354743ebcd190412346a3eac2191c7506260c481352e8d00261cd83cd0a060fec40d8357001257120c4c189026a3854a378dd9026a385405896751a2d06260c4821b0ed60622128c21b1d35062612881351bbe06243e6c0b11a391f162e6815308b51ebead691928ed7082c7af425184a21dac0b68e110f0b086c7c2476b826a1d8eb458e1a8e2b11fc09881e682db11e41f7850f02d9094638a82510e37086c7c14715a382094609a8e43026a094438d81351c22539c40d8e490e2a3912128c20d026a08747014189826a535c703414788fe494209ac0b7028e0f1c0c4813504a2408c3d7847f079a) (ReplayFast.packedGroup 6 0x165c0568d391ef63bca44fc0091ace3dec7ce489b8012382c690959d1c81225e0048891816202dc6f1488f808e0024a0e8de3016234840048047283a56ac72047edab024a2a3a7c2151fa5075e6fc81451cbd03b68d292fe8167002479380ed1fe102be10f8202808f011c0598009008e02bc62d868b040502be0048047015e224c3f640478b9a00243a7904b0856223c04e804506c220043cc821b21c2075c0238db6911f00243a785cd111e22440eb474f815e1d3c3f692a7112b0024444c20b1fa51d3e0578889016e1d3a444c00918b6080c05b82091111224e1058fee816700243a940478012011c059474f801201643a786e09123412c811804b0f7204b410181971e99222e10d8f80815f1734057888b111f00241058ff291171734057888b001222361058eb2911702c41058889801235e47e9805324b62f4243fc00910fb086c1058f6290f314a42b8876301d24dca43bc21b1d3d2106a9288768983092c5d08fb91745075e42080af0fda187c1f285c100b20f642f688791c8e349ca43803b0f221fdc1b08363274e438433481d7107238945b184c090f317043f683e50c3e21e243dc613038a20c243cd4870f2221e40f08037274d21e669193771a3921deb5e848b0c86153a420c841015d21ae03e88508eab1ae43aa870890bf1d549a34841817a1fb241fc2031067082470f47ed801239743f68e409063591c30947ed801247bc3fb90d324e6387a3e6c667164d0b0e2a682c30e111edeaf18db72bc6076c6b347af80621e0e20f80cc8ecb082410c8f628d1708247f7466384123f4a252c27304fe07e4b1b43c38b3611ac25240b384321ee410140af8786002405980af0d163b7478793ed0cc51a2e00480530d1643a429695e300a61d943a4c7491d351d9601d92fb06c502be3b280af2a6e014caf1803728721dbeba48e068ecb014c004874fabc61d3c3a9cf9b040e3fba3a7c03700e61e4c3fc91ef1f0202e61038fd2816702cc386874f01721d4c698474f90863762386ce9f0ddf081c75940b38dde02bc05985a91a2d1bbe36d80ab0dc3359c1038d788db7382c2bcc2071c3d0f0e1e18053001215e434580bb1bbe37a49548de48d173bd477892a91da915e605a85788cd710cc50c4667850644948a6457980a6002405685788cc700ec92191ec8af3398472092a91cb911861048e208787002423083c30af23bc46f280b91a7515e62bc80af0166348a2bccdb301563972230c461096e132c05c84d59a66082469a44cb9bb608246ee44b79d6608241014461816a080c1048d790156387a1e1c00906ce118425b83e5099602341e180b91e6634dc6a0811523de10cc30f85c110621352265c3e51bbe308c6128deb0866010c30f83c121d217045d493490a92150435c86cd0df2196c6f788331bce19ac21b89ae896f378c05b8d3888c30d9c23080b3015e2fec1f98d291a3a187c1e090e90b8210cc0218ba92692166c2a485410d9a1be423886631a5a505427d8d2488c3002405880ad1a410f3628f8186826b0f142e08c8907e657bc2cd4009879a3b3400440df988a5202004d32101be034400480e1841635da06fc3f701be026c09a80d1017d037e00480d101be0fdc11180e081bf037c00484b701a210d610f8e3481c3002c6a040df81be10d400480e10877082c7ea44358876568c06880090463082c6bd40df81a2037c21a82311b3910d643e8008854703242a840d181a2088c00440e5827a0d140c340dfa2d20022068c0e501a2002499e820b1036434c8cd80de81cb05b406880e505460344004933d0416206c869919b01623aba151c009022a300423f81e7024612dcb31416d81ca002409280d1001251bc10587b681cb002401e80950f3a207499e80d081c3049400440df81623aea06ac5c10bd1034606880d501be41ac0588edd1c2205b482f40df81c2035606f80d501c908c641f800881ab15dc06a422f843e082c7e6418d843e082c7e240df81be06343b79474831b037c070c0d110ee206c86980e12d165b5c97c843f02863f74906876481c30f14004918304163004622809108fe0ef47ee83f31d5d037e06880e501be0024974805907ee082c5448877043e108cb6b93c301c2206c6c9843f0452155486992f902864f4c31a900f241a184450296011801037e0a980d50012118437e86f70d9a12dc1e2805901be082c43b93c32a32038440e8823043e343c123852d0aaa15e441a81890e9e327c90484f52329039606884cb001212dc10f820b01623ab2068c0d1086a026c0048877278620743ce93690dbd034621a80d10012082c21d8ffe81a3034406ac009007e037c0ca822e81a3002460392e9007e016404280df032a0d5c1058a8910ee5b5c9e1951901c2208c40d8245048e1a2c11881c10a5e15e486992f901ca035406880d90f060a8c0c645bf84164002265c00907ee002c9644435801210d4058883f1dad10d60588009254e10a61058eb487371c0c2f14399878a53c2193c04323b10c7e2e0861d0c1d06fe3918884801306fc18f8009026a0c9c43b820d1036434c40192f927f6050c21f920d1c22388a193c1bf063e002409a83271c221c32193c1bf063e0c9c70884352bbd0c9e0df831f001204d470884350996217a0dfc1bf063e21dc40d88030736532433341bf90f20c7c0048135079a0fdc193839900a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398472e8e670a6e076c21586990b0a0d7a34ac6db04361a52146c0f504a33e0410d8e40841f03d410195551c16083c70f40f58a6a362c030828d0fda03d4a8e88a511aa094410d8bd51d5523566f48dd91bbe379c6f788c7808a14dc453d50707f103d63f680f50fda0a3429a8d8b1bd237646ef85372a261ffc3c48c891bde076c90e47ed8a6a0a340ae83c51b1617043f68703114e231c465c03f07a65414a8748c7aa3a1e1410d8f1b028a5d14b0648a7aa3a05743b788c71bfe39cc9dc881b21a6229c96548c7aa3a0f4c1fe881d10361fe486995131be2383c965822b1c052296381813d2a3a0574200861d0a360d34515877d0f02153c578871f277e52bc0c347ed8a6a0a34644815d1b1632fc3f693b5103a1e7460093608fdb0f4c45287ed04320272453c22b1c491fb61e983fd103a1fe4a898bd51c2d19c633886aa851b0a3445387ec918b11ccb6347ed8fda4a9c12848a7851a229c8b39536916b569c14748a7851a227e10d876a8fdb086c750428d8a6a362c146876f0fda376470683d307fa4d9440d800121a650cc70147ed914e37a46f782978a6e544c0ed930c851b0a341ab85351b161dbc14b8469aae2383a14bc8a710850a3629a8d8b07d60a5c2348cbf051a37647068df11c2e38141e9812108ea141c9c9428d914e0a32234c5c10c3a32fc23487ed0e3a183c2aa889f1bb238346f88e0507a6048423a842b2721227e02288a71bd214dc0ed858088d311a46ec8e0d1be2227c7024469879e30248198e6a852f32fc14b83d3114a11a4453c045117a33fc73548a59c6e40cc70247ed9ea21fb2234ce0d024e11a229ac8a5114e22d400885351c9d22d645388a5002222d430d85c12902004445c48b59bc238fc704804507a6186c1e285c1116a1c0c54585e0914f004445388a500222314467803f0022170410d8e9d07a6543c10f852d2c8a3dca452c011118e3e3c00888a4918f004446588cf007e231c008821b1195234eb6a9080919f086c7bf48cb9bc238fc72896d11c11231e74e8cff1f2123166f08e3f1caa382445ec3d3206522e610d821f1ee522d670482191c5d22be8928610915309e422648a79f1e229610d8e4e913f04841d14891879e0f4c77346178796185a441c5c11026187437c8ba9062e0c3c38c952690ff08ac70f480d827a5962404c81d105a2192074c0e9051d1fb67228e0f234639a46fe842b008a462a3a9d211019200c230bc3c5028d11a6021843323de1ff487a86171c2e48c4b358e0e828f04c40a343b3869a147a1abc61d0df2355214bcdd9051b08646ee41ff8a9a44c2059c5e326624c3a023c73d157d01061e2847f0b35004600880412046507409d8046808302cc1468009008207a670f82092a3a080a059c28d001202cc72f4105824237e2059c28d00120a5c1468041001230f400880b11bc602cc6fc847f0262079c0f48105040611a41cc4105851a002441940b380b2021c004835708ee030c0a2928b0f4e1eec0828e411c3e010c0ff4011802202ca15fc5c922b649c2008c28d00120f1415f801108fe165c2cd8e9f11220eca008c2bf051a002440480110ea602b474f475390120a3415f80110b820f14046854b015a0ece0048d391de6014c1d9444f871e2b92008c00906ae378c7058d21187a37e4029803908b6022473091ed0f26004470f42bf878a0a3400482bf0b2e1d4c356844f00123dec6bc4441816e1b6a15fc5c1078a0a34220808d0a96002415f86ad8d5a3e7215fc7ed057d20261468753816e110600486da86cf108c1cc42bf80123c7c1038f26851b00241b3828d0166220c44f887f057e11fcb4f8131286e079c22881e90ea61d9c779844107162ec458792cd160e43f466247538012087c105820307323fc4234c42308d114be1058ff088d3016400492b11012203441487ad24e63fcc2348ff883d311fc0ca83c50b82186c29f85450bc207a4b2286fd0dd658bc7ba42bf913e220c05980090b8217b4297853500123bcc15f8ed48a6b1704452452f913e02cc004821f0416080c09e87030a5e00fcb2c87f72bd23fc2297c00920921fb479d42bf80123bd46358c670b9a3a34b0a875308ee4d84437852d0a6a14bc3cd9645219e53f415f82028fdb01643f648a58c360f6610f83d8913f02cc0048895aa3a02ba441c0b105191d9e77a86991df51d4e004961514710f66a408202851b00241ec828c8bd7436c13a934687b3014c90d8894851b082c6bc41e98d220a34143868d191a07a453c40b982b62182059c0090166224c02040b38012010444488830083011c00480411cba50743a940ab8b9217aa020c04101561d9c02383d9113e02e44528207016522961e4808d008e186c2e0800907de17249d583bd0902333c8ad85e4913f011ca0e80091f0102e602383d90792507400485970172227a1ecd41d0c36170400483d92b3a226c3d392731af1226e1e487f91d890f6602c83d9001247bc3fb941f1ec51d9e0048d210ece3902055c0b7008200240558e40911f13ec73340ab80b20f6470f929b28650106023861b0b8200244478e5d1de250747cd8041208e02ac6d990e10f261fe4955889787921792447c009111e226c44b88a7015a3a7c69c88a51d19229e44b889b111e00247058d211bf222960ec80c301ee57748f18076914702c46f1489b911e002444b889b0792) (ReplayFast.packedGroup 6 0x4d42e6815301b20a340d080d70792165caed85790f7200cc15f83031a9a101c69b43038a6e543c8ec83d30a0e351215fd5a51b41035e2e68153051a04d406b81a18792170404683ef077a120430d93ab057d035e09a80d92bb6035c0d085790f8200e417a853711be47620d0d0a917aa415206bc039026a0f242e0808d051a0fbc1de84710b2e0364aed830307f2077ca2184991dc23a2428386bb2372046c006881d103e20b43e5879509361274b3d86cd01ae54e429681a0893300e4ad243f987f23b6c834805111490fe68f787fb103e4ecc8dc8f10860703d409a80d9051a0f242e0808d07de0ef424085c90b9a054c033954f2962159c32d86ff0bce17fc13884e511e10a3609a80d92bb60f2407a8011060636fc1fc8da91b5611cc1468dad24e2300c6cc852d0d9a174a146c28d1b310fe607a813501b2576c1818dbf0792023491d890307f237047648d9c87f303d409a80d90606576c04683c92476240c2388dbf0b820fe49db881d105a1fe44798da1245e10cc29692fd093123ce1468749840e35da1fccdc91d92367a181c13501b2576c1e4801100721d24181907520f60f3c28083f920ee49c49ee903a87f300e40ef83f9103e1e549d388c7815a3b92181c749026a0f24008830324e214b447f84051013081c7e843038e9200e409a80d92bb60f2400885c1015a23ec40483031da51d2609a80d92bb602341e4923b120603d43a496c1015a231c01c94431dfa461c77f4749826a0364aed808d079248ec48180390b8202b44048749183e277a404c03903b2510c404852d11e520262f486cd11e614dc78384331011240e1f585c10c361584af740d981b224060088250901320249db48ff840e3f9247dcee7183e41f206cc0f501b2210610c82071ae9073604683c924760fac2e091cb0c360732248c08d079248ec243848907d6170430d8561275657bc8ad84912dd514ae8d29497059d124637881931969067e04683c92476121c244954f0c36456c99840d9826a0f2404680d91082172407a852b0c3a186c0fb95e3086e0e54579849116021764384867b15f2067c5704491811a0f2491d835d15ca23ec57b849105ce081c7e248fb89b2060457a8459142123e60ad872709d91d163a282df1b2d14ae06c8579026a02341e4923b07d603d42e0852b03ee0e54af18afc91ab235457548f7949229645258a570e863d6a420c0d9026a02341e4923b07d623dc30e861b05862104a9c48f78af2036409a808d079248ec1f585c10a56036409a808d079248ec420933091e30e548dd452ba39607362b0820f039a20c21cbc5ff2961083e1f585612e9a0e04361971a81b3036430d861d026a02341e4923b090a03d42bc83970a56083a463ced720a6416c3c7c0510f1d14ae01c88c72d82510c29548c7807223cc29b88f0872f0e5c107c8c72986083a463c21920350e5e2428039072e5b04a218eff1e0a231c77e4397807223cc29695390d9a10cc1cb93ae91e74764a8784f90a0e0f4c78640d9826a17041e480d911e619dc2f348f38af204d404683c924760fac2e093ab0b9a054c06c8cb50a4a0f24046923b090a0fac2e0848710620d6e144844d2b4d036609a85cd02a60d6c1f585c1275602341e4923b090a03d4b758579032632d437886790cf658740fb95e31612036457148f1824e47bc9d98eca8af302b409a435b87d617049d58135011a0f2491d84870912121423885cd02a603d42f295510a5a456c33b86cd196a1494309822928460d6c2bc925d0a570864763419387d6159c295819310610d6e2e093ab0b9a054c2438cb522b61494309822911e20f4c028809f0f4e1ea4416879521e641741ad905491e33b5c1928ed88af31b343354135826a15e4476c87d1c1523a619d934691cf48d490c807491cb32d491d48d596321ce458d48b98f6a195a36ec067252d15e609a8535843615e209ac0110b8214d446a81351c121b7430d948111711b7600888d5026a3dfc00888d501ea04d46b2809d1c1200d429a85c1071e07dcaf1946b15fa240474e861d0afa0fcc7cc8f930a020fe41e7918515ee207408a84b10ff2596209ac8d50a6a17340a980f5026a345c36e91cb08b608a47038dd900760f4c02893d5013e1e9c86987f91036481c9cb46dd8a6a235409a80f51a2e027470385c10076307c6ec808f0afa383c1e7950f0a5a1b74b228e048dbb0824701413591aa03d409a882485f30f3c1e98d6b0dba34c209ac8d50ed603d429a88d5017e00d42e681530b82023c2be81350c3a0be438196452a9614b440e950f079e46cc7da42f98afa00d40ae8d0f11c60f3c28082f891c7087c6c74135811e15f4aa783eb078a17042f381350ace4802470c371229a521246ac0f5043616a429a85cd02a603d446a845b017d235646a95e309fa531a46ac8d5043614d4047857d10b914d607a853511c2209468b48e1aa6e14d48e0959f1c0d237e2848f0491b74dac8d848d789ce0e0229ac5352a6d134621f84d08a6b14d4ba448d581ea02fa452c5070d750c0e18193a890ef0114aac40f5816203d229ac0452b490a5e1e285c10e06232a146c0452a2a497a128c2511ee608247b042518432081c7e040f5816e03d2107c2191d8103d607a85351b160184146820f114a094443e8d8b1c16398414b8e668fdb21dc6f1428d81ea1a5414645859c16)) (q (ReplayFast.packedGroup 6 0x5bc40b88dd0e7204745568a7705be2a1246ec3eb0bfa43ec1c048178286365c46f88dd067603ba2c1c2031b2e100c40b89010cbe160c481873d0e6a2e2a481cb3b048e2e32480ca5d048e2a0247fc3eb088612041c085fd09e50bb684c82ec831b1404283818d1cd123ee6cb8d0f17d5223e39c888e8047252401189d691e75b8c478cac3158a2b0246fc2031b2e142439c44838906563246bc3eb0bfa5c241c048c7a4ce147a45fc3eb0bfa235a39ccb991ada2f9c39c8b94914f2e3c5ca8465144122963499542911f0afc6cb487787d6553c20947e18fc24a243bc484180c20fac9d5883106e212523e5cd8f19221d3a176c2ed2d7e2dfa176c7cb05da0b8c5b947cb96aa0b7c5ae47c1859614aa3c7cbb7174e11945134765843e387a3aec2e116e91d3e0c68e328ddf0d045c344e7aa4252bc273975085d75d4411d861485b70bac16d8b568db3164c10142d9ad122dbc16c8b808b27164c6c746bb8f021c64944465fadb65b6479b811f2069041608282028ba70a3c19bc3950a65048632c812103f109b61f581290e4e0c22094c33b066e1852090d0c704d9047608e81211ce10476094811d1ea9164e3c08d970a0248b22bcce672126314c8284105ac52041472e45599cba223c72f449b996a043224cc74f1c8112461d18c9108663cc222fc5df00e245042a680270361117638e85150efd113e0bd8bb4880319e4aa443f997ca2f8439e8b928243048470043ab875629521f3cd8f1b2e140455443ab95662aea184c3eb0c1e0dc42794303919a22fc22f888685eb0e541bd412785ea048c0938e7085e30bc454f42f997f2164c5b082e116ed0bde17b8a3920c63c8482d42f79cf2393473884051a590bd654b82f115010afe17a8b6b05d62e5a0efc2bf03be39a451c905285eb0bdc1788b5c857f140427c820fa0b628e473841df8a0e39e46299062839b29ac17b8a9683433b1c7608c531bb904d622e85e281eb2a6c555846514190366a9090ff237500ce019801101b23f84019801101b2081c7c740d9826a03d404683c9247611f42e091a701b204fc3819645033f067c16a819f04ea0ca488e8316833f0c5418982a5223903d609a80f5011a0f2491d819f041e019c0e6419f8c360fac2e08561229a02341e4923b090a121c15f828104fe4f8a07ac19f01ea00cc370419f806606847cd809d0af23a7c028819e834300cc2bc80390dde081c7e982f51fe5067e9548f8081b300cc06bc765040500ce2e080d70066186ca4080d9120101068c7870e8067036409a808d01ae15f400885c103423e4c1e78041260a5914019852d2a1e3dfa020c0d9002204d404680d70afa06847c983cf01ea3594af180411d3a067c78e81450eb9067e09d847f03ce3e6401b85012e3a100a020c01101b203d40d08d65026a035caf181f71ee60f24020859b1e3a0d740cf8f608343036409a808d01ae15f407a80110b8206849829645006614b40ef95452a1e36620efc5c12c8a14b498280332bb602342be80ad112223fca878ed30f1e41120d0c011026a035c06c808d0afa15e444881df206606820efc219204d068600882192025067e15e844e81b304d404680d70afa17340a983c90b820fac91d847b01b2186c48193ab0ab2100206cc13501ae17048d3808d0afa03d406c81a1260a5914019852d03be02b4af1819f079e543c78d96b51d35077e17c950f1ac5068607a80d907f204d404685c101ae469c2bc80d90afa578c0cf83cf03423c6c74d94632391068604e95e30076510c18182091d2d067e7c287071d45036607a813501ae02342e0857d01b20684aed93052c8a00cc29681df033e1d220efcdc91ba2229c6d041a181ea0364420419fa066081c1e78d7c81b304d406b808d0b82469c1f5857d01b20b5c9829645002614b4056819f03be06840ef803906120f3c1038f252d6a3aba184c2071fad0686764887709ea15541308bb30701067e01c85c1234e02342be81d9033e3b6c82e83091e7d067ea21950f079e0eaa06cc1a1026a023406b857d01b2067a0d0c135011a170406b91a70af200e42be81d9040e3ae479583092009067e10c82071f7d036601c85372a1e0f3c10c8d8e81af04d400880d7033e03647c895db1f3246e440e87f923de3dfa06cc135033e576c2e681530792023491d80d90342240a06cc0d701ea15e406c8d691a620f4c9c48d6281b315e406b809d026a067caed80f50f7200cc06c91ff28863a8206cc0d90ff6207c8dc83fd07a63aaa06cd1ef01b10a3637f85e8833f004412885cd02a604d41e4828d0b2e0f9c0cf81cc87cf035c07a83e707f335841048d5e87cf035c04e85792bc60c0c06c82090076510c74b43039d323dc401d8c1e851b03d414680d71ad235ac27c8d61026a02341e4923b08e24edc40e882d07ce358a146c1350b9a054c14682bf833e12440e6419f811a0f2491d8067033e083a146c13501ae02741468f830076307c32f428d8af2035c04e80d900760a349db881d183e1fe436c428d983e3a8a06cce9b006e307a06bc135079203d400880d92bb60a342cb80d7057e36a46d88d4f0a0e573c6cc42bf81ae04d42e6815301b20a340d083c90b2e576c07a801103ee0e3c01c82bf20ee40ec17a88c6857f02b409c83f903be530c526811b1d15035e06b80d9026a576c07a82bf1b8e2f546ce42bf81ea) (q (ReplayFast.packedGroup 6 0x17fc299803300f6229403781fd02ea06540bf816b01f6434419e80e7154a0d740f188612131039e07385c1003209ac32190b52dce080209ac0bf02d60e5a093c0b3024e01ec0198175026a2a9403e8a92824f178c1f585c1275602cc0ba80331f8e02fc487816b0fea09c411b884b024d0366059803302fe0364378898b031a01ec00c418d806602fc0b58271046e212c00c40d987d6170430e93ab006617841d4818d00920184922807d0a6646ec073818101b106361f580bf030205ac03382710efa1e0430582b7070103663be87810e3e475a059c3eb0066170406c86cd058604540a0817902f602441e680b30bba165c50f854d08e2317c00c818d00fe1d3c84c972a831b1d3c47d818d08c21a2c925866288c3100c40e879d105a1274230920b086902ce16181410122059406c80330b82136402480b1016607ac9989531037200ac49640b38066050449d953104ea4a8c05944d987d617049d582c302ca050406c8033017e1b7449482370fea136432c96a90166005ca8144d980660b841f585c127563f1c49d867b254656a21e6c2c3028202440bd816502f203640198fc70b821874af986f10dca48c41e6804900c202c426c807f248a46ec65a9119125913667e383eb0b825c3c65a865b0a561d621e6c17b02f21874af98165028200cc7e385c1017e24a4a7c971505c317340a988ad187a4a9c67a42c381b20fac019884d0f8218748a88903009207ac03f9531288e06e42fe802b05860bfc0c2816f02162a9447d8a7b079a0b845368a6f0e7629ca1e6c2030a122a3a161c5c101b21f042ee8033109a240c02481eb2a6206e40138a1f00c201fc8dd83eb0c3a0f3416184e509b2061a1e6c7c10c3a03642ee83eb0066213448181eb00c201fc45281e503fa165c49f83cc8e9f080c6c783250e9d240e2ee861d07d602fc883808f1236166c0c38159029a0b0a3e0c84d01b2240c03f80b1006601240f5953115262a94048924526621f02481c0d9109a240c05f82f12e5e1fd4883954d029a12141e64903909a03640198fc71206012403f977111bb0fac048924511b9240e06c83eb109a00cc7e380bf2e5e1fd448182f08f971f2c101490391ba053412e810a909b03641f58033109a18742ee801922621534478c015004e06d2426c90301b221341f585c1127654c4898827704ea1ae44788614920700cc06c884d026a0fac378893b18aa54c48a4827704ea02c422e88eb0476061c3aa92fe91e302c411d4135a54604d246ec5c127561bc43728cb50a5658c2426c0bf01b20fac2e080331f8e4eac49487f5024f049c178c3952ee1049e0a6954d0216121c35e825d109a16aa06cc3eb006623c403088a50bc6187406c814102f205940bd812703d601fca2385ff0bfa1c5c1789181039913b65c2824716690bc60488049034612bc01881070679073684c888e824f00cc0938c550031049e0a0861d006654e49518113234a1c5c84c873911f503662f1861d11e20184019804900de0fac0ca85c101b231540938aa509da020c178818502de0a941a895b5065e18640e681e289db018402481a300fe2ad48dd8c7300610bc6552861d086e13b4178821f1f910bc61788a8289db2a941018d970a12100c40e882d04c617fc5288f372036572c81a426389da296c1228a4a824f036462a85e30c3a049c0c2816f29060a9489d831b06a2190c9aa828527d5049e06c8c550bc618741f588f104c601fca2385ff0bfa049c2c1c58317162e244814583848e240c39e8b3889db091c531874314c9049e0938d9684c7036462a85e30c3a23c447d8263030e237439c81512131098e30e80330a3e05c4951972281b3178c30e88f1127a2a9406c818502de24ec03f913f22521c5c5ac96e5151d073684c837109d9036649e8aa511e200cc2f1861d03fa0fac03088a5127607540f5807f03ca511c2aa85ff0bfa03640c384f5039a160a06cc171059a0364131815b1b2e5b94b30493d91e200cc2f181fd07d60184452893b03d601fc0f2893d127f053c06c493d809254e4a8581b892770064019493390c24462496c3eb2466044c8d2852b0c2a0b2c11d492ba86e24ac0c3810f0a3e4694184492b886e05c40a893ea88b3283c54e845915451f061f58061114a01242e0943701da16acabc81290f82043a076c3eb021a0444919916301d924a61f581292ad1249e5438a5504922982492d1a5292e245a47bce7f2152470484d48f1817e178c30e806707d6249447b890711e123de152816f2b6a09c2478cc55017e178c48d861d030e05640ab80a7029a2a9416688fb15d223c439688f70c7e4a0a478c8f12cc123de2fe8a51048a23da492c0bf0bc6019c1f58907124906360c686630d164a9c2ac4925817e178c48d861d123a24860b78397872e09c248ec18702b2029c0a68aa5059a098cb728a5f048e2a1248dc06707d60e5ca16480f96da203c5b44919adca2f8a3f9d6e517261fcc5f2491596ce286c2318b6892232a5cb058a8085bf054c4568c7d0406065c67a426384c6299c53882df14d1243e05f816b2ad120e61bb8a248383070441c490d95ce2bac58b8343163122664d289d308ca2262484c3eb017e019c483c39724f524065a397131691237603088dc902f0b340ad815509060a3c32d84432b4d078e5278aad15562abc5df81e314bd047684c83eb059a) (ReplayFast.packedGroup 6 0x178c296909921fa48b40ef40b3816602dc09342938bfe13b2093c0b30792023491d8033204617042e68127025a0b7c43b829309020b2a149c395024e0a4c2ec861d006602cc1e4808d2476408c096835d015a50840bc85490a660a8462a86a705f209d4b72823b09d90a8629981270526176430e80330b8202cc1e4808d2476408c096835d02ea02b4a1081790a920fac14f826b04f209d4083823b164e20e430c429f85f25b94447860309d90a4e01985c101660f24046923b204604b405683eb0096173409382df0a9221dc2f3854d2862107c9198417083605d4a1088511092185411d82750d55098e3019679164d049e05983c9011a48ec019804b20460fac2e085d10bca153430e818d02f244c4b978b0f26a606e446b818f025a5084056823b072a28b4066972b01b2039e39d944e81b308247978d851ff2164480140cd8406365c28484ec816700cc06c8049016615247e380cd2276039c30e85db0bb24cec0bc813502fe0614552812700fe06c4013820124760d745ac82031b2e1424b71412780663f1c2a480490bb604d403091bb010631cc0d28a5281cf033401980b30a9220bc01980b301b21524066913b0b820fac670817f016205bc0738aa5030a05e413191c308be049c5ac96e11b2d098e01980b301b203342e083eb19c205fc0c28549227602c40b780e7154a05e41a7826303ca5c4461888b7056d098e03080490b82020c1319245286a005c4204263886e5b7a076c3eb00c22294024924500620a4c91d40e7809215247e385c1012204d492283a5056e01fc07640cd81b201840198049016615247e380e718aa09acb118279086e03342ed813502822a9408381a1919a22ec2328886820f15443c1923a819b00cc03080492c4610dc2a4826b04f231541f588a51f8e1704066814102f6024409a85510bbe032c1e5810709064faa066c0b1006606ac03080492c46020c2a4826b04ea09e41ba8c5504ae0fac45282e30aa2068414f8aa5019a1944384823b04c623ea14fc3eb00c2229401985491f8e170465a80cb1255068601982e304ea09e42968fc707d6117408e8aa511d60334328841f05a2169c11d829f154a080c0d08d8f04b212440a28f34823b032c1e587190fc1039e06c80610066012405985491f8e039c30e85db0bb204d40a09337057e06c408e8027030248ec150835d14e90afe1f580490c3a4cdc7e385490bb604d42ec8061034a01fca2391bb0bfa31cc15f411d8bb2176c30e81fd07d6229401985491f8e170415c81b1023a009c40b88ff05971724a1842bf80620a464c388fa81cf0fac06c8061114a00cc05985491f8e1704073817515e201ec03e818102d614cc8dd82bf1862005c22f90d109365544430892505210afe22e877f1f621c7c86840e781b202c40308033009202cc2a48fc70b820afc073814102ca05ec0488135248a0e94076807f099246ec49982b681db024400b892c81cf00cc21b83eb00c222942e08c3105c603b40f5807f0992511c8dd82b7083a039c88c8c7328621214165810e81db00cca1a806100920fac2e08083002e117c418955106e203b45528458857f00cc06c8049016615247e382bf028205940bd8135074a177c3c0877d146a1c6438f801728cd0afe06c80b100c200cc05982e318620afc03f8b05099246ec22e911885c7024416ccaa511910afe0199435086e0fac03088a5009215242968fc70b82020c00b81b11062009c1b882bf0bbe1b942fd88dd05a62a9453a82031b1e06842489571202d0afe1f585c12aa203b4210892505b10ade1f58061114a012404191bb034a03c4abc411d8a3e04740c342a19b2e23bc10088de85230bb436c425d94ea080a09ac3eb00c22294048924504b9036601980b30a923f1c2e080d903fa176c43b825d02822a9409a913b0c3a4cec0198fc70a92176c0fe825d0bb202fc0c2816f00ce166c1e187b311ae245c5ac8d972dca5b8a09ac0b301b2176c0198549026a09ac0d381af04f202fc0b3c08f00ce1ebc2cd4135816603642ec861d017e04d448d891c81b3059c0bc80d8846f111c07941df85ee15e2093d1a505d503660b3811507d617049d58033016615242968fc7017e05ec047806724f608dc1708141196a169c0938c550aa2036408383cb09061b640ef8579245a126451c855883bf077c91682f6824f02cc05f808f07d600cc7e385c127560b842a48167028232d42d3825d125205ec0b28291057e049c8d294f92dce4262148c0b3017e023c1f580331f8e17049d582e10a92059c0a08cb50b4e0974494806724f605d40bd8165022a173410182e3234a14aca7c96e70ca20adc3e582a10d4e245448c82910cda1fca171c549196a1704ad4836d0796005c96e8483056a164a00bc0172ad50b66326943085875cbc156812082cf00cc05980bf05c20bc404783eb0b824eac2a48fc7196a0534aa685a7286e04348d28167002e00ac16c8c5522760b0a16cc1b1056a0ab4161cbf50ef223ea15bcd972dca2464b828be084bb0244472420180c20fac2fe843d070107fe8f9820283c716ac085418d8bba07fc00c41678a561b141659751223d049e16c8b7516be0b8c5ce40e7825228f206cc7810eee059c8d281132aba09741a340b3806602cc093813500f6036457f801881b302cc06c8127026a018403e91bb160e06041f594470bfa)))) (q (q (ReplayFast.packedGroup 6 0xa3215fc0330166007c1708337057d0b8617a82bf87d600cc7e380b3003e0f24170801306660afc198891b017d0cc62e093ab0bc61bfc68642bf8886569c0fc82be85eb00cc059826505ea465c0bd833285eb007c01980b304ca4d4c13d83c905c2004c7e383eb0bc61bfc376865b08860bd200fc013006602cc00f83cd05c2116200fc33300260fac2e083c90bb6177c17093ab003e33841cb833106ed0e5e1a480b2803f0fac2e085db27560f2417085df074a0ccc009801f06620db41bbd0ff05e90db6094872709e50cc61f585c1275600cc26e844306da1854a1883310905007e05985df0066099418b830f0bb60e941d485490666004c7e383eb0b820d5c097817702d243f41ca82b9086e0ddc27991bb1402007c210437787d61374639860f06ee1322199c013006602cc7e385c106660e5c2f285e903fa1bfc376845f08c321dc32d445f87d6110c24084eb143e13a400e88be88b3117c05f43cd98b600ca1cbc0b30066316c19980130b820b8422c83cd10ee00cc1bf80b9072d117eaa783c2879b00cc1f585c127560f3222cc03304f60f361e180be86ff12041bf4337855a54aa199c3c900260e941998337017d0e5e1f590ff06da13ac45f84e886db11242e9434f90b62c3c00c4337a4d6180cb1d4333806602cc19983c905c2004c8d583a51f8e0fac2f186ff0dda196c22195a709d623e40aa828f04ca4d4c17a40e984ca069c0d780e8866700cc05983c905c2004c8d583a507d6043439387232862110cad384eb02aa0a3c1a480b30066004c1e482e1021a1c9c8d587232862110cad383eb074a13ac0aa828f04ca4df42ef9638821b176c1d283eb0b825d44b73861524d6458a009c0330166316c0098033016604349af83eb0b820b8419985e90dda0c1cb7c806900310cce01980b305c2004c086935f1f8e0fac2e0854906661bb403885d9060e5be49d582c30362183c32d8021004e089c17a4333821a004c9a48133924202fa034c2ad0595004e059810d26be147c0868133006602cc2e080690bca17a40fe86ed00260a362e08a1f04c7166c0b3c08d017d01a6059803318b602cc086813300d24d7c2968126826700cc0598fc70b820244099923b10ee121c24482e1196a50c41464069806602cc086935f0b82059c2f285e903fa1bfc376829504c648ec009c48b0c96106c1ca91bb00264d4c03491cf04ca5cbc89b4263802a009c58581b52e5e4d1a0b3c033016604349af83eb0b82059c37680710bb212949d58333286248ec20d90d7006601c43dc80be835b547c1754167821a00cc059935f26920bdc91d8549066e098c19e82d1035a069432c8166867b216c353830f04ea1b2416a43378066316c05f4333a92a25f217bc015004e15bc47741a985ee2aa2086c03301660fac2e0810d0dda177c2ee86f903520c1cb7c80192ea20ab40fc41a98166043437c85dd079217040d49347125202fa17bcabb0e8e2a1a0d4c10d01661be428f81a8857f0e9495184ab08410a5642d9177003106a6059810d07d617042ee803307920b8437c85df074a06a48aa82cb00320c2cb099099046f0fe41788aa8835304342ef8033016609949a983eb0b821774a9586f91f8e183c84c81a88387141c2808ffb041639a20d4cbb5216e0bd2090c12118020a52090c2f10a0e14048958dfa821b00cc05983eb0b8204840fe861d0bb60afc132810d10ee06a42fe832f2df20bdcbb186510cb211320d4c5c1024200cc05982bf021a0bec43b826504ce176c0fe83c9074a3f1c1f582cb0d964a8c8e7865b03fa05fc05f816f04e208dc96e410d8242187415f80b3006609942ed81fd07d6043434785fd140a0c4c17b81a92e5e07e4bb181c3025e31ca17bc3eb239e54ba086c1210c3a147c0864183a9de53a2086c0330166048430e82bf10b617041f581fd04ca0b2c16885db25460f241d2890906260aec05f810d05e2060c17142f1ade20bc2086c14d02190bc66008e0085db2e441258b1085c72a9c5278a85155618e455642df866655a2168c73910da13041258d6d0e822e9215fc1210bb600cc00c82bf055a0cdc0fc42cbae5e19640fc90c7038a186215fc0b300660c5c09085db26a60f241f58907017d0ace0198317061e006432c82b3025e5cbc16a865127d5060e0c18dbf057e20743ce82b5241600ec72642bf8dea0ff41e790a7254e39e215ac79d0f76025473892291c01060e2ac820b25ae3f4a090c3a5075200cc05983eb0b824eac2f1812104ae09940d381af03060bec1828ce121fe00c417a8c7302de043a0c1c0330166178c09081af034e099412b852d07d617049d583c9074a0ea40c182b5056f1c6438f943121fe00c4064841d11690ad62e080b300660e941e485e30a5a04841328183140a216c18981150a3e14b40ef82a1a13248b20c1c3eb27565d4430a818329161de20c1c25710b62fd40c181152de20c4c2bc8331051e50dc24f8dfb1aba10147ac412783be127cb788dfb18a63802090c0b30bc614b41f585c107920b8409382c32e5e048418b830f056a04540c18a0502f61e020c1c7790541049e01980b3002e0f2417085c1024e0d141a4834d03062814a56418387d64eacba8828f056e05cc0c188c6856f0e5484c8bb4824f02cc18b812f061e049c862817b0ef9049e05983c9024d0a865fa81de824f0c5c0bd8317022a) (q (ReplayFast.packedGroup 6 0xb1c24140818092555c5e183eb00c22294868828f02aa1124933837b00fe4a8a00fc081003e00cc009804907d60184452800501662f0c0f59557068a204c84c851f220603b68689711086e1e3a040c0b3000a204c28f808081d3099c37f8682810300cc7e380b300260fac03088a5000a007c074881321320202074c0492aae024409780e904ce068c65a84af058a053c08740e9825e0124aab81b9062e0c3401586ff058a126c0a59578810303a400f8033002601241f58061016602dc002881301da0bc407f81a3020600c4639837b0102561a081cab50616230a07fc0330026012400280b30372009c00f955707d601844528fc700fe511c8dd80ff0dfe1bb432d82270bba2ed207fc3eb0026007c03f9447000a0a4c2f140f58b824cc409484e7084103b60098033000a2f0c058801f01d203b403f84ec81db0fac11d833900fe0fe42ff944681d3007c059800510262c3a011c1c30ab2082c7f884fb1fdd007e019801300920fac03088a5016202cc05b80052aae2f0c40981950b9a17b4a9580192546216c28f9099086e007c1a2914905f60c1415f90d1047654e4088816f092a0dc407a82f101d2008c34b8f5301da091458881c1162503b656480ff165103a634c8023962e09145a2401f8066004c00280b3009210dc409851f036a009c00c885b04ce0fac03088a52aae3f1c2e0801f0bd248ec376865b083621ac1bd401f8066001405992a32a56004c024955717860fac03088a5074a007c0978182803f001405988132132147c00f85dd0519007e01183a50066004c00280b3009210dc40990990a3e006442d826725460fac03088a52aae3f1c2e085cd01d2281419c831302ea007a074d0990a3e216c05b82d105e20bb41718301121a1b2c32d842102ea0184041837111ee15ec2bf8bde8047004c019804901660014aab83eb00c222940588bc30476434440990990a3e006442d801f886e2b5c453400580663f1c00985490092007c09a80b326be00442e680e90d4e0014011834501da040c0a98c13115a33d463e8d030a0a181a081c3eb00c222942e0817f06fe55e450f8155004a499a076c3eb00c2229402485c12c6e0dfc50f8437030a05bc01292d117d213ba011c033016e3f1c2a48049026a0fac03088a50022173401180ed0206054c56d8c12820707941f58061114a02c42e0837f143e009408186ed0bb250c4221836d092a138417541038b820fac03088a506fe287c01281ab26920c5c187817702d2499c47f810c81db4d7c2e0963706fe287c0128027036210dc96894310dda120c3918301130e0bc4455824b1165008e01980b71f8e1524024813507d6018445285c1004606ac0f280ed03fa176422f837f061e50c405c8a011902112488f40ed806601241f58061114a3f1c2a48135016e008c0d281ab26be14b42e085cd0bce1bb40768025077225f405c82d5061a15e403d807f02ca054c933913680474d7c2e0963706fe287c01381b1086e008c2ec845f05ee50c4178848306025b7a011c5e712fa0c2c17896de800b00cc059801f26be152400980e90d4e001428f803307d602c41a280230bb24d7c08381ab020608043ef8ce2820700cc9af9099034a06ac1f583450162008c2ec80b7295a3f1c2a48049026a4d7c17e810313ae274c4ed88c30e6a0bc2083c345006601241f5806101624d7c2e0817f213210dc0bc816f004617640838899034e512c0184107809258dc15f83eb00c222940589435002e0c5424a823b140a4e12011c5c1035a179a002c0b3003e4d7c28f82b9006602cc00f935f002642642a480e90d4e06542e685d9000a06ac0d2830f140a1ce4081897513ae276c3588022820748ec36480ec800b176401980b3003e4d7c00990990a9203a435380b71f8e012409a852d00c20c2491d820108e21ce417a8285020e42641878317057604542bc8403103a1eec15a800502063d64ab88f4485eb01240308fc70a9204d417a84370aa2041c88c80f910a10c264ba824b12150bd60d8830f004e0b54364923a857f0fac03088a50a66434404142b9806602cc00f935f002642642e085e70dda0ae40d289cd01d90ae6059801f26be09b684c828c81d343f407d401f8066004c030804901660ea41d285db0bbe46a400f80e90a923f1c2e0835721fa03ec0c2826d035632ca136c3eb00c22294024817b030205c418b831301060c242a88a0104da137406488b481f707ac132834901f60ae2074c013003e00cc07480b2821b50c4163957881d3012403091a9074a0ea41f588a506ae02e408690fd0e4650c422195a709d6434407481552af20a3c1a482b8803f02cc00f83b30066152415f80b30d56176c00f834d21320b860bf82b6857f0e5c00f42b7886e2f845e984651475007e0198013009201848d485df0bb60e941d4854907d6229400f86ab057e147c3bc82b70e321c7c21b802b031e50c491f828e857f00cc2a4801f00261aac2ed85df0f0242641d4806107d60a34264911900fe0dea00fc5df006602cc132831702f600cc05985df04ca0c5c18782750bb6007c3be86c52a4d0a365c9824b1629007e0198013016609940f585db213243f42f882b8802700cc0598fc70b82004c00f82bf0bca17a40fe86ff0dda0a3423084430902569c50f81f911e10a362e080330bd21bb437f85e503fa3f1c13d865b0902) (ReplayFast.packedGroup 6 0x5ec488405d862e05ec0a5820080430044002852d0066056c06690fd0a9215040248021036605e40b7818502fe0a9418d860901064e8cad4805d22260d1453f8215020a3d44280815c842b343c72d41b3800a43f4008852d0366080683d8e5b18a6411207fc41d01fd077e72a907718a640fa010c04903620084041817f02ea0c5c09341d78b820e842ed8ba8819b03340ef83c50b82075c2f441dfacfe00ca0ebc033000a033400880bf0a9215041e281cd8b36482461d820b194d033600283930199044e0858aa4821b394c2808e4e819b044c01985c1019a174405f816f021a02a6197868f07e6178c30180a900c60ab48e741c3a1320572086c1130066170406685d102de02fc08685e30386441c00c91cf054a1ecc1a841c382de02fc1f98033000a00442e083370596473c860857315f607068388e5520ee41f4b6a903e82ef2dec36c41138226281434780330b8203342e880bf07e6043400285e30bfa180c0bb81c103865cbc153806302e255b40b58a248387473c57d929724f6197c53f41c187e64d4ca16829e82ef0c3c132831302ca49ec031972f239d044e2e080cd0ba202fc1f9810d022606b40bb41b38a3e052a0d6c2a7059505de2f1803307e617042e880050022473c0bb8183a0e641ec72d88d3208905de0a58023285a15cc57d8e5520ee41f4462903e8227044c08681278a3e0732089c0330b8203342e880bf07e604340028011062e006408a817b05960acc0a5842320e641ec6489080821b00cc066834e814f00cc2e085d1017e0fcc2f097510c2a0e944fe80a70b56044cbba40cd8066049c81181790066049ca1083c92692012c00880050a5a05a4086838f0296180c50281770f7203320a5ca2d02ba35b4a274127824e176c00880050a5a05a4086838f017e166c0a58ca5030a008c0aecbbb17721cd45db414b8b8200140198541017e049c2ed859b0a920044296815b196a05741c7814b00b6147c0bbd09917720b9c5bc4169a0e641ec6d89045080a42020a5c5c1000a00cc2a080bf024e176c2cd8549002214b40ad8cb502ba04341c7831302ea05ec0a586c32862106c5124167a13213b20aec3f3140a1b2416a828304725a5a0adcc3b199a33a4675801f19d9052e08a817b03be008c39c41278022001408685c1017e0fcc3338ba9140a1cb45938651024e052a0aad0711b5a41dc83e8405207d049e1c780bf0a5a05e40c2817f2a9a49340938bad056e13fc83a414b800a170460e866717521cb43288a05002204341c7852d02962dec02d414f82f628920a5c313249a05d40bd844b10a104d618782f900b5043600280330a9214b4008810d2046012c35382750f7204b448b80b3040640946c79013080a3622086c10d0bb600cc2a48cb70d1a00142a0852d002202fc2cd8cb5067a0d74059805a821b170408683c90bcd04360198549196e216c002852d0022170460e8ba9140a0432099c85b196e0436059830f00b503fe07884528167216c65b82f880b7080c71790251b1e404c00fc03f2a2d001601985cd000a507400f8d1107d61584ba686b90c3617048a693ab0a8a3f1c02d83210e3a06cc2d792cd0cde500cb59865a80b7186c1f585c10ac24534ba693ab0a8a472c7e3934710be32e43ab95d50d7607b40d984472ec5007e002861b24ca00ca002c0110b9a001400f805b0e0602cc0a98c1319560854101405b800a016c2be808f003e00cc24681950022173407f825704e609f413f864502a6304cb838cab04761aac67c8939126a247c34c82150cba1a6c31b405b8066007c024800502ba1734059828104fa09fc0a9805b248a33dc63e8c692e0e058c11d88d881670fac00f8061114a00cc00283c51f8e170405980ff0dfa1bac90092090cb6009c0308049078a05e40c284b9082a45241bd807f036103fe00280b3078a03fc083c1791e5903fe2e08005078a00cc23e83eb01fe007a081cc0103ae378a059c01f020e00cc08180270166012408685d9037206d41539530821b0fac00f8061114a001408386fd00663f1c375865b0166040c1e285c1021a1792094c277106104360028033003e012437b9495021a057488686fd07720094047806107d6170409484b3095a060453a842103560dd40418371106104a6046811192fa23ea086cd9712fa12b40c089af13e211944504107800a322400283c50b8217a408180b300661524352801f000a0f149a4808d07d6025c03f94470bfa0a4204bc08d11f6261c3018096820700cc00f83eb00c2229400283c50b823f1c9008a1f078a11f407fc061114a11eca1885e881670fac00f8061114a00cc00283c51f8e1704b22870329021524904968507d6018409e8317097e06ac88783810bfe025e04b824b048e23d204bc8fd048a248a040cce105d5007e00f8033000a170404083c51f8e0fac2f285e903fa4804047816681030a1c04b401f8066152400283c51f8e007c143827d241202ca00fc01f006615240028fc7012e03fc040920881ff00141e280b384c65a1204bc3eb0b820a2caa7823b2779020604b8c30803f00cc00285c128e252040998033000a51c4381815d27c2007c16f80be803f04f438183c51e860b52009c47b087100160198013009202cc002955710260fac03088a51f8e007c21b834f01f603a404083eb0e4e056c07f865b0886592207fc5c10dda))) (q (ReplayFast.packedGroup 6 0x1df43bc8ba92ea2183c286948b102615c4320864f07162bc451a852b198a029a02ec0a50162170402e85e900660354008800500ba059c05281d1004108566668ceb254e30ea0f5c0f30cb507461a783c5074a17042e883ef0826017cb5880e903a221843b480eb0752012403c817b232e068c01841d187de104cb5881e503d6012411d828f01e606fc0e8865a81d310dc07441d1874a0ea41f79595032217f434f415d954a0c0a06ac15d00ba03540198005014a01742e085d102ce025c01083ef0092104c00883a917864a8c8e782910ec6020c30c872721a1059e2f1805d800a0e2c02e80b10149017601980a5000a00442e081670bb602dc02e81df03a232a40d589870fbe098a0e8c1670bb600cc05280050022170402e81d103bf00cc2a4854100420fbc00280110b820ef42e48481042a0dfa0e8c049003a3c8c17b41ad8b8202341e480aa82cf00cc01083ef0b824eac0028ba90e4650c433380a501e602dc0b340f383d60794abc96b12422434422280c901e5059e0088005014a00cc01083ef0b824eac5d4872328620dfc333852d2692059c1d483c510b606b413b80db03bd06b60249211274615440c0816b083a13aa052c005072607440528267052600840ac972f07de1704a9c92db052e06b4153860300c50a5e2e085e92a7200cc2e8800500224d4caeb860324d605ec8cb805e8527008413381d1014a00cc2e085d1000a004400c91cf10b6575c148c57315f609ce72a820b1fcd099e05285e284cb0564ae34227a106409c83b86d517910296019802103a2023c2be8005002214b405285db02970f0c6088ccd19d21a84679803b0a0e4762052c0330a92150401081d1011e15f400283ef0b824eac0558ba90cce0dfc1e487232862052c13486130356056404780a5099210741e584eb05aa05ec1879770829707442e080330a82023c010854901560f241f793ab000a2ea4391943106fe199c0088159044e00142e08667275600cc008814b04ca017a0a5c08f0296018a113c01728ce0b5413141d18b8207342e880be839b07342ed803300420fbc2e080bf011a0ef4209837e839b4d240e1c3c9017d04767179025254e404a066c283065e0cac45740c584f2114406240218042187400280330bc64f2c066811d03861524058913b02cd070e08e8033004218742f193cb0752170460e93ab000a199c0eb8719286203340a783c90a5a322400880b1003e059c62a8781071606be02480db030209dc9d14167a86a059a08ec033004218742f193cb0752170460e93ab000a199c0eb8719286203340a7811d0696069e1c5804902fe4e8a00fd0711caa41dc83e801f207d053e02481eb034a1d4cabc411d8066033402480210c3a170460e93ab0bc600149e581d70e32199c1e483a90a5a322400880b11106069c132921100620f2c08b81152ce1045e08b8a39207240ec81e88912e41045e7298e4f1ca237841d18df6819b001401093cb0792004402f8021069a0014010861d0bc617040198c1d0cce03340d58882819b008430e81170066004400285e30a5a32242e08155071e4f2c0eb8719183a199c9d583c90752150406680db2cbe06bc0e8817d0c1604740a741178042001430e85e30b824f2c0eb8719183a199c1e483a9019a00cc13285e3035e170460e93ab286200140a58613022e07440be83cb029f0b54189927b017d052e05f80a505464b72066c0050c3a178c2e08c1d0cce220a010c0cd016e008204bc85b07162c3c5838cc4804300841e28005006600442e085e90a8215240e68021012e00cc1e285c10bd215242a08107075a104c90440978b8200440028021078a17a404b84f5029e052cb72414f806615242a083c5000a004409e8261097a105c23e920918ca30ec666829719d1025e2e08011000a00841e280330bd201742a485412692053c0e1817b0716089c3478a052412098c18984d30356025a113c5c1002200141e280330bd201742a485412692261c2c18605077a11ec25185a5241208566328c3b199a232c67441c391de1ce4347920909a5053e2e083c521fa17a2010c0cd016e0082089c21511a903fe2d5811280430334058802081e33004728811b1bed00860108ab50bc600cc0668049000a00440e1868f140a180c07f818502fe0cbc0a7807f19c655e40d180f12ec1053e02491cf2af503fe55a8049044e01e4131885b034600c407f805f00f601fc0a7831284c70c3c02f422780be006442d81830b9a0c4c0bd8023121a085656b8724838700440198005019a00840c1952917862ad40248215030a089c03f825710b6070a12bc5c10372457422b42278b824a8c8e78763157a186210ac021042a089a02fc14b00bd089e28f90990e7108561a78032826b29f472d405f9c5e082c7e04021819a02c401980050042281434780cd00be05e4197817f026a06ce1c5813282cf44940d9413583560c548e1413380924e8c04182a523d5017e002838b00660044002852d004228140668549026604d40d5805f2692180c28f816680bf00cc2a0852d0092001400885db00be020c0c09099245a080202fc05f24b206ce2e083a10bb620c20aec0050715052e104821f1c3901768398e5b208a232c777405b975218441f9823a804300141c58033000a43f42968011004206ac02d818521320574100405b80ba016c10a82ef0296) (q (ReplayFast.packedGroup 6 0x173402e8021003e02fc29685d9019a056c02d82ad014e1bb41a8405b8b9a0044002805d0042176400f80cd0a5a056c01980a5017d00c60bf81328047063c95b401f806202b401880b7006600c4025801f004602342be85cd0022001402e802107920fbc261902318be17040dc8529031e00648908897071e5cbc425823b2842186421e8a2480631734008800500ba00840738063016200141c585cd0022001402e80210066007c0118063009200c42ee80d52242016c002801100be00cc0088005009217742cb86ed021203ac01380f10372317c45b410987de170420940eb8bba170401985cd0022001402e804901aa01ec2cb96b10f46061c26f80f115022a5439e8a9881ab0fbc2e08019036a19ec20980270322130c2db4031800a0e2c00f8033000a018c06a81e5009203ec0118033034617042f283a926620fbc9d58011000a01242e6805d00f25ac401880eb0ed213ac257817b01e22a4a031c02307de007c2e68011000a017401080330b820e3c05f808f00c609cc08485dd09860ef424081170cb25cbc0aa814b02cf1bfc02f415584f60a2c0fc414b8cb656542b485732d524d4caeb4117871e2bec8e785732bad042601985cd0022001402e8021003e008c03183ef0b824eac9d0883d0cb25cbc0e4915f2d521954998935307de575c305826480c7216c890801880b7411483d92a71cb5008e0198023204604ec0198023204604542e68011000a0174010805b0d9a042403180b70045018ea10804b22421ee4b97934700c504268399081064a41ea031c38f02aa5b9410480628047004400280230b9a017401080e78e06017a011c0e701621734008800500ba008409a805b22425cbc9a3851f071e008c0aa40e78022001402f85cd0022001402e802101ce0c2c08b80bf0306147c2e68011000a017401080330bba016c89085c100fe0424300909902a904260f28049224201e403d818722c623a430c8b0b0ec621e408483bc81cf147c0198117017e012400f81b90322009c2e68011000a017401086ed0dfe177402d91210306052c300807f145a039c0aacbb7170a1cf4516414b8b9a0044002805d0b82104c1de865b082e106c03d8850822f016c00f85cd0022001402e80210066170481680bf0092079407d81170cf61c2432786b90ae2183a08bc05b002200142e6805d00421bb462f851f017e44840c1909907f223a403d818681f740b42e081b90a5220c2031cfed00c63f8202dc011006600142e6805d00421b3400f801910b6016c02596652546473c04695f72046045405b813b071e2a84079d07120fa0c9483b405b81e6007c008800500b6017c01983f30b9a0044002805d0042006442d91cf0b82591418580b1071e070457d8a910ae64a5c07840f38022001402f8033000a004400f80bf0b8259141c58049036a06445e1801910b6473c0418aa1030210dc84c903f08622e9a02dc01f0b82225c00f8011000a016c06a80b1071e4e8413940d5803e001401980bf017301242e0902d0bca4a8c8e783a917861d8c418405b8b9a0044002805d293e008200fc5cd0022001402e8021006617042a085490bb2177c00f83ef0156023c02d826910f5016e01985cd0022001402e802100e217042ec85df0a82152400f80ab004e06c42cb81ad00be1c0c18580f11191007e0028011017202dc02f8011000a173402e80210bb2177c0748033017202dc00f852d0e061bb40ad80a701aa53bc02d40d58a5a056c1e5805a814f17642e09347014e0ec45d440a7829e50c200fc0050716007a02dc0f1022d007e00f85c1006600142e6801100ba00842ec805b0172152405390830dde409a053c37501b5007e2e080050b9a004402e80210bb2016c05c852d0e0602dc053828301b6007a053c011000a173402e80210bb202e405b80330b8201c402d80fb0dda1c0c296934717520ec400f815b01b6597c0d793a302fa05d405383cb046d02e600285cd0022017401085d90bbe03a405c972f04d24d1c8a986108173170401980050b9a004402e80210bb2016c2ef80e901720352074c5c107e6166c3e68ba881ab0e3c2ec852d01aa281435c934706764504141960101b641f47f38ee9204e2b347a340d5871e02fc8119421027628b40b4844f0e7e2e1a05cc5c1006600142e6801100ba008403885d900b60e3c29687030f72055406d8283268e5dbc5d4405ba2aa449c13b8275268e016a053c201021a018c81c8c5320dd018e283850120e901760a98ce6804300142e0802107de0174031861d0e3a33845d492ef10c60baa031c5c1014e17a403180b1014e018c02e802107de170405b81df0826007401985490a82012400285c101520e2c62440a987de0794134915d037e186439381ea814f00141c580a700c600cc010805d0bc60e9488183c501520fbc2e0816f030a46b438b80b90bfa1c8c89f80f32b2a03a432d40a98092473c62440a7875200cc031805d004200140eb868f0e4e1c8ca18814f014b05fc0d940638b82018c2f480630042029c0e640638066017401083a500c6070c0ac80a9030a49aa031c1cd0066008400281d70e461a3ca1883ef00ba176c0528727078a0e941c991030022018c13b834901b6089a031c15907de018c0c2964325b9029e047857d000a00cc008852d029502962e082c280bb00841f780050066170402e861d0e3a) (ReplayFast.packedGroup 6 0x42645a182451629011e00280112296011c0088117293e0042090c12f021d044e5e38bcb030a1cec5da401f8e061bac886801f0fe904265c38bc70e7a2f2a082c80f05b61d72068c18502de05e408781052311025e73292a72121011e84c851f07f100ce283850120a5006e55d8047150d0046932801b2cfe00cc00d83c500220cfc083805b878a0edc23e847b28621782019c033012e00cc0088d970036001405f8061078a30742f185e70a920eec02d82f90aa244641bd838106ea5a9a04bc135001201965098e668067006c01983c5000a30bc5fa4033806643f404b80be8067001401980be80b7171416786c7003f0a1c30b401b803e016c00f801b00220192059ce6504163fda032c18502f2440c00295af11f623cc0ff805d8012017a00fc01b0022001402e83c92046508405b8c2f0bce04b42f185c505a6152411f838f003e05da02ec01b002202fc00285e30a920174397927904ea09ac2e682f904c605b4101405d802203cc5fa88fa80370044002801b0792408ca108c2f0bce05e409685e30d8e152411f801f0db20be40e9826c803f32a40598d972dca044a00dc01b2206007a019d0fd00462c3c42d804900c206dc2a986a523020e0432188a880631cbc39482750c7e1a9a011c3a1075d006e0088005183a178c2a08549017e018400d90b922ee074c1c08855024d006e84c851f05190046008801b0046520409e863d228d008e62d85e30a5a173405f815b02da32bc1058c3e8037004462d85e30a92001400d83c5290204f48a38c2f07764b0ca69838b00460d1405f814f0061008e2f1838b000a511418b8bf50356597c84190ad21363844788401b8022316c2f1852d017e006c09a80d10af1006e011834518b6004405f805d2af2001411f80490bc6069400d81ab0a9232dc1a280052b5e178c0bc831505aa1944926818500650176011834918b6004405f8345034d00ce00285cd2dc203c4090849302da240477882332121008e62d8011017e00142f185490a5a173401182750d4e00cc5fa860d02f60a82011cc5b002202fc2f1852d000a1734397802317ea00ce100816d0af1008e2f185490d49004662d8c1d00220de44528061072900462f185492aa200441e29481027a451c1dd92c30b8a12f420c802306920d140b9946721fe0b542a8831480470c5c2a88061017d00462f185490046001400885e30a924b0c1dd8541183a426428f80bf00c20a3485c96b9099100462f185490022008e65b801fa132147c17040118bce0ea42f18541183a001484c851f017e018414690b92b6e1322002c011000a007c01985450c3614fc2e6805d0046018c032871d011e170428a815910c65b9c4404065803e00cc0028011283a017c019801f01da0e942a2853f000a1734008805d0c36008c1f9833124ca018c2e093ab00ca02c40ac838d004216c42d681ed02121c9c305815e82130fcc97f84f304721114baa40638212007c0198545000a0044a0e8062822f15140104109804602c4011801f0c3600142e6801100ba116c1c690990a3e2ed207dc3ad2bdd03d609687d0814f022405340f3a1fa0d3a076c54524e103ae34981f481d35c9c00f40db878e1b9a06ac7df03e503362a0818881930f6cb9440c5878a480205cc0870f9102a60fe85d4814f0d543c540a5810e2062034d6f90101008e019801f0a8a507400880050b82008cb22805e804700440028033003e50742a2802300c7204c02f402380220014019801f283a017c00f80330a8a018c0f7861b00d216bc2b18011000a507498e80490b9a017493292050dda54aca0c830b266240b495184372c2603d407880a500460a3c43084f501e230e48b48e512b9e37da052d0990a3e2aa2034c033003e151430d802124c9018e019801f283a02fa013c091196a0ef2011c0c925a5008696690db03da006200fc5cd0022001402e8021003e170430e8023112e009a011c005003e187401985c106a6018c0118069016e408c1c78659284205d48a14069960a008e0198005003e18742e6801100ba008403886f900d202941c58022814b00cc0318011000a173402e8021003e187437b85c106a6408c08a86cd01e501a600285c1003e18742e6801100ba00843a88ba9075a00cc372868d28620d4c37886f90dee315400b80c50d55018e00880050b9a0174010801f004f1be402f401f8066007c013805b82f2408a013c5cd0022001402e802101ce009a011c0db04ee008a013c027016200cc2e68011000a01740108027011e016c052801f07e60df42e0838f04e6018c2ee80a70b3611ac0aa86592e5e059c240814a80b7009c05880050b9a004402e8021004e016c019801f07e6023c1be85c1071e09cc03185dd0b36329403480a780320c1c0c6406385864e8202dc5d90bbe03a2013c01f0b9a0044002805d004200cc02d83ef017e012401380a703ca018c05c830704ae1a3c05440b99f5244fc442913104ad02a602486ff0dda0c1c1a2829d03d5029e01380490172177406a402780920fbc2e085410a9217645d480a527561c8c0139141060e02a40d840a58b8215042a485d90bbe02aa02dc011000a017c0088033000a173402e8021003e02fc02d837d068a08540c281e5055a42640764063855a170407d902d060e33841a8405b80b600cc00880050b9a0174010931b003d016e0088033000a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f243a18b8680af0104280871300662f9406880b100ad037e1038e0881a3140403383ed285a08a420180cd87da019c28083db0e26208c40d941b10ae20442aa921307020e74268407998022afa02bc38d179501060208033000a02b405940418066001402083cf0a0255c480f80ad271a392a020c033079e14040029571015a392c02090590416037a020c0ad26de392a019c03300821ccc67b80110d5901060198733000a010402b871300f204ec81180f504060d0411f86cf019901e638986cf0e66001403c820306820334a4e81cb173d03365a895af166101e6399800518b604e403c80b70c1a13ec5a88db31f363e7c0ec96c31645015e0198733000a34040088fa3000a081c7fb4041806614d439988ed16660042019c733000a17340a980110066010402b80b701ea363c06680d104323a8a068cc21043235aa066d0611f663c2c6e6804528b1015e02087330b9a054c0088057019a3a8a02bc0050e6617340a980110066010402b80b7267a206c86990151ad6081c6be4057a0c23ecc85296d11e15010601987330b9a054c008805701a203d402080e30412086474b404181ea02dc09d8713079e1404119810307fe208c40d885721a617dc97892cb0b7a050c08282190082351a082c0b71ae9040e993901481eb04ec1e48703290255442f185c5097a03d40cf40d180ae1c4c28080330e6617340a98011000a034403c8713079e14041ff8823106a038ca3980ff84123ad2071c4551d3101e61e48079185e2f940c28247173d034638983cf0a021ccc119807901a20ffc411881b106a434c80a90e70002038c10c953b016e3632071c0e328e602dc6b440e3816e3582068c71301a2086480b93b7103602dc86990151b0d03462808f831ee24edc415947280f30f2409c8c2f17ca2d440c28f9f173e5b0c1258b2280af00cc39985cd02a60044002805700f23aa41038ebc80f3001405b83cf0a0201e406783ff103a207c3fc87950d5e4ea410c8d94819f081c7ee4079879e14046b880510806206c86994331ed9015e01987330b9a054c008800500ae3c0c76f8005079e55fc754405780ae033c1e7850107fe20743fc882d06aa021c05b80791b8a28a49178cbb10ca14b40ee40cf879e41649db881b21a602dc6d2805128663f7202bc0871f163eb41aa93b7197620742d9889a80671ccc2e68153002200cc02b885d1c1d015e39985cd02a600440198056819b081c75b40578436033a019c0330e6617340a98011000a034407180cd0a020f3c10d848d04660024ba488bd04320ffc411881b10ae434c408820729a2484c80a90e72596148c68c80570ab621143df812b01fe38dc7178387019103fe09e823f14c1038e00287330b9a054c008803301a2038c2348e0681c7082c74b83cf0a020ffc40d90d31046215c1e2823321ce484c00085b3290217945458cbe81a303441e785010436392c02287d5078a1c0c09e953d2a1e108c296965081b35204211914681a31f7470a40338e6617340a980110066034410d885c81a3383c067c20b1ecd033610d88428067033401980450436081ca9d8e20819b1ccc2e68153002200cc0668355019e376475087e90b7a3a5a067c7330b9a054c0088033019a0f3c280823307fe208c42b92130b7a380c1e78ed12a6d033600280cd019e086c6f640cf808a001410d8cff1cdd01e604383cf0a0201e2066ce152dde3eb2019c7330b9a054c00880330f0a3912019c033000a1ccc2e6815300220334a1483ff1046215c067800510ce484c2de821b1c35033e3b58e06819b392c10d8f8a8107559c73b407986aa0fec02880ce808f20ec9bf401b8a3e2f92008c01b204604ec62d80111b2e04b405b80d88023006c62d801120460f24002813b229e05e4a10914b01061a3433780472581006e00d801100f21c0c47d4079817e001411f90990a3e2d0c5da82450ee9008633780210529011e2a290fc803f283c55d84651539006e00880470dfa1c0c05f80052296034400d807f00f601e408482ff030a05e40b7833f003e0f1400285e52582038c995401f800a452c4fc955b0e061324639801e8037011c06880110dfa1c0c1e280bf000a006c2a285b10b5e0e1c1ba85e50b8615d200dc04700221bf438186eb078a02fc02480052296006c17f818502f205bc0bf8d91067e4524a5a80cd2412196c25c80e3882a007e00f96e50412087c7148e1b2ace387a00fcbdb15a62f9451d8aa916fa133c07186b705ca5d7200dc04701a20014008914b0106060400280112296011c068808302e202fc00f80052296020c259801b09ea1bf438183c5047e0dd42f292a30b66149c0a38a450e0a0d5412c81030806206c07f83411662091457640ff9b1e213c79b408387f2020c3a3873f17ed020e1fc8b9f0e762e6a00fc04701a200443818005229614b400f808309ea12cc0b8955b00361c1411f8259064e040a041c011008e007c2a085d701a21c0c37580bf009200148a589f907f25b94082953104f6185c06288eb07ea061c03084b501060dbc42840d18022045c37e86a4808f011c0bf816f02f2061400882ff0226453ca5180d123860a14b9a93ea81a34524a51909901a203fc55440d1a29200148a59141002e1af408580d1154a29b41f34113808e00448a48005017e452c1a4920522aa049c03f8112824f00140238185047e) (q (ReplayFast.packedGroup 6 0x494091901680eb0e841d686748027026403a811720da17cc09c848d01b64f4c01686750ce6004a09cc075022e4a02090c221041a3efa08bc117015a026408b8075024204e40a682d702760f1c049848d27a2146c33a93d30df60d34016847d08f62fc43be86730cb6053c433823f266a49e45a78a6116562b2c359819c829f4f4c33983c70cea11f41a686fb0a3651c409d871f05aa0c448f282ab030e1aac0b1855d0512458a0a6c20d1fbd04e603a8099022e090c09d83b48243026408b83c700ea11fc09094710cea08747c64121824208846cb41218132048408bc0750be5034e09e851b27a61bec1a6802d0ce61df493c831123ca0aac0c3833b295e4cd4355847d0cea0e8416488cf1c7d0296ac993d28107002470e407580ea55c404140758106002c0698ef70132029405b813b1b72045c7a791c90f521e541da8ef71b72014403a8fa0822f034c04c909d014a0f1c23f86750241040e8f2831681bb07bcb8f40d380160264069821d1d3e0374a3884b681bb002c06e40d38132040c08b83c702763ccc069412182760f1c28d847f265a540437986e881a752f406941178206088ca5e8d2081bb088c6f140998106026406e81171dba02b4a1e4117a09a415c08b8da3079e51849c04117822e02dc72441179f0e415a06ec09901060374ab8908e81bb020cab880830016026477b83dd01ba02dc6dc8051024252fc04f41138856498c8f040dd81320296afa8e62813302943b88099014a037405b80ad0f7a08343b940a5814a002c04c8083079e037405b8113022e530469d411780120f3c3af803b2e72014461094430a5a08349a5900103aa09247f184fd200608a42b085af065a18443ad8b9282271d7c01d8113279a3bfa089d4650e1502960a68099813208347e940998132053c0058ef1297a36ca04cc00b013208347594099810611cc1aa814f07ba045c04c820d1af201440528ff7246a1fdc8698cbd0226027a04cc0dd02b6053c041824f041a3f8409c82030dae026209cc473014a08347fb81391e660e841d39376814b0d540529014822f053c1279465022d056e005815b043a3a7a0adc14f02b608346bc805111cd056e1068f6282ab08fc59f409981323f820a7c0b701b9026602c808707aa478404c92b3104105362e7808281bb032404197010446173c06e4135826a02e2089c5b30225052e7f48c0f015a3baa0a3ce5700125792003cd93043e5bb2001c003000e32ea09ad16f099a4bc2099d3b903b2476a095c0092ac5049e3c0829b0efd04861158ff4822f08347f94103816e0322016c51b0df600b206cc30d04b9034e10e8d66819b19d410140c98446557a041c0c90106033406990ab20be045c6e540d3819a032406c80d3015a0414081820d28ca3ada06cc0cd01b202fa066c0b70242033473a4121841a088c7114117801600ec60f8f0881a7083480240cd8416401a064c0d30106002406490b119fa342483f905f0a36002c78480cd011a04ec05b83c71b9600ec9d98c21272e0d8c85784230a5a0fac9a884bb265611ec37981930b4103361e98e75007e4d8c0e3842327a6364a064c0d301920332089c22923a1032610e820d1ece51c406440cd8106036405f80cd1b16088c72296692ae9042e10d8fb481a7020c06990a320be002c78483d3021646446e5410b801241fc6c594f7215d034e0698083016e042c1068ffa8217040cac7881d0ff248d4082c20d1fad040e1068d7c81eb0004b4640d38106034c07a8e752146372c01a905f001633fc78440f58106034c1118e691c8a567c69240d980164682069c08301a639d4851800920fe362c85783d11da2417a069c08301a60e1c06c804903de5c7c0c0822323462ed206cc21d0446383a069c083019b002406640d19036434c87380012b4903361118e52814b1eb405240c98442363a041d5f9212d00c638984ff0e662f94ad7914b006101e60c28bf4806300c491640578d821ca436183bc8083208c40d885710220322019c3ed00ce1c4c1e7850110360334a0d88110452155413884d70701006e019801b0082015c00d8033000a01e40418d8f015a02261048e22810702b4b348e45010602c469240838076543c296839a80f3006c47180570036001409e919900f2082c804407987a200fc38180d926c5015e00d8033008200cc00d805700f202b4002808280f3006c03c820b1ff501e6019801b2dde015e056919e80833fc4056820b1cbd006e03c801b0082015c38980330e66001409895bd2bfa032c9738abf0112080c1a08b9f06360ca41a88b71055e034c520408982625a041cc863d087219f4b3e407981a20d540208057006601e40568df91c3e022423b810280f3015c057801b00ae1ccc00280790d820f6203cc01b008204f4389807881a3015c01980f501a1006e00d8057008200cc0568e5d1c8211cc1aa8e1f01c7022c081401b8082015c01980f5015e1c4c399800501c605341058fef09f6006c93c87290d860482071c10506aa021407181031fde301c1ed84fb1e4e32b47f0811f016235e43e7821b244a28e42138c76820b1c4c399800500ce0fb40829297293a082c7f784fb003504161aa808501c6040c7f784fb2d8d040e1ed829881eb015c44440e39e9611dc7a440d1815a390202bc0330e66001402b872f2b5e452ca4e80b102ae09c49ad838d178e) (ReplayFast.packedGroup 6 0xef42e186a30886035c024924502f2151a015c0b7012a01e4015807b01621b3c008805f0e66082c04b9205070e07bc96685b0812f001439980f3047e3fcc34c8b4c80f302c43f686db012a017c008807b000a006c058809707d20e1c164820b1fde0254105805f00f6004403080b11fa608cc0028505085608fc59f8b43080250bc03c40978e6602bc04b8ed51dea3bc474f8767007e14dc0ed8098815f1614720409988564d0a04bc233015e026404b812f047e0494530409984363e6a04bc88b0436047c438409580f6004400d8005209e02dc732889500f6001405b809680c7086c105806280bf01ec008801b012a017c04c40cb84163ac202fc0b70012547402f4099802201ec00d80952a3a080c05b82090ec90256008809500f602c40028009016e02646f08ee52d363bb204cc07b000a004404a8009016e02647288e591c7e030e06888688133002410581011fc5025605b80b1012a378c778812501e9025603d80b7000a02547208e5d1c9e3994637919a812b02dc061820b019a3fba044c71329bd01e6399851f00f20fa426e837a80f702dc03d8011012a026402480890a12002482080cb03de03740c0817f0519032e284873320ca1a6403fc0f3178e01fc5f04099812a01ec008809917aa392204ccbd5126d0256044970080ff01fc0c28b2104962e6a044c07b17aa004203dc0b70111004605b8010805f08ac119900080473a540cb8ece8023008c0088123005e02c4002807b007a393203dc00500f65474687407b816201ec7708f171e0a0f44768407b87a6082caba8fde805f004428a80230246001405880db07d200bc01e8e4b1bbe032c1198e432a3a0f1423c86f71c5a51e4a808e1b047e245c6fa82bd165500f66169574805f004409180230b9a054c06d803d000a00ba01ec06107d2229428a807a805f02c40a6802f04163aba017c515276a20743ce802f2d1a000404a811505e6026437c834d062e522c3c0402f807a470404a9059022a00ba0a6c0b1007e05440a683d125310546b4383d3007e543c9b1821f0a5a178c37c92c4829b3b7c01f9687023b569478140db8046002405880db022638fa06dc0230012048c00280110162036c08e8ed32382053208ec0090a2a17340a983d302a2082c99e968d04662074000960d0f3a087c10d8143012a56fc08a8d53023a1be49328f6081b70024002838b01b63b4cab78eec81b70f4c06d81518012410c01f93652d0e41e20a6d6871dc904e61058fd08247008c0588123027237acb038e48827317cc05892c9007e0f4c94c41238046088c3e280b12c0e1c02089c0092c0e3782069d6071bc9032e2468437085a140c5e94023816e008a03dc3870592034ca23402f88f2079a011c011004602240f480230057022472e8e41085610dc05880051cca378c119815480470224008811300465474b0c4023822602240088023024a424a011c1ff0df214541a6877d0e421e045f880231802045437c970d069a145400280b129da054401595ff047e434403d802f0aca522c18b40238df214541a6877d0e421e0408a970d17e200140588c0129da12140a894370056032caff823f237e434403d802f26fa008c2c49444823f3e6c08f8f1e822702240088895022503369b580cc8227224c10588711fa503d6771902f1da9033610580cc81a71124221855f0aca0d1c1548496819b466c7f040c3800a02ca044d5d9044657d2008c0b70021018e0048f6080230334008801300c61734069815301ea02247268c371c9639146a98115026237d406180b129c6377a044c5cd02a655c473c8c471aa604f404440f58022004c03180d301ea392c72284371f9226c44d68e432b7232ea07ac0110026018c069966901ea55c4069c0cd0022004c0318c3d1cce397c7328c3f01a6354c08a81311bf2539445140d380c6397c0588e5d09ee39042158e651bc608cc21b80430226393c36d804901ba08fc0c08b3c819b00440098063019a034c7268e4b1c8a02c408bc4fd1bbe100c1198cef1036003c86992cb1bea1c540de40d38162034a044c0891b1d03d69c48e6881a70044066801300c659a42e6815301ea034c1e2851b0dee2fc463a8e771ce6379cb4688bd0002383c9b1805b22fd034e00880cd0026018cb3481171cee39a40698de6822f55c406640f5822e39fa069c0f526c9033600880131cce02c47208e6100c6399461f8e5f187a378c11980cd078a146c37b95011bf2051421880d31c16016c33a8e1f047e080c15e8acb059a2caa069c0430a6e0d943fb90d325e103367328de30466390472e842b086e0552008c0b1024603340089199019a004c091801101a5042e10f901e8023004c2e6815302720534008810a81a7018c2e681532772086c40e881b0f3a056c96c80d282b700447c640d380120f142e681530a361bdc0f38bf12a02016c0698f1b1d36285c7b8414f87a659320a6c51b04bd04e600983cf09fa0fec40e954b0e061bdc6874123819a004c0318123233200fc09c83d104164d947fd4139a14a33fc78541238246082c7c38fd4824755c4066c0b10026019403181230a361bdc09c888d0a5e146c1e286f72a022fc42e6887d029a22b47e9805b041203320a6c3c50466082c7938cab2596016cb084139a91a413a091c52f1f0e224a08bcc571cce37bc00888bd1c2d036e11993028133))) (q (ReplayFast.packedGroup 6 0x3abc1098e9a805715541c0843f026d008627c89cf1975005e74a80051d25004e77680051dd50046a738edc801b188400940078162001c020800d016e008400b80091872012400881fd1b1603741c380b3047e03e40c0817502fe01ac03086910b1e161c01e4021801a02dc003804100220154010802b0c5e020c70d82091c5900ae00380b700f50086006801100aa001c02080210c5e020c014c21f04163efa010c00700f1005e05b8021000f02c403180410092003400881fd002e001c014813d0056362c06e838701f206040bf80610d22163c2c38565007b01d4868402b816e044a014c011016602dc02e4007802e018c020800d016e004403780550a36001c09e93d3069a1bec04184230c5e00ac014803d0286017c439874c80bf0f4c0dd403d80fa061a003c01700c602dc003803c802f0104024800d00220264053813d00be362c06e8387047e03e40c0806100d6161c04b801680bf029c04c8063001a02dc6f18e1f04560044727805f1cca16f404a951d0c4e397c0578e66812b02dc031809480bf02dc031805e815f47849119212814f02dc031883e8133018c00680b71c3e010400880550412080c0418095841a398a041c0050129018e05880410092003400881fd00c6020c11f8099014e02bc06e838700d603e40c0817502fe0184348858f0b0e434403a80b3870e07bc02480dd030203e40ba80610b0e49a400c40af8012032a053c09901060104006801100aa18bc04a821f04163ab2052c3cf029d0266b03806280eb01d43188097878a025a03ac6fb00ea4f4c3bd82c90e42442a030c061288e58843429214812b0f1437b851b03fa5474a15867527c249e423e847b2a721dec346943081070014041820b044619fa003c005016e001a041c00500c600240418d8b0416088c7f44083801a018c04183d3007e00440528054810700147dd4063911a020c11f804100920034031809501ba01ac0c08175002e0f142a2821f0406025e3818e90802f012406e817f02ea06040b581ef00c200440fe8631002e01d49e988a505924344885847928f1005e9348019002e03642cc870f234a44343bd409580c200440fe80550c5e1bdc1e2821f040601d433a88a50989018e041803f001a02dc059820b1fc2466c10f80630f4e080c3fc813d1d49020e05b800500c70324afa4041816e01043b7889f0083018c00680b7002202c402086db012e02540418e150132189cab38e168107004405880b70db6025c04a8207016e08747138627010638aa04ac0550c5e1bdc04a8dd91c2a380c99e82092d1a207470280010ff2203204ac2070129025e0028d8b100a025404b82131bd5025e45e821d1cf5025671288bd1bb5010643e8063001a004404a80970132189c10d820b070e3a5c7b68f6f0466087c7ae951d1ece140402093b8813302dc5ec4097812a21f4006801100aa18bc28d86f7078a5404105821b1d2e3db478c82332d0e58340a28f66812b02dc0028bd88107559c714406380c602dc04a80830012037a04ac44100c7018c43e402987d601848dd944722e200a2006c0b7001901fe76182091d61019610680091fa100360588065001a10ec7214079800a4082006c00d00ca002400880791bbe38fc1e9807f1c9608cc04a80970c4e0e1c72685072666208c02088571c8a0fa4a2385552a12386a04bc011001a019403c8ddf00fe0254725823300aa045c2818e450a2a10dc7e4823f16790256725823307a6002471f8e490c5e0e1c04a8e4507d2511c281855503360ffa04ac3d3276e11cc05c881a80ff019403c807b800a1f147244079a3820032032c065001a034c00680652c0e10a2032d627001900ae004812b1cad001e43a8006801b02dc01080b1002200343998055005639746f1869503de0194002887f047e10ac72e8505086e2b5459e824b030a2cb2032c02b2bb1011e02392ca80ab18d40028632801b0034010c8891c81003600680110042399c31395d880430034008820b044600847fa400d81620d54008802b1cce39746f1842b00be18bc732887f07be10dc9d887ff0fee215c3e990d31066080c37c823f1c3e2d0497085bd06d2029c35885bd21ce4bc400680550f8e081202fc0052bb100ae10592d68043189c032401180be018403d80050022006c05883e9114a00ac01080b70a1e08fc03c88670a122d0a03cc4790a1e54741e2807900fe1424aa38b43103a08b43ce87f919be376a03fc22f1bd901e61f484790a1e54741e285cd02a61ccc03c8233125e2d0c26183bd0b861a8c2218547258604c40bc86fd05a62cc45a78745165501e628493f71686207411591951c51008605b8011005601ec058800500f20f4411f80212ace377c7218e1b10ce21a404385070b7a24c440e8b430fce05ec5308437091e2cfa010c01100f6001401580790042082cb4d8fd48043082c015801100f6001402f809500f20f44399803f1da21424a87852d0bc6008403f83872bcd01fe399807f0d323ff204ac07907a202c404a8097108e3764abf8de4812f1dbc05880c301a5025604a969b0e350256b7796fa80f302c404a80791dbd025604a8bd51c95025604a91c120b102569da820b103a1e749b08125200101e66f696ef1e0500ae02f806100f6004400d83e9114a02c40028733012a00ac1e2951d0a1e11e4101823f0d9e0d044978b310986) (q (ReplayFast.packedGroup 6 0x2400180ad0f72308403f40218006000400488091efd003e0018001001230e2001c00f000600ca007c003001e0084b3f80488053017c692400f87ee001401480030042013c02590230f7204b40078d8d041235ea007c00f1a86101c6ad400f87a2135499e968d103a003c416802b0b7a08240638d4a809f000c024c0010e92358a019c0011b4500ae0a48d48805302b4010c0030041008e10d8824804300040708d1c8023078401d400380420004011800300523b747ed83d325e6434c40d801120ae51c41048d928053012c81187b9027600041fb8005005200ac7ee8209203d00ae00093e91036434c80a8eaf04123b02014cfd50412405a010c0ad00070fdc05f80230002054c2f9800107ee00140108003005600a41e883f7267a208c42b95090aaa52c2014c3d10002386c7eb83fd103a00cc014879d1fbe482c7908c01106e3f52015c3d100060fdca58855507fa208c42b95090091000e1fb80050002000c010ce4b04163f72001c545000200ac02785bd07a2082c72284fd08062074411881f0066215c3ca8e4d06d2189c38880031c860f14191851b0dee0edc083877c8007022c001938b0042003c0c28073049625fa027c0011c363f5c9dc803300525d047ef402b80920f4403383ed2a9e00041fb809904160ff47218823103e215c40a802b2a1101260008e1b2a9e0fdc04c91c11fa9008e00080490332000402783f7000a008a027c001009e0fdc00280ce809f00043a54049815a00043b797490ed500ee01b87a480473a6c6108f8a8003581c0004017878e04ec8c6939d07de023403e91b70b3a09fc0fe91632191004e1f78096800300041fb800b0026350410687608027581c00b80130046087409d820d076a1e32011c00107ee323a00bc01700020fdc005959f0f41005eab7800107ee002c0048083002600ec08e959f1dca005c2b0843708622f5407b8f050c4219840b58a32802f00ec77f839529b614c40f0804f2b221602009c00107ee002c00995711e11004e00083f72ade567c18e800b0012004c7898c7119fa11e400b8049078e19d4011401780020fdc0058deb2ade3c4c02e8017086203dc888405d87ee002c918802397aa3c52000c3f7000a008c0008daf2ae9000602e956f00460fdc00280430002350c67f8dc480bb55bc1fb800500460174a8e95711b990176ab783f7000a008c6ca82091b05000605683f7000a008c0008d2b0416360a020d2a71a550006011804100ba54740308d2507a24cf440d90d300c6344c119968d2596000468a836726c5018e99e802300820174a8e80611a4a0f440198d2d27a6108c9d740618082017438196992679017e68d8d1501662f3a02ec0230fae008c21a40418082008ca7b8d228083008c1059632805f082c6be402380f600bc011804107ee001409d9023001201747cb81d90b9a1c1c056801280bb04ec811800900760f44b9c93630a5a108cb9882508083002401d83f7000a0d5472c83d126c6108c02e839927a6547404a8e52805f0fdc0028023078a00bc02f8041027e1abc38187fb231a207c05283fc80830fdc002802f0082029402f956f004604ec81183fd1036434c0648ea925e63db2020c05f004617340a983f7000a0f1404683e908f20ef42e184c30276143c0f386a3233a010202fc02f2ade01ec1fb8005297a37b2017c0ad07ee0014ab7807b2a9e008c2e681532ae2026473b402380f60fdc0028085004600bc03087b90096017c1fb80050186076410387071d79018601d83f7000a018a017c023010a01ec61080611bca1ee40258ea1040e3ad2011c08507ee001403c802f07ee0014064807b00ea030c811812d206e008a064c1d904321c1c76740c3a06e3aa203cc03b07a230849b1843301fe3b1a03ac3f7000a38ec1048e2880bf3c0c03a805e805f3c0c03a802e80bf0fdc2e683fd1036434c9798078805f0fdc002802f00bd0216ab7807b00760fdc00280ad08d901ee03d800907ee0014042820b1fd6024c004933d103a039caa5408580f6002410592a71fc501ee1fb800500f60214064820b267a308440e821f2a961c0c756408584160214aa7807b0b9a054c1fb8005013240241e783fd103a552c381822e810b553c03d85cd02a60fdc99e881d043e552c38186f71a1e00cc04c8d8e80f701ec04280c28193082c75e83d3276a1c1c40d82452c8102161e8820b184200ec9b28eb480f755bc04283f70b9a4a9cab8807a810b0214061c3f70b9a4a9c1058078810b0fdcb1d822900760f4499e973926c62074411881f0436215c3c48795010a15dc0f0920329621554acc40858cd2301c04285cd06aa109405cc0b90b721f9c2fb85f50d6a148493a40b98d0e1a242fc40b3acba046468a4099a37a02648c940af8b9610e2053c3c5077a11ec21c86410cfa4a4204cc479078a0fc404783bd0b86130c002963b08860ce4961872b23ba08f498881cf0ce603aca5886270b5d025e38e86210c1d02561fb8e1d1cb604346fb808b0b7a4e62041c3ef07d23bb203ec3c7027646349ce850f08f202341f7919d0b3a012416e407ba14a001485140799ffe0014800407587a60f44781406bad92389a031cc2d0fdd01861e8919080bf014404f932700a200ec9ea809f08c656243d34049878e02342a585c707d604ec9ce850f231a0c642ce8443066901062218318807b) (ReplayFast.packedGroup 6 0x45c10581192b2e020a08cc09b002e0034105821f01a6547403f400d8416003208bc20b00f5027628d809c8113194404440fb876e03ea06dc0db26bd03b606d80ec81b3036418f411381b6300a086c0d92e99041606d93ca8203036c9a440ff81b648ea07cc487282103d631d800481e743a400240eb8a760012073c0db0b2d037687880048167187c002409d8c4e1b4a044c647049901161f8815e8043036494e4017800600a40088513046612342f680170856565c11f8d19041a34a421b8b3d167e14143158d2c802f00a49918d1c8023013cacb80cc801b088c0594001801a000400b8021008a004405e821b113e565c4124011843608cc2f68fa704463eac31480111f220e0c747851d01123eba022c003008a02f407595970b5101167039597017a345a00bc00d0002144c04e80bd008a005c10596fb2b2e086c6af4017802e086c6b1936b2029005e00b8f82808b000c06e842b2b2e345c022821d1a523a3c9e3836122e6439a06ec0eb1c0d02760068001004302f4010821b01ce03749538d62804307dc001809d01d60114b99842b043a349c69481db004214dc34c8d2d0c562c24b2d8b1c813b381c215809c81d75ccc68e409d9c0e02742638d1681cf35a406ec03501b901ce07b898280d714746964061a46a01ac3fb405f8446030a006c001001a001c02f93690f36434c03090150422001c0414061a02a018202fc05f2e6601ca006c05d000e003205cc12510e201ea011c425085e02e2000d323091a0004014802281bf082c04140ddabc61e9206dc3c1000903661f2800481af142cbb3409fa436013a006d7330199000e00080030176003200bd7331b39003601c8007264601ca001c0011bca005c00080bd015d00060148003017604ec000800f20460032007c02b041a01da006c03d040e01da000c00d00a20f7c86c879121a6000404f400d8276003400790230075003e05380c3014a0f7c021843106c21ffc00787f6801b04ec00480c320465474030821901a500261068082800700340018519077e00a42f680091a2603646f38f7b1bc20f841c187e301ae37ba06cc51907c603646f08383268a1a7206cc3e308f203dc01b8519077e17b41eb805321b21e4c3c887b110060dac21f84eb26fa13a40b28dd70a724634211824129b219946ee4009a64614641df85ed001234940088d1f07c20e0c3f18d2d01af1c4c27f899300ae2eea008d581233500263ec83e308f208cc1ef85191a52035c68f83831a3a010c218836100221fe42aa81610011035e2da823300b301648cd944d0f521c4440393fd09d1000600086ce81a7000410140d180023992067c0011cc503360008d20819700046fc40c98002387a063c0011ccd030e0008db8816700047fa40af80023972054c0011cbd029e0008db4814b00046cd40a38002413204cc0011da9025e000904e812b00046dd408d80023a32042c0011aa1020e0008d7880ff00047f7407d80023f8203dc0011fa501e60008ff880ef000475940758002393a039c0011b6501960008f8080c700047d240618002359a02fc0011f3501760008e0a809f0004720404980023982023c0011df100f60008e9e807300047784033800234e2018c0011bc500ae0008ef6800700046f180291a4201441ef8002805302f4003400d801a00cc02480bb1bca005e691805107be43643c890d30582027a008c5b524560d82006c033017600cc024800d1bd24c8c693400d801a344c07b803703c201dc3c987970ff220a46ef843121f20d946f5852d00220e6c26540118c5637bc34c84cb08de547427f8de6801b08cc01c83e10a320efc2f680111a3a010c218800d1a52005c3ec8d25005200c4696402997f62ff437b95010052098433a83b9076e029a00bc043001a34a45fe82330a320efc31580171a5a34543eb951d1a4a13fc023400d87be16d4298836104421ffc3fb8d1b10ae003409e802b1a4900e601e8de90072349a01ec04f1a2600f46f0404f83e2004468f4049817a00ca01cce5501ee00dc91087911ef600e201ec0531ed100e66e78e728067000401980071b664c8c7784033806604ec1da800100721c3201dc0010dc100e600080b70f6e00ec00080b70dc100ce0008de31cc2000400380111a41000e86c879121a6000c04f402b877e14e48c684230d9a13c41af402183b614dc9a14017812211fc054950080130f7c3d388530146483c0a187112c05000e11a8e1e800300041fb80068003000400487c30005003e42b800da1a604d2004c00f009e0f1c09d800d001240c460f400d809e02b4000800300660032004c0090002000c1068fd8801b000401e80028013003c05680010006005c024802b0066014400480ad00420f3c000800d07fe206c86993d7203a1b7a019d4710241008600081050005005e0568009006604cc00081d90072510c76c4009801e013c0049471015a008400185cd00ba158400b405d811a11e41f483c7077a143c9ce813b2ece19e42a680ae809f00040018771203a02b40154049815a00044338bdd005700040158eae80130024019c0011182000a015c20d0005008600080650005003600185cd07ee0ba40069098801f000c000970080130874001c0090002003c0018d98801f003c01080090006052a010c00f0012000c0a3400f8002002400183f7000a410c010800f0096)))) (q (q (ReplayFast.packedGroup 6 0x9dc0c792be80430d642b58371053621444258926803f02cc2e0800507ca021406180810efd005e00f80172a6d007e00480ed0136002400b8021018a01ac05985c1000a0f949d583c101d2009400f807301d605ec04493a1107a5cbc0e49347023d02268a086530a9a004455288b680e7005c04d80090042031403580e9004a007c8a78437000a0f941e080b30b820e441ad807310620dc4093914f01122a941d58659109610249f5408987ca02442a691310a561024428884b02d6078a039c0b3000a0f941e091410a92194c2a680890241009682a94bd1b81007e0048017086e026c01080c501d201ac376800507ca02cc2e080f300e601c49d586ff0a82129432d801102560094075818102e205ec0c28123140a007c08482f082472a4c5688dfa804b048c1b8802507721082095c00507ca02cc2e0860f229a547a091c00901e600141f283c10166170404d83bd01f6106c20f83730aa201a4091830d024f10246204123940a526407a412182820b62062c009017a0012010c0ed0041028e3a885950219008600283c1017a4a5421b83911f8e01ac37886e50df2001405e851d07ca02cc2e080c3004203fc0488141154a5b7a010d3ab0042050405140c38de200141f280b30b821d4435580f52ea24e3a051d3ab00422a94245841b2b4e2144418817f1096049c4934021996a121c140818b27d5005e004800507ca02cc2e0809b0106005c01080a300d61bac079858b01860432051c00501660f9405e8083072201ac37e8035800a0f9405985c101e6027c2a788310caa0d6a010c0090b82001405983e5017a020c1e08519013600d40ba80c5070615142f086eb096a12a401080dd002a028c4288451050a0a24396811f847603d2062c009016600141f2803502ea02f404185190b820e4407480b70dd612d447088508187453439640b7801201ae0598100806b00240768034804302cc2e0800507ca4eac1e083bd004203ec23d84a70502062c2ca93ea806b026c004800507ca17040598051006a1bac03480bd0106146447d80e9072202cc02d897d031601aa01ac5190782586c2f080350975028e9668c0a80b702cc2e0800507ca4eac1e080e9014625f402d83bc814702cc2e0800507ca4eac1c880e91f8e25f406240518a320f041308703027a586c2f0803588f632c200bcc890013005c05d8009016e030c02880a32436030a004c01701760024028921b006902de05b80168013005c05b8008823b1fc419a8165005d046658a8b0f17c1005e2f994bd002d017e1df854a802f017c00b95ed0446017a071caa5124d017e02f80171a51017eadd8017817a005c02f80e18446028a02fd4bd00bd005e00b805f81c2001c02f40e1800e0332008c0910022169a06bc60f06e2485a053c00507ca02cc2e080730201027e33b85250a9d025626d84e310a1021e2a1912702521aa2042c00507ca1704059860f078217843be87770b160ac4338407b8a8a09bc53a40739752199c9a3406f87061042035c00507ca0f0405985c1077a12c407d84a72c0a03aa032d4bd1c9500ee111820d019100be1df853929fe035a011c001297a025200bc051013d0046243848928624cc2000c03b297a00440008f870002008c00b80bd005d008e01d8001000e008a01dc09b000200441ef85ed10ce236c01d80bd01c2000201dc00701490006008806509ee026c00080bb007612342f68fc9086e08fc1198b3d01ee060450a4065800202ec01d806f0022005c08e8e448077000405d80010022123400b809b0bda3f2421b803b08e613dc0328d1d06aa08cc11f8d19167a038c0354065817a000201dc0bd1a49000699180070022000400b80cd014e08cc01d9023025a28c4042403b800e00ea030c0f72a6500fe45c87fc80230044a5e803f0052026c1188002807f00fca5e8010807f00fc28c80290022026c0018001086221bc600900b086900fe04d800300520044011d4bd01bd00462f6809b000600a443383df00e60382000c00101760042000c11900f6019400080232b2e57b2011c1190002019403d80171a52018473a400180f6026c000819502320d540438003007e047c0288023202a094c12a8786823f026c03d80652bda000a03dc2230232019403d842b0b6a0d54008801707be021c08e847309ee1f6c3f2839f0fee215c36686d10dae1db491a8d2d1a36349c28e862d069a57c48b7411dab2e349208cc011017617ca041c519077e103a03dc09b0446000a032c0bd0023026c0088093000601ec00380652b2e030a032c09b0239004604d8007001a00440014017802e02ec08c809b002e024c001802900ca565c04180d318b600ea041c0650136005c04980030052565c04140658232005c014811f18b60294b998064823f4c8c01480d3010708240414119802e02ec04d80170126000c08c80292b2e030c014809b002e047604980032b2e002208cc017017601ee0518035841a01ea00bc09b002e00d4953809b002e00040ca803502321734603811d004700fc1aa823307be021c80a82250f4e1eac3fc885706c6008c8fa411d8232026c00b820b005210d4a8e8d7a8233026c00b8035005252f402cc20b0446360201ac09b002e08cc08c851307c6000401a85f30c52151474790e3266216cc02c8138806b026c00b80290416038401a82251fb1046604d80170052) (q (ReplayFast.packedGroup 6 0x7600a80130022000405d8064802b00540098011000202ec01480411b49005600a8011000200a46b8801d043634aa00ec0bb002500560098011000202ec00a85bf1cdd005600980090022000400a8017005236945ad8d94802f146438196a5027a16ecb0d863d0989005600980bb0022000405e8d2a802700440008097000e008c008c009000a02ec004800507ca0f0405985c10136004428996ab002a005c2ca859f0026178409490da802f02cc00283c12d5603a438e80c30109005600480050022144c05983c12d5602f41f285c10136005400e8017022a05d40bc801f086e03b4079852d0b16168c0868095077a25f448280211472369c0ec8f8c8043385c1038e2a803f001405981790a26170402f80510221005e0048011002a00142898e8f01660f04b55801702de05fc00f84370042158c0354021801200142898851087e3a3c05983c101ce0f942e0810d0c26025411483bd03424d9c078401f805e483200bc0090022026c00a801d002e03cc0044017800a0f0405980bd0a265aac1f285c10b160434309914d003e10dc00b902b0475007e002851301660f04b55858b021a170402f805101aa25f403d8d96803b001405985c107ca1c74040845c802b002400a80f2802f061c87d8850802b005421b80110012170400280b30782144cb5580bd0722007c391809b002e0f949d5852d003a04540ba8179012a214407f844306e225f43098831041e008413f81c528622414af1889c803b005421b80110012170400280b30782144cb5580bd0722007c391809b002e039c1f293ab003a05fc04a885101fe110c1b881a11132184c41882f122ba09fc2828905286247fa00ec52d002a10dc00880090b82001405983c10a265aac05e8391003e1c8c00b80e7016e19dc8a0801d006a0094178849f0a0a10ac5e94025835200940104035ac1e00141e080b30b8207dca478fc7061a1f7c0554025924e182c55b40219cfe314c834401d802a004400485c1000a02cc1e085132d5602f41c8801f0e46005c05b91412c1e14b421b872701ce0f949d5801d05e225f41de80952e120dfc815884b23fe28da00ec1a9041d005600480f30012170400280b300a2004402f83c1017a144cb558391002e00540bc8110802b002400285c10022017c00a801d016601441e085132d5602f41c880172ece00bc37e920d277e153c252816f00b623ea00fc51307ca183c06b8371086e21440b58858802f001408e871d086e0082008c009000a0f0405985c10136007c0088017004a00d42f585e0806b00142e080b300de0f940434025800a0f941e080b30b8203d408697510b1217849c790da802f00240028011017a007c00b848d013600d401280eb030a05ec0b880f301d6281400285c1016601bc1f293ab078217342a285430a7a01340218069268e1d5413a966680d32814034806d196a0c4c5524069877a043c4fa82f08087010c305858d124d009600f8009000a004405e85c1016601bc00b848d086e026c034800507ca02cc2e08025106201ae9d280f280d3026c0048017003e004401a817b000a1704059806f091a10dc1f283c100d25be4670865101de112c04896dd093e10ac4d74069800a0f0405e85c1016601bc21b83e50812009441893a50bc24d1c474828504ea5aba021ca0501f645341de934711a222c44668343116500d600480f300220024086801f000a1704059806f002e12341f283c10b1603ac0b8817b030200d4089914f2282112c35e854d0d7e043c0ae403580120044086858b01d605ec0028545016617041f2975101ea026c7cf823a8023007c0048011014e03ca008c00901e601a40048005016602f400f80e9002e123421b85c107ca4eac08086cd0d724d1c47483590cee0a1413e8275229a5cbc19c80fd0ace027c32d80710022010c62f8034808714b424683c1030e13d42048a93093e244c021842b06ca0ef43fe8471263d01a600480f3016e002405985c1000a0f94307975101ea02f400f80e9002e12349d5809b013e01c4252801100d20504040806a80d302dc004801f002e00141f280b30b82026c376808900d201ca044c0090166170400283e5275602dc307809f017a01c425286ed28625d4407a801f01d2005c246843701360c2c11d828504ea5cbc07e80358362037420d803480e702cc2e0800507ca4eac307809f017a01c425280112ea203d4074806b891a10dc8b1823b050a09d407e818709ea102454982f1093e10ac5eb8bab1ea6181c050403582f6214200fc009000a0f0405985c1252a007c01a859f0146178201ac00901e6005c24684370012001428e83c1017a007c74780250136170405983e5252a162c4184025851240acac2401f801200141e080b30b82026c00f85e10186002405980050782170400f85e10de24a5405e8391002e123404d8035086e00141e09295017a0e4401080b30b82178437886e50df214741f293ab1f8e0094309883104ee063c0e295a706b609ac0db841b002a03fa012c359072210dc2b58371053621440ba818b1096196c07c80e2804300141e092950a3a02cc06c877f06e2128200fc009000a0f0494a851d0166026c00f80210ea20402010c09b001200141e0851d252a02f400f8391002e123421b81050de200d406d81050166170400283e5275601c4252801102822a9401086131062) (ReplayFast.packedGroup 6 0x1832016c013003e00c438194d317ea031c1058078803f00140098703078a00bc005802d027a4f4c33a93d10a360274a3d847d0efa007c398402f869a004e00380310026034a006c025000e003200bc00b002d003e324800e803f007c0724027878a3f0c22694170836009a001c00300ad000659280008057553c0004029a85a0002013c003077900960568000803f055c000401d87da000200cc0670001005607b8a3e800f02d40004003811e0006005800700024a9c00a80188003005401f8001000e085c043400180b613dc2398015003a000400190f7004d00460148010802f05d485a910b08f612e200ac0170029001e01380bb000d005600380150446010200bc003004e082c10d821f000e022400b807e800f001c0128047003e02fa012c00500560834012401d8862027a008c01d00b2010c0084023a41219f4a9c40118022037c066401d8022009c05a80cc802302b405d80070065002e017801d001602f402f400b801600bc0088023003a144c001802701ee4da4947879f00a21e547479203008900be008800b0046000c95380268047002c01780270022088c000802310e100be05d801c80470494008401d801600740138011004a12340048005042e00aa00ec00b004a000c106802a80330064013820b0109006605d80388023002c00880850416002c0088039002b02ec013401180160044013800b0276000c05d972d0056012c10e803c8023088c00580412a3a002c105821f0111002e05a8061003a0184008800900321c4403080b1015a464c06880cd009e10fc005807507ae54fc40580c910ae0da2005c019002a0184047806729ea002c39583c500750046011801100160382008d51d0021006603091bd0011005605a801502b2018405a8009003204f437d834d27a6040ca494019816a0064034910f00c9006603480650032056428a95bf00c21914017916a803301a403280610012443c33e868107e211e4a3c815904e201848ee801880d301840568099012e002a032c51502b24c2c03080b50011018605680b5006b0014006c00d00690136600886e808702d4026820b0085017e05280b500bd010e00180728083082c020403b87e2130a018c0ad0007000c05d8005008d007e2f6809b0061000e04980030176007a018c0930005009e053806100f603cc030807b0b8200c41f283c1008600ec03785410a92009c030807b01660404034809500d6024423a852d0d9a046c335406180d6020c03b85ed006201a404a842b010201cc0f092350fee20043cc806100e218ac036823f045a5b2456c8b3f166e0194a558511169a2d0c233920280c301a404a808100e648d43fe8829010601dc2158060810301a404a808300ee010c01880810c5602bc03885050d3202da040c069012a10ac0418077011602042ab806d0bda08b411f8b3f1696504c2b6408b8bda00c41c2823f2ae601b2041c5ed006218a4036823f045a020c0398389166d020e018806d0b7a022c034809500d60d5491a87f70ff6200cb64806507c6144c747808107ae54fc3f5843f08ea4df40484069891a028c01880a100d202ac1f2808d0722020a034c0b300d2023404080ab00ee028403993c500d502de205840d176d02bea4594a9160e43f42058cc4811b02340148072811b01ac055807701ee02340388699016e019427f843108de209c3fc90f900d202cc057408d806202ac03b83bf0c4a145c2f7807300d600dc07b84310172480ca80879300da02443d887f9041a53641b28069011a14b440940b981ee02ac03b86f700d23ce487c40b780620f9401d806f0a1602dc3129085066a1fc438e844302de035c8e986f30ef902de018806d015601dc0388699016e03044f8857d0171030603680b30173083403440b7a9a6527c0fd40af815601dc0f08065006201c427f86990a320462055c031091a000c03d806b077e028403991fb01ee20043cc85190c464f6404040a780d2083403640a3800601ea021c043040e01b2050c0bd0061027e216803e8027087c009409b891a002204cc117009d025e98880088003000476e409580023792048c0011bad02360008ddc81130004756408780023aba042c0011d6902060008de080ff000474b407b800237b203bc0011bd101ce0008d1280e300046f7406f80023092036c0011bb501ae0008dde80d300046f540658002379a023c001008d017e0008d3680b7000476c405180023b4a026c0011a6501160008eda807b000401e404380023762020c0011d7500fe0008ed68073000401c4033800200ca018c001006100ee0008c228057000401540098002002201ac03b019d00be144828504f24bb40224025800201da00fc001091a17b4004400f8caa19042a0966e8013007c0048039013200940468007025a00cc91a80f710021e640079023281e00f2012c007006600fc91a401f801200e40188125085a001c01980f7003d002600e80090047082c03f40219ef602a200ec015003a008405680d1000e03340278037085a03dc91a87f70ffa20043da87990cae032c06496c9015253b49fa80c0804302b402e82070191007e3719368803b082c05c401581a602b4008801384120322008c21f01a5002605680ae8003005400e825b002a0024a5e801100021cda004c01d0022000400f9059002600240088001002e042a00fd4bd0029))) (q (ReplayFast.packedGroup 3 0x4c00380550dee146ca808b5b01a60984211804c802700c40038098801f00c4001820b00f9000e0088005001e18a4001800b004201d2001c005001e02cc00c801d0002000c005817b00524bb40134003801e0014000801d0c52189c06380b301a20f14005800301521c4c00b84ff0029003e00380130056001402a80c9078a1bdc28d800503fa082410380d300ba16ec33a800f0045004e01b80050166001c06880492bf601d2002c007000a004c3819481078a0edc0834005803e00c4002801b005a031a00dc00b003500b6009870324ca007c03c821100c500160028013027a00b4b7e4005802604f4005801f000a) (q (ReplayFast.packedGroup 1 0xd2000c005002618a400080310131000600280130c52004401880030016486c218805310de003c08a8c01003a0004ae08026802700c40018005078a) (ReplayFast.packedGroup 0 0x1000e000c004400180020032001c025000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39412 : (runProg 6 (evenMask 217) (s39412,get4 s39412 0) p39412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7621 u85 85),(R u1 Z3 1)⟩,⟨(R u22 Z1051 22),Z4726,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5966,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2840,Z6931,Z2840,Z2840⟩⟩,⟨⟨Z187,Z3886,Z7790,Z187⟩,⟨(R u91 Z1385 91),(R Z5138 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6350 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),Z7034,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,(R Z4274 u36 36),Z640,Z640⟩,⟨Z1532,(R Z5380 u36 36),Z1532,Z1532⟩,⟨Z2443,Z6622,Z2443,Z2443⟩,⟨Z3203,Z7160,Z3203,Z3203⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4540 u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1817,(R Z5703 u56 56),Z1817,Z1817⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6815 u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3316,(R Z7523 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7696 u98 98),(R u65 Z26 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),Z5005,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z2112,Z6026,Z2112,Z2112⟩,⟨Z2890,(R Z6965 u85 85),Z2890,Z2890⟩⟩,⟨⟨(R Z324 u8 8),(R Z4106 u56 56),Z7833,(R Z324 u8 8)⟩,⟨(R u27 Z1404 27),Z5165,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),(R (R Z6410 u85 85) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3093,Z7089,Z3093,Z3093⟩⟩,⟨⟨Z681,Z4372,Z681,Z681⟩,⟨(R u27 Z1565 27),(R Z5412 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z6723,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,Z7316,Z3247,Z3247⟩⟩,⟨⟨Z907,(R Z4588 u36 36),Z907,Z907⟩,⟨(R u101 Z1889 101),Z5750,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2688,(R Z6844 u98 98),Z2688,Z2688⟩,⟨Z3376,Z7543,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3780,(R Z7738 u98 98),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5053 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z6078,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),(R Z6993 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨Z1461,Z5190,Z1461,Z1461⟩,⟨Z2381,(R Z6494 u98 98),Z2381,Z2381⟩,⟨(R u121 Z3142 121),(R Z7118 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4428,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 Z1621 24),Z5557,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2574,Z6745,Z2574,Z2574⟩,⟨Z3276,(R Z7359 u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u27 Z954 27),(R Z4636 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1934 101),(R Z5776 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2729 101),Z6870,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3456,(R Z7579 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3839,(R Z7761 u98 98),(R u65 Z118 65)⟩,⟨(R u10 Z1324 10),(R Z5111 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2235 44),(R Z6130 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2950 57),Z7012,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4216 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u22 Z1505 22),(R Z5342 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2418,(R Z6564 u98 98),Z2418,Z2418⟩,⟨Z3183,(R Z7136 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z770,Z4486,Z770,Z770⟩,⟨(R (R Z1734 u36 36) u38 38),Z5606,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3299,(R Z7492 u85 85),Z3299,Z3299⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4680 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1985 101),(R Z5847 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2800,Z6892,Z2800,Z2800⟩,⟨Z3572,(R Z7597 u85 85),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7625 u85 85),(R u1 Z8 1)⟩,⟨(R u24 (R u22 Z1097 22) 24),Z4910,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u72 Z2055 72),(R Z5978 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2849,Z6950,Z2849,Z2849⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4052,Z7796,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6366,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7058 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z657,Z4284,Z657,Z657⟩,⟨Z1542,(R Z5386 u56 56),Z1542,Z1542⟩,⟨(R u44 Z2452 44),Z6680,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3207,Z7164,Z3207,Z3207⟩⟩,⟨⟨(R u1 Z836 1),Z4548,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1863,(R Z5714 u36 36),Z1863,Z1863⟩,⟨Z2675,Z6830,Z2675,Z2675⟩,⟨Z3326,(R Z7528 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,Z7706,(R u65 Z30 65)⟩,⟨Z1148,(R (R Z5017 u36 36) u56 56),Z1148,Z1148⟩,⟨(R u10 Z2126 10),Z6040,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z2897,(R Z6969 u85 85),Z2897,Z2897⟩⟩,⟨⟨Z352,Z4120,Z7839,Z352⟩,⟨(R u91 Z1423 91),(R Z5174 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R Z6417 u85 85),Z2365,Z2365⟩,⟨(R Z3101 u108 108),Z7093,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z691,Z4386,Z691,Z691⟩,⟨(R u91 Z1580 91),Z5525,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6728,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3258,(R Z7326 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z923,Z4600,Z923,Z923⟩,⟨(R u101 Z1893 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2692,Z6850,Z2692,Z2692⟩,⟨Z3385,Z7553,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7743 u98 98),(R u65 Z64 65)⟩,⟨(R u24 Z1206 24),Z5076,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2214,Z6085,Z2214,Z2214⟩,⟨(R u121 Z2936 121),(R Z6998 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4174 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1483,Z5228,Z1483,Z1483⟩,⟨Z2392,Z6512,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7123,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4442,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1644 80),Z5571,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2585,(R Z6766 u85 85),Z2585,Z2585⟩,⟨(R Z3286 u56 56),Z7371,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2740 101),Z6874,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3483,(R Z7584 u85 85),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7765 u98 98),(R u65 Z129 65)⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6138,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2954 57),Z7022,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4240 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,Z5362,Z1510,Z1510⟩,⟨Z2429,Z6572,Z2429,Z2429⟩,⟨Z3188,Z7141,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z807 80),Z4504,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1786 u36 36),(R Z5634 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2633,Z6800,Z2633,Z2633⟩,⟨Z3303,(R Z7497 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z1025,(R Z4696 u56 56),Z1025,Z1025⟩,⟨(R u101 Z1995 101),Z5851,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2804 u86 86),Z6897,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3579,(R Z7602 u85 85),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7632 u85 85),(R u1 Z18 1)⟩,⟨(R u22 Z1101 22),(R Z4942 u36 36),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u57 Z2067 57),Z5996,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,Z6955,Z2854,Z2854⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4080,Z7806,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,(R Z5151 u36 36),Z1394,Z1394⟩,⟨Z2341,Z6388,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7064,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z669,Z4296,Z669,Z669⟩,⟨Z1549,Z5397,Z1549,Z1549⟩,⟨Z2469,Z6700,Z2469,Z2469⟩,⟨Z3211,Z7169,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5732,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2679,Z6835,Z2679,Z2679⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7710,(R u65 Z34 65)⟩,⟨(R u24 Z1156 24),Z5022,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z6058,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R Z2909 u88 88),Z6984,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4142,Z7847,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1427 91),Z5178,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2369,(R Z6425 u85 85),Z2369,Z2369⟩,⟨(R u57 Z3106 57),(R Z7098 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4407 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1590 91),(R Z5538 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2553,Z6734,Z2553,Z2553⟩,⟨Z3263,(R Z7343 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z930 u86 86),(R Z4607 u56 56),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1897 101),(R Z5765 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2699,Z6855,Z2699,Z2699⟩,⟨Z3413,Z7557,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R Z7747 u98 98),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5082,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z6090,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z466 10),Z4182,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1496,(R (R Z5273 u36 36) u56 56),Z1496,Z1496⟩,⟨Z2403,(R Z6546 u98 98),Z2403,Z2403⟩,⟨Z3172,Z7127,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z754 80),(R Z4456 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1654 u88 88),(R Z5583 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2592 u98 98),Z6771,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3291,Z7383,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z982 91),(R Z4660 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z5793,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u22 Z2771 22),Z6880,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3519,(R (R Z7588 u85 85) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3868,Z7772,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),Z5125,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6160,Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z7026,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u22 Z1515 22),Z5372,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2433,Z6588,Z2433,Z2433⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4520,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1799,(R Z5649 u56 56),Z1799,Z1799⟩,⟨Z2644,Z6804,Z2644,Z2644⟩,⟨Z3307,(R Z7512 u98 98),Z3307,Z3307⟩⟩,⟨⟨Z1035,(R Z4710 u56 56),Z1035,Z1035⟩,⟨(R u101 Z1999 101),(R Z5863 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z6918,Z2824,Z2824⟩,⟨Z3613,(R Z7607 u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7692 u98 98),(R u65 Z22 65)⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z4981 u36 36),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u121 Z2100 121),Z6016,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R Z6960 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z298 u86 86),Z4094,Z7811,(R Z298 u86 86)⟩,⟨(R u27 Z1399 27),(R Z5156 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6400,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3069 44),Z7084,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z677 10),Z4304,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2476 80),(R Z6718 u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3239,(R Z7307 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u22 Z894 22),(R Z4572 u36 36),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u37 Z1879 37),Z5737,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2684,(R Z6839 u98 98),Z2684,Z2684⟩,⟨Z3359,Z7538,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7733 u98 98),(R u1 Z38 1)⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6066,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2923 57),Z6989,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4152 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1446,Z5184,Z1446,Z1446⟩,⟨Z2377,(R Z6438 u85 85),Z2377,Z2377⟩,⟨(R u121 Z3132 121),(R Z7103 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4414,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1597 91),(R Z5548 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3268,Z7351,Z3268,Z3268⟩⟩,⟨⟨(R Z934 u86 86),Z4620,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1902 101),(R Z5772 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2712 37),Z6860,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,Z7562,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7757 u98 98),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5086,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z6100,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),Z7007,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4198,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1501,(R Z5336 u56 56),Z1501,Z1501⟩,⟨Z2409,(R Z6556 u98 98),Z2409,Z2409⟩,⟨Z3179,(R Z7132 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R u80 Z759 80),Z4472,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,Z6776,Z2616,Z2616⟩,⟨Z3295,Z7391,Z3295,Z3295⟩⟩,⟨⟨(R u24 Z1001 24),Z4668,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1971 37),Z5814,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2790,Z6887,Z2790,Z2790⟩,⟨Z3563,(R (R Z7593 u85 85) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3879,Z7785,(R u72 Z173 72)⟩,⟨(R u91 Z1381 91),(R Z5134 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R Z6254 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),Z7030,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4264,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u22 Z1520 22),(R Z5376 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2437,Z6614,Z2437,Z2437⟩,⟨Z3199,Z7150,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4532,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1812,(R Z5665 u36 36),Z1812,Z1812⟩,⟨Z2649,(R Z6810 u85 85),Z2649,Z2649⟩,⟨Z3312,Z7517,Z3312,Z3312⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4718 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5871 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z6924,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3633,(R Z7611 u85 85),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7622 u85 85),(R u1 Z4 1)⟩,⟨Z1053,Z4728,Z1053,Z1053⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5968,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2841,(R Z6946 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z191,Z3890,Z7793,Z191⟩,⟨(R u91 Z1387 91),Z5139,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z6358,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,Z7035,Z2998,Z2998⟩⟩,⟨⟨Z643,(R Z4276 u36 36),Z643,Z643⟩,⟨Z1533,(R Z5381 u36 36),Z1533,Z1533⟩,⟨(R u44 Z2446 44),Z6626,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3204,Z7161,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z822 80),Z4542,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1850,(R Z5708 u36 36),Z1850,Z1850⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6816 u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3317,(R Z7525 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7697,(R u65 Z27 65)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5012 u36 36),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2117,Z6030,Z2117,Z2117⟩,⟨Z2891,(R Z6966 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z326,(R Z4108 u56 56),Z7834,Z326⟩,⟨Z1420,(R Z5168 u56 56),Z1420,Z1420⟩,⟨Z2356,(R (R Z6412 u85 85) u98 98),Z2356,Z2356⟩,⟨Z3096,Z7090,Z3096,Z3096⟩⟩,⟨⟨(R u10 Z688 10),Z4378,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1570 27),(R Z5414 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),Z6725,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3251,(R Z7321 u85 85),Z3251,Z3251⟩⟩,⟨⟨Z911,Z4592,Z911,Z911⟩,⟨(R u101 Z1890 101),Z5751,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2689,(R Z6845 u98 98),Z2689,Z2689⟩,⟨Z3380,Z7544,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3784,(R Z7739 u98 98),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1199 u88 88),Z5065,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6995 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4162,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨Z2382,(R Z6496 u98 98),Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7119,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z724,(R Z4432 u36 36),Z724,Z724⟩,⟨(R Z1629 u16 16),(R Z5568 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2578,Z6746,Z2578,Z2578⟩,⟨Z3277,(R Z7360 u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1935 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2732 101),Z6871,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,(R Z7580 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R Z7762 u98 98),(R u65 Z125 65)⟩,⟨Z1329,Z5112,Z1329,Z1329⟩,⟨(R u44 Z2236 44),Z6134,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2951 57),Z7013,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4220,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,(R Z5348 u56 56),Z1507,Z1507⟩,⟨Z2420,(R Z6566 u98 98),Z2420,Z2420⟩,⟨Z3184,Z7137,Z3184,Z3184⟩⟩,⟨⟨Z776,Z4488,Z776,Z776⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5608 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2627,(R Z6796 u98 98),Z2627,Z2627⟩,⟨Z3300,(R Z7493 u85 85),Z3300,Z3300⟩⟩,⟨⟨Z1013,Z4684,Z1013,Z1013⟩,⟨(R u101 Z1986 101),(R Z5848 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2801 u86 86),Z6893,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3574,(R Z7599 u85 85),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R Z7627 u85 85),(R u1 Z9 1)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z4911 u36 36),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u72 Z2056 72),(R Z5990 u98 98),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2850,Z6951,Z2850,Z2850⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4060,Z7803,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1391 91),(R Z5148 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,Z6370,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7059,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z665,Z4286,Z665,Z665⟩,⟨Z1545,Z5387,Z1545,Z1545⟩,⟨Z2463,Z6682,Z2463,Z2463⟩,⟨Z3208,Z7165,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z842 1),Z4550,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5715 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2676,Z6831,Z2676,Z2676⟩,⟨Z3327,(R Z7529 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7707,(R u65 Z31 65)⟩,⟨(R u24 Z1151 24),(R Z5018 u36 36),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2128 44),Z6046,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2899,(R Z6970 u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u72 Z380 72),Z4126,Z7843,(R u72 Z380 72)⟩,⟨(R u91 Z1424 91),Z5175,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2366,(R Z6418 u85 85),Z2366,Z2366⟩,⟨(R Z3102 u108 108),Z7094,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4396,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1584 91),(R Z5528 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,Z6729,Z2537,Z2537⟩,⟨Z3259,(R Z7328 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z924,Z4604,Z924,Z924⟩,⟨(R u101 Z1894 101),(R Z5758 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,Z6851,Z2693,Z2693⟩,⟨Z3388,Z7554,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R Z7744 u98 98),(R u65 Z67 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z5077,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R Z2217 u108 108),Z6086,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),(R Z6999 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4176 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1489,(R Z5231 u56 56),Z1489,Z1489⟩,⟨Z2394,(R Z6534 u98 98),Z2394,Z2394⟩,⟨Z3155,Z7124,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z751 80),Z4444,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1645,(R Z5577 u56 56),Z1645,Z1645⟩,⟨(R Z2588 u98 98),Z6768,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3288 u56 56),Z7372,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,(R (R Z5785 u36 36) u56 56),Z1958,Z1958⟩,⟨(R Z2748 u85 85),Z6875,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3489,(R Z7585 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R Z7766 u98 98),(R u65 Z130 65)⟩,⟨(R Z1356 u74 74),(R Z5117 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6139,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2955 57),Z7023,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4242,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u22 Z1511 22),Z5366,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2430,Z6580,Z2430,Z2430⟩,⟨Z3192,Z7142,Z3192,Z3192⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4508,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1787 u36 36),Z5636,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2639,Z6801,Z2639,Z2639⟩,⟨Z3304,(R Z7498 u85 85),Z3304,Z3304⟩⟩,⟨⟨Z1029,Z4700,Z1029,Z1029⟩,⟨(R u101 Z1996 101),Z5852,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2805 u86 86),Z6898,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3586,(R Z7603 u85 85),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7688 u98 98),(R u65 Z19 65)⟩,⟨(R u22 Z1102 22),(R Z4948 u56 56),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u57 Z2070 57),Z6006,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,Z6956,Z2855,Z2855⟩⟩,⟨⟨Z247,(R Z4084 u36 36),Z7807,Z247⟩,⟨(R u27 Z1395 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z6390,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7065,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z670,(R Z4298 u56 56),Z670,Z670⟩,⟨(R Z1550 u86 86),Z5398,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u80 Z2470 80),Z6713,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3219,Z7170,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),(R Z4562 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1869 u108 108),(R Z5734 u56 56),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2680,Z6836,Z2680,Z2680⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3749,Z7718,Z35⟩,⟨(R u24 Z1158 24),(R Z5025 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u10 Z2135 10),Z6060,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R Z2910 u88 88),Z6986,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u72 Z386 72),Z4146,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1428 91),(R Z5179 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R Z6426 u85 85),Z2371,Z2371⟩,⟨(R u57 Z3112 57),(R Z7099 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,(R Z4408 u56 56),Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z5542 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,(R Z6735 u85 85),Z2554,Z2554⟩,⟨Z3264,Z7345,Z3264,Z3264⟩⟩,⟨⟨(R Z931 u86 86),(R Z4608 u56 56),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1898 101),(R Z5767 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,Z6857,Z2700,Z2700⟩,⟨Z3415,Z7559,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R Z7754 u98 98),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5083,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z6093,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z7004,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4184,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1498 u85 85),(R Z5294 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R Z6550 u98 98),Z2404,Z2404⟩,⟨Z3173,(R Z7128 u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z755 80),Z4460,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨(R Z2593 u98 98),Z6773,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3292,Z7384,Z3292,Z3292⟩⟩,⟨⟨Z985,Z4662,Z985,Z985⟩,⟨(R u37 Z1962 37),(R Z5798 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6882,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3524,(R (R Z7589 u85 85) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3873,Z7775,(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),Z5126,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6162,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),Z7027,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,Z4252,Z560,Z560⟩,⟨Z1516,(R Z5373 u36 36),Z1516,Z1516⟩,⟨Z2434,Z6600,Z2434,Z2434⟩,⟨Z3196,Z7147,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z813 80),Z4524,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1801,Z5656,Z1801,Z1801⟩,⟨Z2645,Z6805,Z2645,Z2645⟩,⟨Z3308,Z7513,Z3308,Z3308⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4712 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z2000 101),(R Z5865 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2827 u56 56),Z6921,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3619,(R Z7608 u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7693 u98 98),(R u65 Z23 65)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z4987 u56 56),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u121 Z2102 121),Z6018,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2886,(R (R Z6961 u85 85) u98 98),Z2886,Z2886⟩⟩,⟨⟨Z300,Z4096,Z7814,Z300⟩,⟨(R u27 Z1400 27),Z5158,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),(R Z6405 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u44 Z3072 44),(R Z7085 u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 Z678 10),Z4308,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1558 27),Z5402,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u80 Z2477 80),Z6720,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3240,(R Z7310 u98 98),Z3240,Z3240⟩⟩,⟨⟨(R u22 Z896 22),(R (R Z4576 u36 36) u56 56),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1880 37),(R Z5747 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2685,(R Z6840 u98 98),Z2685,Z2685⟩,⟨Z3372,Z7540,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R Z7735 u98 98),(R u1 Z39 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5038 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6068,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2929 57),Z6990,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4154,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1447,(R Z5187 u56 56),Z1447,Z1447⟩,⟨Z2378,(R Z6441 u85 85),Z2378,Z2378⟩,⟨(R u121 Z3136 121),(R Z7104 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4416,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1598 91),(R Z5550 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2563,Z6742,Z2563,Z2563⟩,⟨Z3270,(R Z7354 u98 98),Z3270,Z3270⟩⟩,⟨⟨(R Z935 u86 86),Z4624,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1903 101),(R Z5773 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2714 37),Z6861,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,Z7563,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3833,(R Z7758 u98 98),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5104,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),Z6114,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z7008,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4204,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u22 Z1502 22),Z5337,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2411,(R Z6558 u98 98),Z2411,Z2411⟩,⟨Z3180,(R Z7133 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z760 80),(R Z4476 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5599,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,Z6777,Z2618,Z2618⟩,⟨Z3296,Z7394,Z3296,Z3296⟩⟩,⟨⟨(R u24 Z1002 24),Z4670,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1972 37),(R Z5819 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2791,(R Z6888 u85 85),Z2791,Z2791⟩,⟨Z3564,(R (R Z7594 u85 85) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3880,Z7786,(R u72 Z184 72)⟩,⟨(R u91 Z1382 91),Z5135,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z6256 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),Z7031,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4268,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1527,(R Z5377 u36 36),Z1527,Z1527⟩,⟨Z2438,Z6616,Z2438,Z2438⟩,⟨Z3200,Z7151,Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4536,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1813,(R (R Z5668 u36 36) u56 56),Z1813,Z1813⟩,⟨Z2651,(R Z6812 u85 85),Z2651,Z2651⟩,⟨Z3313,Z7518,Z3313,Z3313⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4720 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5954,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2834,Z6926,Z2834,Z2834⟩,⟨Z3635,(R Z7618 u85 85),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7623 u85 85),(R u1 Z5 1)⟩,⟨Z1068,Z4730,Z1068,Z1068⟩,⟨(R u72 Z2044 72),Z5974,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2842,Z6948,Z2842,Z2842⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3891,Z7794,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1388 91),Z5141,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R Z6362 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7036,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z644,Z4278,Z644,Z644⟩,⟨Z1538,Z5382,Z1538,Z1538⟩,⟨(R u44 Z2447 44),Z6658,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3205,Z7162,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4544,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1851,(R Z5710 u36 36),Z1851,Z1851⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6817 u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3319,(R Z7526 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7699,(R u65 Z28 65)⟩,⟨(R u22 Z1112 22),(R Z5013 u36 36),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u44 Z2119 44),Z6032,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2893,(R Z6967 u85 85),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z332 72),Z4112,Z7835,(R u72 Z332 72)⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,(R Z6414 u85 85),Z2358,Z2358⟩,⟨(R Z3099 u108 108),Z7091,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z689 10),Z4380,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),Z5415,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z6726,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R Z7322 u85 85) u98 98),Z3252,Z3252⟩⟩,⟨⟨Z913,Z4594,Z913,Z913⟩,⟨(R u101 Z1891 101),Z5752,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2690,(R Z6846 u98 98),Z2690,Z2690⟩,⟨Z3382,Z7545,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R Z7740 u98 98),(R u1 Z45 1)⟩,⟨(R u24 (R u22 Z1202 22) 24),Z5066,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u121 Z2934 121),(R Z6996 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1476,Z5192,Z1476,Z1476⟩,⟨Z2388,Z6498,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7120,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z739,Z4436,Z739,Z739⟩,⟨(R u80 Z1635 80),Z5569,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2580,Z6747,Z2580,Z2580⟩,⟨Z3280,(R Z7361 u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),(R Z5780 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2734 101),Z6872,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,(R Z7582 u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7763 u98 98),(R u65 Z126 65)⟩,⟨Z1344,Z5113,Z1344,Z1344⟩,⟨(R u44 Z2239 44),Z6136,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2952 57),Z7014,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4224,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1508 22),(R Z5353 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2421,(R Z6568 u98 98),Z2421,Z2421⟩,⟨Z3186,Z7139,Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4496,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1737 u38 38),(R Z5610 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2630,Z6797,Z2630,Z2630⟩,⟨Z3301,(R Z7495 u85 85),Z3301,Z3301⟩⟩,⟨⟨Z1018,Z4688,Z1018,Z1018⟩,⟨(R u101 Z1987 101),(R Z5849 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2802 u86 86),Z6895,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3575,(R Z7600 u85 85),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R Z7629 u85 85),(R u1 Z10 1)⟩,⟨(R u24 (R u22 Z1099 22) 24),Z4914,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u72 Z2057 72),(R Z5992 u98 98),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2852,Z6953,Z2852,Z2852⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4072,Z7804,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1392 91),(R Z5149 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,Z6372,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7060,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z666,Z4288,Z666,Z666⟩,⟨(R Z1547 u86 86),Z5390,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2464,Z6690,Z2464,Z2464⟩,⟨Z3209,Z7166,Z3209,Z3209⟩⟩,⟨⟨Z852,Z4552,Z852,Z852⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5716 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩,⟨Z3339,(R Z7530 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,Z7708,(R u65 Z32 65)⟩,⟨(R u24 Z1152 24),(R Z5020 u36 36),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6050 u85 85),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2902,(R Z6982 u98 98),Z2902,Z2902⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4128,Z7845,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1425 91),Z5176,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z6419 u85 85),Z2367,Z2367⟩,⟨(R Z3103 u108 108),(R Z7096 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z699 80),Z4400,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1585 91),Z5533,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z6730,Z2541,Z2541⟩,⟨Z3260,(R Z7329 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z925,(R Z4605 u56 56),Z925,Z925⟩,⟨(R u101 Z1895 101),(R Z5759 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2694,Z6852,Z2694,Z2694⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3805,(R Z7745 u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z5078 u36 36),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2219 u108 108),Z6087,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7000 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4178,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1494 u85 85),(R Z5248 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2398,(R Z6536 u98 98),Z2398,Z2398⟩,⟨Z3158,Z7125,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z752 80),Z4448,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1648 80),(R Z5581 u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2590 u98 98),(R Z6769 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3289 u56 56),Z7373,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4658 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R Z5787 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,Z6876,Z2753,Z2753⟩,⟨Z3512,(R Z7586 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7767 u98 98),Z139⟩,⟨(R Z1357 u74 74),Z5120,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6154,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z7024,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4244,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,(R Z5369 u56 56),Z1513,Z1513⟩,⟨Z2431,Z6584,Z2431,Z2431⟩,⟨Z3193,Z7143,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z810 80),Z4512,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1788 u36 36),(R Z5647 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2641,Z6802,Z2641,Z2641⟩,⟨Z3305,(R Z7499 u85 85),Z3305,Z3305⟩⟩,⟨⟨Z1030,Z4704,Z1030,Z1030⟩,⟨(R u101 Z1997 101),(R Z5853 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z6899,Z2806,Z2806⟩,⟨Z3593,(R Z7604 u85 85),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7689 u98 98),(R u65 Z20 65)⟩,⟨(R u22 Z1103 22),Z4970,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u121 Z2093 121),Z6008,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,Z6957,Z2856,Z2856⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4088,Z7808,(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1397 27),(R Z5154 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,Z6394,Z2345,Z2345⟩,⟨Z3052,Z7066,Z3052,Z3052⟩⟩,⟨⟨Z671,(R Z4300 u56 56),Z671,Z671⟩,⟨(R Z1551 u86 86),(R Z5399 u56 56),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u80 Z2471 80),Z6715,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3233,Z7171,Z3233,Z3233⟩⟩,⟨⟨Z883,(R Z4564 u36 36),Z883,Z883⟩,⟨(R (R Z1870 u98 98) u108 108),Z5735,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2681,Z6837,Z2681,Z2681⟩,⟨Z3353,Z7535,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z7719,(R u1 Z36 1)⟩,⟨Z1164,Z5026,Z1164,Z1164⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6062 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2911 u88 88),Z6987,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4148,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1429 91),Z5180,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R Z6429 u85 85),Z2374,Z2374⟩,⟨(R u57 Z3117 57),(R Z7101 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4410,Z706,Z706⟩,⟨(R u91 Z1592 91),(R Z5544 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2555,Z6737,Z2555,Z2555⟩,⟨Z3265,Z7347,Z3265,Z3265⟩⟩,⟨⟨(R Z932 u86 86),Z4612,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1899 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),Z6858,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3417,Z7560,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R Z7755 u98 98),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5084 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),Z6094,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z7005,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4188,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1499 u85 85),Z5331,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z6552 u98 98),Z2406,Z2406⟩,⟨Z3174,(R Z7129 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u80 Z757 80),Z4464,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5591,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,Z6774,Z2594,Z2594⟩,⟨Z3293,Z7387,Z3293,Z3293⟩⟩,⟨⟨Z989,Z4664,Z989,Z989⟩,⟨(R u37 Z1969 37),Z5799,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z6883,Z2781,Z2781⟩,⟨Z3545,(R (R Z7591 u85 85) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,Z7782,(R Z165 u36 36)⟩,⟨(R u91 Z1379 91),Z5127,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R Z6242 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),Z7028,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4258,Z565,Z565⟩,⟨(R u22 Z1517 22),(R Z5374 u36 36),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2435,Z6606,Z2435,Z2435⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4526,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1808,(R Z5659 u56 56),Z1808,Z1808⟩,⟨Z2646,(R Z6807 u85 85),Z2646,Z2646⟩,⟨Z3310,Z7514,Z3310,Z3310⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4714 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2009,(R Z5869 u56 56),Z2009,Z2009⟩,⟨(R Z2829 u56 56),(R Z6922 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3620,(R Z7609 u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7694 u98 98),(R u65 Z24 65)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z5002 u36 36),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u121 Z2106 121),Z6021,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2887,(R Z6962 u85 85),Z2887,Z2887⟩⟩,⟨⟨(R Z322 u8 8),Z4100,Z7816,(R Z322 u8 8)⟩,⟨(R u27 Z1401 27),(R Z5161 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),(R Z6406 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3074,Z7086,Z3074,Z3074⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨(R u27 Z1559 27),(R Z5404 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2481 80),(R Z6721 u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3245,Z7311,Z3245,Z3245⟩⟩,⟨⟨Z898,(R Z4580 u36 36),Z898,Z898⟩,⟨(R u37 Z1885 37),(R Z5748 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2686,(R Z6842 u98 98),Z2686,Z2686⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3763,(R Z7736 u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5039,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6070,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6991,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4156,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1455,(R Z5188 u56 56),Z1455,Z1455⟩,⟨Z2379,(R Z6442 u85 85),Z2379,Z2379⟩,⟨(R u121 Z3137 121),(R Z7105 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4420,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1603,Z5552,Z1603,Z1603⟩,⟨Z2568,Z6743,Z2568,Z2568⟩,⟨Z3271,(R Z7356 u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z941 27),Z4628,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1904 101),(R Z5774 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2716 37),Z6862,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3449,Z7566,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R Z7759 u98 98),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5105 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),(R Z6117 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2947 57),Z7010,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z483 10),Z4210,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1503,Z5338,Z1503,Z1503⟩,⟨Z2414,(R Z6560 u98 98),Z2414,Z2414⟩,⟨Z3181,(R Z7134 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z765,Z4478,Z765,Z765⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5601,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2621,Z6778,Z2621,Z2621⟩,⟨Z3297,(R Z7490 u85 85),Z3297,Z3297⟩⟩,⟨⟨Z1003,Z4672,Z1003,Z1003⟩,⟨(R u37 Z1973 37),Z5820,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2793,Z6890,Z2793,Z2793⟩,⟨Z3568,(R (R Z7595 u85 85) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3881,Z7787,(R u72 Z185 72)⟩,⟨(R u91 Z1383 91),Z5136,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6262,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z7032,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4270,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1529,(R (R Z5378 u36 36) u56 56),Z1529,Z1529⟩,⟨(R u44 Z2440 44),Z6618,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3201,Z7158,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z819 80),(R Z4538 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1814,(R Z5689 u56 56),Z1814,Z1814⟩,⟨Z2656,(R Z6813 u85 85),Z2656,Z2656⟩,⟨Z3314,Z7520,Z3314,Z3314⟩⟩,⟨⟨(R u22 Z1044 22),Z4722,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5956,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2837,Z6927,Z2837,Z2837⟩,⟨Z3637,(R Z7619 u85 85),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7624 u85 85),(R u1 Z7 1)⟩,⟨(R u24 (R u22 Z1096 22) 24),Z4732,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2054,(R Z5977 u85 85),Z2054,Z2054⟩,⟨Z2847,(R Z6949 u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4050,Z7795,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1389 91),(R Z5144 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R Z6364 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7054,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z650,Z4280,Z650,Z650⟩,⟨Z1539,Z5383,Z1539,Z1539⟩,⟨Z2449,Z6660,Z2449,Z2449⟩,⟨Z3206,Z7163,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z826 80),Z4546,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1854,(R (R Z5713 u36 36) u56 56),Z1854,Z1854⟩,⟨Z2674,(R Z6829 u98 98),Z2674,Z2674⟩,⟨Z3321,(R Z7527 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,Z7701,(R u65 Z29 65)⟩,⟨(R u22 Z1115 22),(R Z5014 u36 36),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2122,Z6038,Z2122,Z2122⟩,⟨Z2896,(R Z6968 u85 85),Z2896,Z2896⟩⟩,⟨⟨(R u72 Z334 72),Z4116,Z7836,(R u72 Z334 72)⟩,⟨(R u91 Z1422 91),Z5172,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z6416 u85 85),Z2361,Z2361⟩,⟨Z3100,Z7092,Z3100,Z3100⟩⟩,⟨⟨(R u10 Z690 10),(R Z4384 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1572 27),Z5417,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z6727,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3257,(R Z7324 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z918,Z4596,Z918,Z918⟩,⟨(R u101 Z1892 101),(R Z5754 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2691,(R Z6847 u98 98),Z2691,Z2691⟩,⟨Z3384,Z7552,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R Z7742 u98 98),(R u65 Z62 65)⟩,⟨(R u24 (R u22 Z1203 22) 24),Z5072,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z2211,Z6084,Z2211,Z2211⟩,⟨(R u121 Z2935 121),(R Z6997 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4168,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1477,(R Z5204 u56 56),Z1477,Z1477⟩,⟨Z2389,Z6510,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7122,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4440,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1642 80),Z5570,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2582,Z6765,Z2582,Z2582⟩,⟨Z3283,Z7366,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z970 91),Z4648,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1940 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2738 101),Z6873,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3465,(R Z7583 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7764 u98 98),(R u65 Z127 65)⟩,⟨Z1351,Z5115,Z1351,Z1351⟩,⟨(R u44 Z2242 44),Z6137,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2953 57),Z7015,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4228,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1509 22),Z5356,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2427,Z6570,Z2427,Z2427⟩,⟨Z3187,Z7140,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z806 80),(R Z4500 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1765,(R Z5621 u56 56),Z1765,Z1765⟩,⟨Z2632,Z6798,Z2632,Z2632⟩,⟨Z3302,(R Z7496 u85 85),Z3302,Z3302⟩⟩,⟨⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u101 Z1988 101),Z5850,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2803 u86 86),Z6896,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3577,(R Z7601 u85 85),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R Z7630 u85 85),(R u1 Z11 1)⟩,⟨(R u22 Z1100 22),(R Z4917 u56 56),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2058,Z5994,Z2058,Z2058⟩,⟨Z2853,Z6954,Z2853,Z2853⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4076,Z7805,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),(R Z5150 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z6386,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7062,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z668,Z4292,Z668,Z668⟩,⟨(R Z1548 u86 86),Z5394,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u80 Z2465 80),Z6696,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3210,Z7167,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z859 65),(R Z4556 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1867 u98 98),Z5718,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2678,Z6834,Z2678,Z2678⟩,⟨Z3341,Z7531,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,Z7709,(R u65 Z33 65)⟩,⟨(R u24 Z1154 24),Z5021,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2131 44),(R Z6052 u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R Z2908 u88 88),Z6983,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u72 Z383 72),Z4140,Z7846,(R u72 Z383 72)⟩,⟨(R u91 Z1426 91),Z5177,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R Z6420 u85 85),Z2368,Z2368⟩,⟨Z3105,(R (R Z7097 u85 85) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z700 80),(R Z4406 u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1586 91),Z5535,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2544,Z6732,Z2544,Z2544⟩,⟨Z3262,(R Z7331 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z929,(R Z4606 u56 56),Z929,Z929⟩,⟨(R u101 Z1896 101),(R Z5761 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2695,Z6854,Z2695,Z2695⟩,⟨Z3412,Z7556,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R Z7746 u98 98),Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5081,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z6088,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),Z7001,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z463 10),Z4180,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1495 u85 85),(R Z5264 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,(R Z6538 u98 98),Z2401,Z2401⟩,⟨Z3160,Z7126,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z753 80),Z4452,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1651 80),(R Z5582 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2591 u98 98),Z6770,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3290 u56 56),Z7374,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4659 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z5789,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2758,Z6877,Z2758,Z2758⟩,⟨Z3515,(R Z7587 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7770,Z141⟩,⟨(R Z1358 u74 74),Z5124,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6158,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2973 121),Z7025,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4246,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1514 22),Z5370,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2432,Z6586,Z2432,Z2432⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4516 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1796,(R Z5648 u56 56),Z1796,Z1796⟩,⟨Z2642,Z6803,Z2642,Z2642⟩,⟨Z3306,(R Z7500 u85 85),Z3306,Z3306⟩⟩,⟨⟨Z1031,Z4708,Z1031,Z1031⟩,⟨(R u101 Z1998 101),(R Z5857 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2817,Z6900,Z2817,Z2817⟩,⟨Z3595,(R Z7606 u85 85),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R Z7691 u98 98),(R u65 Z21 65)⟩,⟨(R u22 Z1105 22),Z4980,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u121 Z2096 121),Z6014,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,Z6958,Z2857,Z2857⟩⟩,⟨⟨(R u72 Z284 72),Z4092,Z7809,(R u72 Z284 72)⟩,⟨(R u27 Z1398 27),(R Z5155 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6398,Z2348,Z2348⟩,⟨(R u44 Z3064 44),(R Z7082 u85 85),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R u10 Z676 10),Z4302,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1552 u86 86),Z5400,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2475,Z6717,Z2475,Z2475⟩,⟨Z3234,Z7172,Z3234,Z3234⟩⟩,⟨⟨Z887,(R Z4568 u36 36),Z887,Z887⟩,⟨(R u37 Z1878 37),Z5736,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2683,Z6838,Z2683,Z2683⟩,⟨Z3355,Z7537,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3754,Z7724,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6064 u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z6988,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4150 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1430 91),(R Z5183 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,(R Z6434 u85 85),Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R Z7102 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4412,Z707,Z707⟩,⟨(R u91 Z1596 91),(R (R Z5547 u36 36) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2557,(R Z6738 u98 98),Z2557,Z2557⟩,⟨Z3267,Z7349,Z3267,Z3267⟩⟩,⟨⟨Z933,Z4616,Z933,Z933⟩,⟨(R u101 Z1901 101),(R Z5771 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2710 37),Z6859,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3420,Z7561,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R Z7756 u98 98),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5085,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z6098,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2943 121),Z7006,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4192,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1500,Z5333,Z1500,Z1500⟩,⟨Z2407,(R Z6554 u98 98),Z2407,Z2407⟩,⟨Z3178,(R Z7131 u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z758 80),Z4468,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5594 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6775,Z2600,Z2600⟩,⟨Z3294,Z7390,Z3294,Z3294⟩⟩,⟨⟨(R u24 Z995 24),Z4666,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1970 37),(R Z5811 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z6885,Z2784,Z2784⟩,⟨Z3550,(R (R Z7592 u85 85) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3875,Z7783,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),Z5131,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z6250,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),Z7029,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4260,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u22 Z1518 22),(R Z5375 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2436 44),Z6610,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3198,Z7149,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z816 80),Z4528,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1811,Z5661,Z1811,Z1811⟩,⟨Z2647,(R (R Z6808 u85 85) u98 98),Z2647,Z2647⟩,⟨Z3311,Z7516,Z3311,Z3311⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4716 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2011,(R Z5870 u56 56),Z2011,Z2011⟩,⟨(R Z2830 u56 56),Z6923,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3632,(R Z7610 u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7695 u98 98),(R u65 Z25 65)⟩,⟨(R u24 (R u22 Z1109 22) 24),Z5003,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u121 Z2109 121),Z6022,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2888,(R Z6963 u85 85),Z2888,Z2888⟩⟩,⟨⟨(R Z323 u8 8),Z4104,Z7817,(R Z323 u8 8)⟩,⟨(R u27 Z1403 27),Z5163,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),(R Z6408 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3089,Z7087,Z3089,Z3089⟩⟩,⟨⟨Z680,Z4370,Z680,Z680⟩,⟨(R u27 Z1560 27),(R Z5408 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2482 u108 108),Z6722,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3246,Z7312,Z3246,Z3246⟩⟩,⟨⟨(R u22 Z901 22),(R Z4584 u36 36),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5749 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2687,(R Z6843 u98 98),Z2687,Z2687⟩,⟨Z3375,Z7542,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7737 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5041,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R Z6992 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4158,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1457,(R Z5189 u56 56),Z1457,Z1457⟩,⟨Z2380,(R Z6448 u85 85),Z2380,Z2380⟩,⟨(R u121 Z3138 121),(R Z7106 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4424,Z717,Z717⟩,⟨Z1606,(R Z5555 u56 56),Z1606,Z1606⟩,⟨Z2571,Z6744,Z2571,Z2571⟩,⟨Z3274,(R Z7358 u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),Z4632,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1933 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2722,Z6869,Z2722,Z2722⟩,⟨Z3452,(R (R Z7578 u85 85) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3837,(R Z7760 u98 98),(R u65 Z117 65)⟩,⟨Z1307,Z5108,Z1307,Z1307⟩,⟨(R u44 Z2233 44),(R Z6118 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2948 57),Z7011,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4212,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1504,Z5339,Z1504,Z1504⟩,⟨Z2416,(R Z6561 u98 98),Z2416,Z2416⟩,⟨Z3182,(R Z7135 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z768,Z4480,Z768,Z768⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5604 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2623,(R Z6793 u85 85),Z2623,Z2623⟩,⟨Z3298,(R (R Z7491 u85 85) u98 98),Z3298,Z3298⟩⟩,⟨⟨Z1005,Z4676,Z1005,Z1005⟩,⟨(R u37 Z1974 37),Z5844,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2796,(R Z6891 u98 98),Z2796,Z2796⟩,⟨Z3570,(R (R Z7596 u85 85) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3882,Z7788,(R u72 Z186 72)⟩,⟨(R u91 Z1384 91),Z5137,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z6292,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z7033,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z621,Z4272,Z621,Z621⟩,⟨Z1530,(R Z5379 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2441 44),Z6621,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3202,Z7159,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4539 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨Z2662,(R Z6814 u85 85),Z2662,Z2662⟩,⟨Z3315,(R Z7522 u98 98),Z3315,Z3315⟩⟩,⟨⟨(R u22 Z1047 22),Z4724,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5958,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2839,Z6928,Z2839,Z2839⟩,⟨Z3639,(R Z7620 u85 85),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39412 ok39412)
