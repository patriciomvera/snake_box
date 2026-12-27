import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s38212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 8781289765007005958152) (lf 57349)) (node (lf 811043) (lf 1116999920575774750) (lf 8781587036667273412678) (lf 811043)) (node (lf 4228341807) (lf 8486258962213521129496) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 7084387489496965791790) (lf 7181492323) (lf 7181492323))) (node (node (lf 7305658333200028598407) (lf 3359031) (lf 81373255860236) (lf 7305658333200028598407)) (node (lf 1417261) (lf 878307492130979886) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8486258964412544385052) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 9371846814931498893376) (lf 16712081609) (lf 16712081609))) (node (node (lf 29138736029701) (lf 3244397) (lf 882783600880680974) (lf 29138736029701)) (node (lf 1482805) (lf 963875882702389312) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 1080989265364287516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194349) (lf 1071955126732570632) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944730714125) (lf 1116976279800709144) (lf 103365099356196) (lf 15944730714125)) (node (lf 8254873627) (lf 1135030260728823904) (lf 8254873627) (lf 8254873627)) (node (lf 15101239449) (lf 9150395800859894513704) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 882808893070671932) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204359) (lf 3293455) (lf 7231862342004387381256) (lf 1204359)) (node (lf 99517413531813) (lf 900827139132686376) (lf 8781650092559614853200) (lf 99517413531813)) (node (lf 1581121) (lf 9297969744653746339864) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382180388) (lf 1135039059170656302) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1171595) (lf 3522881) (lf 8191237151226128269324) (lf 1171595)) (node (lf 59926403915789) (lf 1116999921649516590) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 7379481341585722294300) (lf 1646729) (lf 1646729)) (node (lf 909419) (lf 8412724213885960978504) (lf 909419) (lf 909419))) (node (node (lf 1237015) (lf 3375481) (lf 8781713106670514438158) (lf 1237015)) (node (lf 9002839869819446395028) (lf 954873085252239432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 9371720695450234617886) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 999876091076919308) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 810733704162213916) (lf 114360215797796) (lf 12684861581)) (node (lf 33539064504349) (lf 1117019164512288870) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255168603) (lf 9298167911833444024360) (lf 8255168603) (lf 8255168603)) (node (lf 70926889607277) (lf 107764153057348) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 882780302345797640) (lf 2483134469)) (node (lf 6912532515) (lf 1144006673658003496) (lf 6912532515) (lf 6912532515)) (node (lf 55531042054213) (lf 8486511163792654336024) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 8265042163909842763828) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1216014783430647814) (lf 3211601) (lf 129751768203276) (lf 1216014783430647814)) (node (lf 3154436111) (lf 1035935128759353396) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 8486313007608072929308) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 9372081019704308629600) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038683667218440) (lf 3441023) (lf 114359142055956) (lf 1261038683667218440)) (node (lf 1564839) (lf 963886881576763476) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 8412553054010376405022) (lf 16443416773) (lf 16443416773)) (node (lf 8389566517) (lf 1062947927880466446) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966579351) (lf 131951864864796) (lf 7674737350748855124028) (lf 14966579351)) (node (lf 95509714816837451367415836) (lf 1144052856904466556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701855) (lf 1080959579623637036) (lf 69825498701855) (lf 69825498701855)) (node (lf 69827243663455) (lf 14898937907) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1006706695) (lf 3522857) (lf 8707863076682223829000) (lf 1006706695)) (node (lf 2751766537) (lf 1008913530458210348) (lf 2751766537) (lf 2751766537)) (node (lf 98531217821735768226848834) (lf 6862900449926877265948) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870067985174806694) (lf 1080973874214535226) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3375457) (lf 7231862345302922264590) (lf 1204243)) (node (lf 4362461229) (lf 1008913531397734458) (lf 4362461229) (lf 4362461229)) (node (lf 5436465167) (lf 8265042150715703230492) (lf 5436465167) (lf 5436465167)) (node (lf 13503516619794991923246) (lf 882780298319126536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437539397651) (lf 837753102903230488) (lf 8191201130125690634266) (lf 32437539397651)) (node (lf 8120639513) (lf 131955757768790) (lf 8120639513) (lf 8120639513)) (node (lf 14967038103) (lf 9150620975343705309214) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 846761400327438362) (lf 1040503) (lf 1040503))) (node (node (lf 1843359) (lf 837756401438113822) (lf 8191291225207982391364) (lf 1843359)) (node (lf 139101174472861) (lf 9297861658262689251352) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 1080973873275011116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 5239505895649074839560) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 7305577260705321746440) (lf 155655)) (node (lf 55528894275619) (lf 1144021518340046878) (lf 130855172161606) (lf 55528894275619)) (node (lf 8523341855) (lf 9371720692151699734552) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 7379562416274619760686) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 40134926082057) (lf 3506487) (lf 7231862344203410636812) (lf 40134926082057)) (node (lf 892973) (lf 954870335063883822) (lf 892973) (lf 892973)) (node (lf 14027399367) (lf 9371702679952213475356) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664420122824) (lf 9298167925027583557696) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 83418980840614172431630340) (lf 3162479) (lf 8707754993589701623822) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 1026926277485690944) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 184724396580942) (lf 9298194926834138529820) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990160) (lf 806229005090111500) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10478020865789331144716) (lf 1143997877564981272) (lf 7305793448880598712356) (lf 10478020865789331144716)) (node (lf 138001528610971) (lf 1035953267949748324) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711950537) (lf 8486340035802906968104) (lf 16711950537) (lf 16711950537)) (node (lf 8523833403) (lf 1071960077420576828) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335435) (lf 3277077) (lf 8191093033839028895752) (lf 1335435)) (node (lf 125906229502117) (lf 1008898684836642856) (lf 1071971069114302544) (lf 125906229502117)) (node (lf 11806492703664705601592) (lf 8264979098121896673304) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681093) (lf 7379535397975390371892) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 147337511018500) (lf 3227973) (lf 7674737324360576057356) (lf 147337511018500)) (node (lf 130303739076749) (lf 1144021519413788718) (lf 130303739076749) (lf 130303739076749)) (node (lf 876635) (lf 8412499009715336232988) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 1135039060915486792) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3473785) (lf 693635715065659412) (lf 5838675991)) (node (lf 516147) (lf 1026930675532202056) (lf 516147) (lf 516147)) (node (lf 14698602707) (lf 1080959578684112926) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 98415686975500) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 878307490923020316) (lf 936838891037130788) (lf 17044242358287)) (node (lf 68723570860061) (lf 1144040762276560998) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844703002650) (lf 9150620980841263448104) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 13288529990) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8707754990291166740488) (lf 4630814725)) (node (lf 11342766215) (lf 810742500255236140) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 9150611964845915668504) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 9298122882434240004148) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 8781650055176219508748) (lf 7600842271574514024582)) (node (lf 7449468943) (lf 1116999922052169780) (lf 7449468943) (lf 7449468943)) (node (lf 8634058124478226382986) (lf 7379535384781250838556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 1144050660901109880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253527) (lf 702645109250031640) (lf 129752305074196) (lf 1253527)) (node (lf 2023591) (lf 1035944475614822484) (lf 2023591) (lf 2023591)) (node (lf 1098995421161226388) (lf 7379562407478526738462) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980582645) (lf 806234503185203220) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421577519247) (lf 1134992877333479452) (lf 114361826410556) (lf 87421577519247)) (node (lf 106115557187741) (lf 6420169582758764707864) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 7084360466799689891884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824383) (lf 15972810803) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543626759) (lf 3326251) (lf 1062924287440945160) (lf 1543626759)) (node (lf 11342766217) (lf 131952939196460) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768159698950) (lf 8412426952121298173980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081639) (lf 9150593969139103825978) (lf 16712081639) (lf 16712081639))) (node (node (lf 10134659219) (lf 3539297) (lf 8191093037137563779086) (lf 10134659219)) (node (lf 167128854790184) (lf 131953878720570) (lf 167128854790184) (lf 167128854790184)) (node (lf 7449862223) (lf 8265096193911231774748) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 891811141637423112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404224882845128286226) (lf 900803497686532120) (lf 7674737332057157451802) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 1135024763170685014) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 6641611585233067819048) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 846775147242684452) (lf 2089207) (lf 2089207))) (node (node (lf 15100780697) (lf 954849991749959710) (lf 122058944790596) (lf 15100780697)) (node (lf 139100905906333) (lf 6862900447727854010392) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 9371954890327439704108) (lf 1843297) (lf 1843297)) (node (lf 14167680482238421467232) (lf 7674476113383164837896) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 7231817306008113594376) (lf 548899)) (node (lf 55528894341157) (lf 878297596123529256) (lf 8781713137456840015942) (lf 55528894341157)) (node (lf 17114341567) (lf 9371729699350954491928) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 8265042160611307880494) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152083657170950) (lf 3440955) (lf 8707601870102859120652) (lf 9740205152083657170950)) (node (lf 4094009357) (lf 1008913530592428078) (lf 4094009357) (lf 4094009357)) (node (lf 13490512009) (lf 7379472334386467536924) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664419893416) (lf 9298194946625347829824) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 117110136316053) (lf 3342703) (lf 8781587005880947834894) (lf 117110136316053)) (node (lf 101716973625493) (lf 131954281373760) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 9298275991627431346204) (lf 16174948557) (lf 16174948557)) (node (lf 1007715) (lf 1112496869495832588) (lf 1007715) (lf 1007715))) (node (node (lf 10537361557) (lf 878288799225069596) (lf 8707745998485074772004) (lf 10537361557)) (node (lf 1126003273486450842) (lf 1117018061242564708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227720) (lf 8265006128515753967656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980598971) (lf 1112503470323793988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597603) (lf 3473689) (lf 7231970428395444469768) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1035920282600914984) (lf 130857722298476) (lf 8412526037914533249156)) (node (lf 1597507) (lf 9297996766251510611992) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 9150422829054728552500) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988677) (lf 3211591) (lf 8781541968785162420236) (lf 11610988677)) (node (lf 129753983254668) (lf 878307492533633076) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794253) (lf 9297942725255005323292) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 9372081006510169096264) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3219847) (lf 8707601874500905631764) (lf 14429642887)) (node (lf 1515699) (lf 131954818244680) (lf 1515699) (lf 1515699)) (node (lf 46734814781461) (lf 7896017198347805163550) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 882803942785318926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431759) (lf 954870333855924252) (lf 11006902308) (lf 52231030431759)) (node (lf 35738221912093) (lf 138554572824700) (lf 35738221912093) (lf 35738221912093)) (node (lf 14698569883) (lf 9298275998224501112872) (lf 14698569883) (lf 14698569883)) (node (lf 139105000128748) (lf 1071965574978715718) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 8191291192222633558024) (lf 13221568645)) (node (lf 11745419399) (lf 864785695783780396) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 1144046256949018648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012120989734) (lf 9298276004821570879540) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1171593) (lf 3408215) (lf 1071933685718958092) (lf 1171593)) (node (lf 131404458745999) (lf 1144021519816441908) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 9150422815860589019164) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 630578718045208584) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253525) (lf 878288798956634136) (lf 7231862351899992031258) (lf 1253525)) (node (lf 3825639465) (lf 1117009268907638868) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 9150548917749667250206) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 936847138716516372) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 756691608145297438) (lf 12617515068) (lf 8191210140077751713934)) (node (lf 103916399599773) (lf 7379400274593406222360) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 7084387488397454164012) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443547838) (lf 1048695) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134560903) (lf 3260721) (lf 7305550241306580729868) (lf 10134560903)) (node (lf 828755251310133384) (lf 1135001673426501676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 9297870667660967264284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999657) (lf 9298185936127558189114) (lf 16711999657) (lf 16711999657))) (node (node (lf 14161207443) (lf 3539301) (lf 7305757407988951777294) (lf 14161207443)) (node (lf 434227) (lf 1135009370007896122) (lf 434227) (lf 434227)) (node (lf 14966989007) (lf 8486466129995403804700) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 936823497270362120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426501148690) (lf 1008889888743620632) (lf 8191291202118238208026) (lf 10404369013426501148690)) (node (lf 12416524441) (lf 1026943869671735392) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 1080959579355201576) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623476) (lf 936847139790258212) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1581209) (lf 1008893187278503966) (lf 8707863109667572662340) (lf 1581209)) (node (lf 9298023808194401632412) (lf 8264852997332330070040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585337444088922192) (lf 9298276000423524368428) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3162371) (lf 8781280757807751200776) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 8707556831907562078216) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 878304193193394216) (lf 129756331606096) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8264952076524132401176) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426180) (lf 9150593962542034059310) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11342651529) (lf 3309885) (lf 103363488743436) (lf 11342651529)) (node (lf 7315234853) (lf 1035935128356700206) (lf 7315234853) (lf 7315234853)) (node (lf 1646789) (lf 9297933718055750565916) (lf 1646789) (lf 1646789)) (node (lf 8255283307) (lf 1144046259633373248) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822230220957885309074) (lf 3473779) (lf 130851414065166) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 1135012668542779456) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855446076609906966728) (lf 6862945487022662680606) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 111830139851395718072385586) (lf 12013633548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186389) (lf 878296495806578716) (lf 108862657576996) (lf 103914386186389)) (node (lf 35738222026797) (lf 1144039659006836836) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867253129368) (lf 9371810772940340330536) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846250171) (lf 16577495108) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 7305793433487435923464) (lf 1409359877)) (node (lf 2751782947) (lf 1116985075893731368) (lf 2751782947) (lf 2751782947)) (node (lf 1630403) (lf 9298023787849274884120) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1080969475765305396) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3195211) (lf 8707800028486463782924) (lf 1171471)) (node (lf 385063) (lf 1008905281906409524) (lf 385063) (lf 385063)) (node (lf 1794255) (lf 7822230220953321111580) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517228) (lf 1135039062526099552) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10330428896601853558792) (lf 3473789) (lf 8191201126827155750932) (lf 10330428896601853558792)) (node (lf 2023609) (lf 1135017066589290568) (lf 2023609) (lf 2023609)) (node (lf 1531287650685190164) (lf 9150395795362336374814) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8121131093) (lf 9529876494) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579279) (lf 1026906486276390940) (lf 7305793462074738245692) (lf 10671579279)) (node (lf 68723570810925) (lf 1135043458626453624) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 6862972516317008347180) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104597409980) (lf 13959618640) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 11074183301) (lf 3408169) (lf 122054918258696) (lf 11074183301)) (node (lf 1384489) (lf 954857688331354156) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 6198817663272125448220) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 9298023806540972556346) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026907785) (lf 3539287) (lf 7674539167076483022862) (lf 14026907785)) (node (lf 130854635823246) (lf 900827140340645946) (lf 130854635823246) (lf 130854635823246)) (node (lf 1695823) (lf 1080969474154692636) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 806225706286743560) (lf 1957999) (lf 1957999))) (node (node (lf 1515673) (lf 878296495538143256) (lf 8707601877799440515098) (lf 1515673)) (node (lf 4362543129) (lf 1008923973604081750) (lf 4362543129) (lf 4362543129)) (node (lf 14967038163) (lf 9150593953745941037086) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 16577101844) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302681) (lf 783713205909569566) (lf 8707755023276515573828) (lf 1302681)) (node (lf 106115557138589) (lf 8412417942723020161048) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579599) (lf 1080969475228434476) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023841345) (lf 1071986465699643500) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8781289767206029213708) (lf 11208351879)) (node (lf 1342130966160048162) (lf 810743599766863918) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 40136939708425) (lf 6862945485923151052828) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112361) (lf 7822320312737077985344) (lf 16175112361) (lf 16175112361))) (node (node (lf 29138736029715) (lf 3506535) (lf 107761669537806) (lf 29138736029715)) (node (lf 1482931) (lf 900825487919087680) (lf 1482931) (lf 1482931)) (node (lf 13893165199) (lf 9150593952646429409308) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 16577003528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 1035911486507892760) (lf 129752707727386) (lf 8043618172539944263818)) (node (lf 4228358203) (lf 131956428857440) (lf 4228358203) (lf 4228358203)) (node (lf 14430052505) (lf 6862999535715749363752) (lf 14430052505) (lf 14430052505)) (node (lf 16712114361) (lf 999897534573559844) (lf 16712114361) (lf 16712114361))) (node (node (lf 1008911880251736216) (lf 1035935127282958366) (lf 1071964472044535876) (lf 1008911880251736216)) (node (lf 4362592315) (lf 9297870665461944008728) (lf 4362592315) (lf 4362592315)) (node (lf 1843409) (lf 7084360467899201519662) (lf 1843409) (lf 1843409)) (node (lf 3260675) (lf 7231763262812585050120) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 639585922467348488) (lf 155653)) (node (lf 11208532131) (lf 1134993976845107230) (lf 936857582734803014) (lf 11208532131)) (node (lf 4228341791) (lf 1080956279746527256) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 8412553062806469427246) (lf 15504023779) (lf 15504023779))) (node (node (lf 1122313) (lf 3408183) (lf 7305604284502109274124) (lf 1122313)) (node (lf 368677) (lf 900815592314437678) (lf 368677) (lf 368677)) (node (lf 13490512069) (lf 1080956280014962716) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 1080981571198697536) (lf 16712081577) (lf 16712081577))) (node (node (lf 46732801155093) (lf 3260781) (lf 7674737325460087685134) (lf 46732801155093)) (node (lf 33538661720085) (lf 963877535526600768) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 9150611967044938924060) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 98415418540040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537051025429) (lf 1116999920173121560) (lf 8191201135623248773156) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 1135030264486920288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711852233) (lf 9297969753449839362088) (lf 16711852233) (lf 16711852233)) (node (lf 8389615707) (lf 1112496872717058108) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 3326223) (lf 7305649318299359805448) (lf 1335431)) (node (lf 95119098552453) (lf 954855489308098600) (lf 999913475076243536) (lf 95119098552453)) (node (lf 8657575999) (lf 7379535382582227583000) (lf 8657575999) (lf 8657575999)) (node (lf 15906676963) (lf 1144046258425413678) (lf 15906676963) (lf 15906676963))) (node (node (lf 1269899) (lf 3547567) (lf 8707745985290935238668) (lf 1269899)) (node (lf 59927477723149) (lf 1135002772938129454) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 7822203199355556839452) (lf 745551) (lf 745551)) (node (lf 876643) (lf 1080987069293789256) (lf 876643) (lf 876643))) (node (node (lf 1677910035) (lf 3408249) (lf 1071934785230585870) (lf 1677910035)) (node (lf 9002857884217955877012) (lf 963880284506996808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 6641611579735509680158) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1112511163147206668) (lf 2007219) (lf 2007219))) (node (node (lf 103914386137229) (lf 878300893853155356) (lf 8191291207615796346916) (lf 103914386137229)) (node (lf 68723570860085) (lf 1135033559263707238) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 9371954888128416448552) (lf 6376087579) (lf 6376087579)) (node (lf 70926889558125) (lf 936857586157355078) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 7674737322161552801800) (lf 4630618117)) (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 9298167903037351002136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074083391570215076) (lf 1080973873811882036) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1216014783430770703) (lf 3244369) (lf 130851279847436) (lf 1216014783430770703)) (node (lf 7449468967) (lf 131953476067380) (lf 7449468967) (lf 7449468967)) (node (lf 1925339) (lf 1080962877084827676) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 9150621013826612281444) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261038683667202056) (lf 3277185) (lf 8191291198819703324692) (lf 1261038683667202056)) (node (lf 1564823) (lf 1008922877850550356) (lf 1564823) (lf 1564823)) (node (lf 14295802005) (lf 8486340030305348829214) (lf 14295802005) (lf 14295802005)) (node (lf 7852564565) (lf 1071955127135223822) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819095695) (lf 131954482839580) (lf 108864268189756) (lf 12819095695)) (node (lf 95509714830349899516968988) (lf 5829873772398985314328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451415) (lf 9150368781461153497132) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634616894) (lf 14899634270) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 8781650052977196253192) (lf 1543577607)) (node (lf 3825541129) (lf 1026915282369413164) (lf 3825541129) (lf 3825541129)) (node (lf 98530627489893313900199942) (lf 7822131141761518780444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175128805) (lf 9150485882748046737466) (lf 16175128805) (lf 16175128805))) (node (node (lf 1812111379) (lf 3440993) (lf 7305649321597894688782) (lf 1812111379)) (node (lf 4362461225) (lf 1026922978950807610) (lf 4362461225) (lf 4362461225)) (node (lf 6375989319) (lf 8486403079600620503068) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 882803942382665736) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738724379) (lf 878304192119652376) (lf 7305793443383040573466) (lf 50031738724379)) (node (lf 12953526453) (lf 131955758227542) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 9298194927933650157598) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 936847139119169562) (lf 974951) (lf 974951))) (node (node (lf 15101075615) (lf 864777999202385950) (lf 8707800059272789360708) (lf 15101075615)) (node (lf 103915996946589) (lf 6198817661073102192664) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 9150539918246993887276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590849) (lf 6051162634893771505672) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286727) (lf 3227913) (lf 7674512142180183867400) (lf 286727)) (node (lf 29140078370853) (lf 774711504212951080) (lf 13288603718) (lf 29140078370853)) (node (lf 12953575611) (lf 6862972505321892069400) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8486367060699206123566) (lf 1876069) (lf 1876069))) (node (node (lf 9740061028098481635332) (lf 3522871) (lf 7674584201973245181964) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 963865987097739310) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614601) (lf 6420241642551826022428) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664420122792) (lf 9371954901322555981888) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 83418980840616371454885892) (lf 3211631) (lf 891790800135438350) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 1026927930309902400) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 184724396580936) (lf 1117024659453181980) (lf 184724396580936) (lf 184724396580936)) (node (lf 958563) (lf 806234502648332300) (lf 958563) (lf 958563))) (node (node (lf 1279055281468424212) (lf 1144021517937393688) (lf 7674728330355460833316) (lf 1279055281468424212)) (node (lf 855787295844221082) (lf 1035953271707844708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101141145) (lf 1080966176425066536) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 891820490371940420) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 3375385) (lf 8707601867903835865096) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1008913530189774888) (lf 129757271130206) (lf 6641602578041397330052)) (node (lf 12953575613) (lf 8412553050711841521688) (lf 12953575613) (lf 12953575613)) (node (lf 130307497681061) (lf 8264979113515059462196) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 147337511141389) (lf 3293509) (lf 108861046964236) (lf 147337511141389)) (node (lf 130304812884109) (lf 837768496066019380) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486246157188972610) (lf 8486285986010308657180) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 1144046260170244168) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3506553) (lf 6936714443421567451156) (lf 5838725143)) (node (lf 417815) (lf 1026930679290298440) (lf 417815) (lf 417815)) (node (lf 14430134419) (lf 6862999530218191224862) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 135799082319884) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870927) (lf 900805696709787676) (lf 122056797306916) (lf 34636696870927)) (node (lf 35738221977645) (lf 136355549110392) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070931) (lf 1117024660258488360) (lf 14967070931) (lf 14967070931)) (node (lf 14020088513050675347516) (lf 16577511494) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 8781541966586139164680) (lf 9463472261)) (node (lf 15503532199) (lf 878300894926897196) (lf 15503532199) (lf 15503532199)) (node (lf 125908377182341) (lf 9298185917435860516888) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 1080987067951611956) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9597722761) (lf 3490133) (lf 999876091680899084) (lf 9597722761)) (node (lf 3154436111) (lf 1135006071473012788) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 8264979100320919928860) (lf 14027432133) (lf 14027432133)) (node (lf 139104127393965) (lf 1144052859924365436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893321) (lf 878287699444989976) (lf 130851816718356) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 131955623551060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 8265042151815214858270) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 846775146168942612) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 1135014318951071772) (lf 122058407919676) (lf 105014032031887)) (node (lf 139101174472891) (lf 6641530511643681980440) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 9150395803058917769260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 15973376110) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 1071931486695702536) (lf 2617368583)) (node (lf 12416524453) (lf 131954482970668) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093634) (lf 8486213928416270598172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128777) (lf 9298167921729048674362) (lf 16175128777) (lf 16175128777))) (node (node (lf 10403094675) (lf 3375461) (lf 8707601871202370748430) (lf 10403094675)) (node (lf 167130062766124) (lf 131954483085370) (lf 167130062766124) (lf 167130062766124)) (node (lf 6375989263) (lf 1080980469271134236) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 891787500996575240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404368998033204142098) (lf 900827138058944536) (lf 108861986488346) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 1135024766928781398) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 6862972514117985091624) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 882803944261713956) (lf 2023655) (lf 2023655))) (node (node (lf 1581213) (lf 954870333990141982) (lf 129755526299716) (lf 1581213)) (node (lf 7084401006900703232156) (lf 7379409281792660979736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329681) (lf 1117024660526923820) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421467200) (lf 76974940848136) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 7305604282303086018568) (lf 9518817198302440767492)) (node (lf 55528894275589) (lf 810740301231980584) (lf 1062958372301406278) (lf 55528894275589)) (node (lf 12819325103) (lf 6862999526919656341528) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918501) (lf 9371846805035894243374) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9740205152083657170948) (lf 3506491) (lf 738667313292935180) (lf 9740205152083657170948)) (node (lf 7315234829) (lf 1026916381881040942) (lf 7315234829) (lf 7315234829)) (node (lf 14027399365) (lf 8264916049926136627228) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664285675688) (lf 9371981922920320254016) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 117110136348821) (lf 3482023) (lf 936826796409225230) (lf 117110136348821)) (node (lf 134702591025317) (lf 131954483134528) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 9372062967922403770396) (lf 15101206729) (lf 15101206729)) (node (lf 1007699) (lf 891811141905858572) (lf 1007699) (lf 1007699))) (node (node (lf 10537361549) (lf 756690508633669660) (lf 8781532974780047196196) (lf 10537361549)) (node (lf 1126004372998078618) (lf 1117018065000661092) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008923978503880856) (lf 1080969474959999016) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816747) (lf 13153894451) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7305757404690416893960) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1035935127954047016) (lf 15838740588) (lf 8412526040113556504708)) (node (lf 565315) (lf 7379562404179991855128) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 9297996781644673400884) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611119757) (lf 3227975) (lf 891789700623810572) (lf 11611119757)) (node (lf 129754989961356) (lf 900827139937992756) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925325) (lf 9371729701549977747484) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 9150621006130030886998) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7231970434992514236436) (lf 7895918115861830975622)) (node (lf 1564857) (lf 131954818703432) (lf 1564857) (lf 1564857)) (node (lf 64327135043605) (lf 8264952079822667284510) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 891811142040076302) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 963877533110681628) (lf 8707863092075386617892) (lf 10551960982613777399830)) (node (lf 68723839311917) (lf 139654083993726) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846119067) (lf 9372062974519473537064) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054703804) (lf 108863664685126) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 8707800026287440527368) (lf 10000375941)) (node (lf 15503581351) (lf 878307491996762156) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 9298275989428408090648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 8265006138411358617658) (lf 16040911075) (lf 16040911075))) (node (node (lf 14026924169) (lf 3424599) (lf 81373390077966) (lf 14026924169)) (node (lf 104465350049934) (lf 864793392365174842) (lf 104465350049934) (lf 104465350049934)) (node (lf 13758931085) (lf 9297996768450533867548) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 806221308240166920) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268876937) (lf 756688309610414104) (lf 7305649328194964455450) (lf 10268876937)) (node (lf 3825639449) (lf 1135023667417153620) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248672278) (lf 9298122870339612098590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 1112503467102568468) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302685) (lf 878294296917508126) (lf 7674737355146901635140) (lf 1302685)) (node (lf 139100906021037) (lf 7822122132363240767512) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 9297996777246626889772) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148553160883421374) (lf 2023552) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208302727) (lf 3309873) (lf 78074720927756) (lf 11208302727)) (node (lf 3959808045) (lf 1135014320024813612) (lf 3959808045) (lf 3959808045)) (node (lf 8486466157489704943750) (lf 6346436651858344083484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 9150620990736868098106) (lf 15503794345) (lf 15503794345))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 103363622961166) (lf 7748434236364146507923)) (node (lf 483379) (lf 1135014320964337722) (lf 483379) (lf 483379)) (node (lf 16040730831) (lf 9298122869240100470812) (lf 16040730831) (lf 16040730831)) (node (lf 131407143362735) (lf 9127223304) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 8707800036183045177370) (lf 102815008792731)) (node (lf 16711622825) (lf 1026943873429831776) (lf 16711622825) (lf 16711622825)) (node (lf 16711950551) (lf 9150368779262130241576) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 11006271524) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1843353) (lf 1008913529518686238) (lf 8781650085962545086532) (lf 1843353)) (node (lf 9298010295745849426076) (lf 8412426949922274918424) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321425) (lf 9372062976718496792620) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 630578723212591112) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 8781343808202534502408) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 864783496760524840) (lf 130855843250256) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 8412526029114077249560) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426148) (lf 8486529190285791756334) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13490266249) (lf 3350935) (lf 7305793435686459179020) (lf 13490266249)) (node (lf 4094009357) (lf 131953073414190) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 9371720694350722990108) (lf 13490495625) (lf 13490495625)) (node (lf 893035) (lf 9298276011418640646208) (lf 893035) (lf 893035))) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 9530507278) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 1135014321366990912) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 8486258965512056012830) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 9396215820) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 783712106397941788) (lf 8707755005684329529380) (lf 103914386186381)) (node (lf 35738222026781) (lf 1144039662764933220) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867118911640) (lf 8486511172588747358248) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846119099) (lf 999906881429028932) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3277083) (lf 107761266884616) (lf 2483101701)) (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 9371810764144247308312) (lf 1728707) (lf 1728707)) (node (lf 134706081079493) (lf 9150449850652492824628) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 25840603750407) (lf 3293515) (lf 8781587004781436207116) (lf 25840603750407)) (node (lf 516143) (lf 1008913530995081268) (lf 516143) (lf 516143)) (node (lf 1925327) (lf 7896017197248293535772) (lf 1925327) (lf 1925327)) (node (lf 1639378441399468076) (lf 1144046261780856928) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1261021641035644936) (lf 3539325) (lf 107762072190996) (lf 1261021641035644936)) (node (lf 1564851) (lf 1135017070347386952) (lf 1564851) (lf 1564851)) (node (lf 14295916741) (lf 9297969747952281223198) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 12013649934) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819095707) (lf 1026927927893983260) (lf 107764756545596) (lf 12819095707)) (node (lf 68723570810909) (lf 1144050654123114616) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034719) (lf 7379481350381815316524) (lf 53332690034719) (lf 53332690034719)) (node (lf 2089087) (lf 16577593424) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 129751499767816) (lf 13221666949)) (node (lf 2751782949) (lf 954870334929666092) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 6346391615862070296604) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 9371810782835944980538) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712269) (lf 3490139) (lf 84671925010446) (lf 1712269)) (node (lf 1071961176664227982) (lf 954870335869190202) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465223) (lf 9150449837458353291292) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 806229004821676040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416393353) (lf 783709907374686232) (lf 738675009874329626) (lf 12416393353)) (node (lf 8120705081) (lf 1008923977362178134) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 9298167906335885885470) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 1071955127537877012) (lf 16443416757) (lf 16443416757))) (node (node (lf 12953313433) (lf 878297595452440606) (lf 8781541999571487998020) (lf 12953313433)) (node (lf 139101174472885) (lf 8486204919017992585240) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 9150449846254446313516) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 1112519965682810988) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 639588121490604044) (lf 13355835527)) (node (lf 1342130966965370924) (lf 878300895061114926) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120453641) (lf 7084306414808068325404) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 8265042170506912530496) (lf 16711983305) (lf 16711983305))) (node (node (lf 46730922074131) (lf 3539303) (lf 8191237152325639897102) (lf 46730922074131)) (node (lf 1532083) (lf 900827140743299136) (lf 1532083) (lf 1532083)) (node (lf 16040845519) (lf 9298167905236374257692) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 999897532694511624) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618171440365453450) (lf 1035935126880305176) (lf 130852219371546) (lf 8043618171440365453450)) (node (lf 4094124059) (lf 131956429316192) (lf 4094124059) (lf 4094124059)) (node (lf 16711868569) (lf 7084360464600666636328) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 1062947929356861476) (lf 16712114361) (lf 16712114361))) (node (node (lf 1335331) (lf 131951999672350) (lf 114362497499206) (lf 1335331)) (node (lf 4362592303) (lf 6641584554839210524696) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 8486313017503677579310) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 7305550239107557474312) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 6051198663690790535176) (lf 286725)) (node (lf 15235063971) (lf 1135014319085289502) (lf 122059079008326) (lf 15235063971)) (node (lf 8523341883) (lf 9150341748868272947224) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 9150422825756193669166) (lf 15772475619) (lf 15772475619))) (node (node (lf 40134925950983) (lf 3424567) (lf 84671790792716) (lf 40134925950983)) (node (lf 499757) (lf 900827139535339566) (lf 499757) (lf 499757)) (node (lf 110514274869385) (lf 9150341751067296202780) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174882985) (lf 1080987068756918336) (lf 16174882985) (lf 16174882985))) (node (node (lf 46732801187861) (lf 3309933) (lf 108861181181966) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 1008911878976176192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513262256791076936) (lf 9298185919634883772444) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16175194321) (lf 806222408020246540) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537051025421) (lf 1134990678310223896) (lf 8707709969688055742500) (lf 33537051025421)) (node (lf 105016045559963) (lf 1144037459983581280) (lf 105016045559963) (lf 105016045559963)) (node (lf 14295834777) (lf 7084387486198430908456) (lf 14295834777) (lf 14295834777)) (node (lf 8389615675) (lf 891816092325429308) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 3195157) (lf 7674584199774221926408) (lf 1597575)) (node (lf 125906229469349) (lf 954870334661230632) (lf 8781713142954398154832) (lf 125906229469349)) (node (lf 8657575997) (lf 7822257240352062128152) (lf 8657575997) (lf 8657575997)) (node (lf 15369789637) (lf 9298276001523035996206) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 3178821) (lf 8781532961585907662860) (lf 1155085)) (node (lf 103915460010125) (lf 1135014320159031342) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 7895990175650529263644) (lf 876623) (lf 876623)) (node (lf 1007723) (lf 9298167929425630068808) (lf 1007723) (lf 1007723))) (node (node (lf 2080579607) (lf 3424633) (lf 6051225691885624573972) (lf 2080579607)) (node (lf 466983) (lf 1008916277022687304) (lf 466983) (lf 466983)) (node (lf 14698586323) (lf 7895990176750040891422) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 1062947927746248716) (lf 2056439) (lf 2056439))) (node (node (lf 846763051944411276) (lf 878304192388087836) (lf 8707800041680603316260) (lf 846763051944411276)) (node (lf 33539064438813) (lf 1135033563021803622) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107586587) (lf 8486529186987256873000) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 13288128563) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 108860778528776) (lf 2483200005)) (node (lf 6912532487) (lf 783720902490964012) (lf 6912532487) (lf 6912532487)) (node (lf 11953940559313576148996) (lf 9371954879332323426328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 9298059832039456702516) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3293521) (lf 9396289548) (lf 9961593105864873598982)) (node (lf 4228243471) (lf 131954483036212) (lf 4228243471) (lf 4228243471)) (node (lf 1794187) (lf 9150395794262824747036) (lf 1794187) (lf 1794187)) (node (lf 132507057627309) (lf 9298276032309361573990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893333) (lf 3309953) (lf 8707800032884510294036) (lf 10268893333)) (node (lf 2023615) (lf 1026937272601968724) (lf 2023615) (lf 2023615)) (node (lf 16443416725) (lf 9150422816960100646942) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 98415821193230) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966579343) (lf 1116978478823964700) (lf 8707755018878469062716) (lf 14966579343)) (node (lf 106115557187765) (lf 6198808653873847435288) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 9371729710346070769708) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711701987074490430) (lf 14899142750) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 999873892657643528) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 1026927928967725100) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217785703672605851654) (lf 7895918118056491204636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 8486511182484352008250) (lf 16711999717) (lf 16711999717))) (node (node (lf 5570207763) (lf 3490145) (lf 7674584203072756809742) (lf 5570207763)) (node (lf 4362444841) (lf 1026927929907249210) (lf 4362444841) (lf 4362444841)) (node (lf 7449731143) (lf 1080973872201269276) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 1112496869227397128) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 32437673615379) (lf 864774700667502616) (lf 107762474844186) (lf 32437673615379)) (node (lf 12416622761) (lf 1117010364661170262) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 9298275992726942973982) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 10335182874) (lf 974935) (lf 974935))) (node (node (lf 1286297) (lf 878307491057238046) (lf 8781587035567761784900) (lf 1286297)) (node (lf 139100905971885) (lf 6420178589958019465240) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 9371900847131911159852) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 7231754255613330292744) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 81372987424776) (lf 548871)) (node (lf 55528357437477) (lf 878296496611885096) (lf 8707863110767084290118) (lf 55528357437477)) (node (lf 12953575599) (lf 7084333434206809341976) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 1080969475362652206) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205143286557491204) (lf 3359035) (lf 90169349013516) (lf 9740205143286557491204)) (node (lf 3020201997) (lf 963877534318641198) (lf 3020201997) (lf 3020201997)) (node (lf 1646791) (lf 6862963500321660567580) (lf 1646791) (lf 1646791)) (node (lf 1080990369708572840) (lf 1080989267780206656) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 99516339626131) (lf 3285391) (lf 114358739402766) (lf 99516339626131)) (node (lf 103916265447589) (lf 1035933476740448320) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948559) (lf 1135039057962696732) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 846775145632071692) (lf 958547) (lf 958547))) (node (node (lf 1279055281468424204) (lf 711654512359882780) (lf 107763145932836) (lf 1279055281468424204)) (node (lf 1126004373065261234) (lf 131956697292900) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711950489) (lf 9150422822457658785832) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 1112497972765573188) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3408153) (lf 8781388844198808289288) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1026913083346157608) (lf 130856782774366) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 8486340027006813945880) (lf 12953559225) (lf 12953559225)) (node (lf 125909316706469) (lf 8412553066105004310580) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1206988891270258692) (lf 3342661) (lf 8191246158425383026700) (lf 1206988891270258692)) (node (lf 103365704188044) (lf 878304193998700596) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695949) (lf 1080959578549895196) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 9298276015816687157320) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3539321) (lf 7231862348601457147924) (lf 14429642899)) (node (lf 319511) (lf 1035937874786959432) (lf 319511) (lf 319511)) (node (lf 8043744303020015894674) (lf 7379508364282998194206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 806234502782550030) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 900827138327379996) (lf 129753378816036) (lf 52228882915343)) (node (lf 35738221977629) (lf 136355549569144) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846151899) (lf 1135039058768003112) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 999907980940656710) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 891787501600555016) (lf 10000343173)) (node (lf 11745419427) (lf 837764098019508268) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 9150620972045170425880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219110) (lf 9298167918430513791028) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1171597) (lf 3539285) (lf 8781713105571002810380) (lf 1171597)) (node (lf 7449468943) (lf 1135014320561684532) (lf 7449468943) (lf 7449468943)) (node (lf 15906513101) (lf 8412553052910864777244) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 9372081032898448162936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268876937) (lf 711652313336627224) (lf 9933160468) (lf 10268876937)) (node (lf 1515577) (lf 131955624009812) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 8265096195010743402526) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 882803943187972116) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 1144000076588236828) (lf 129754989428796) (lf 122606218076303)) (node (lf 103916399665325) (lf 6862891440528599253016) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424395685918) (lf 9297969755648862617644) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1148555360443678942) (lf 1048627) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 6051171644292049518604) (lf 4764852231)) (node (lf 11342749833) (lf 1116987274916986924) (lf 11342749833) (lf 11342749833)) (node (lf 7896134315035445444742) (lf 1080950782456741916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128745) (lf 8486529196882861523002) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161191059) (lf 3391845) (lf 8781388847497343172622) (lf 14161191059)) (node (lf 167130062749736) (lf 1116994971498381370) (lf 167130062749736) (lf 167130062749736)) (node (lf 7449731087) (lf 9150539909450900865052) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735759) (lf 936823494652878856) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404369013426501156891) (lf 954846693215076376) (lf 8707755000186771390490) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 1144031962425442390) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 7084333443002902364200) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 1112496871106445348) (lf 2023639) (lf 2023639))) (node (node (lf 1843357) (lf 963857191004717086) (lf 130855037943876) (lf 1843357)) (node (lf 9298023808194401697964) (lf 7822131139562495524888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 193520556818512) (lf 1135039059036438572) (lf 193520556818512) (lf 193520556818512)) (node (lf 14167680482238421270592) (lf 8190984947447971807240) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 7674539163777948139528) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 878300894658461736) (lf 1071965571556163654) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 7084360455804573614104) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 8486511175887282241582) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13490004103) (lf 3522875) (lf 7231970430594467725324) (lf 13490004103)) (node (lf 4094009381) (lf 1026927929101942830) (lf 4094009381) (lf 4094009381)) (node (lf 14027399365) (lf 1080958479038251036) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 1117024661869101120) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 122055320911886) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 1116998270033264704) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 9372080982320913285148) (lf 16174948553) (lf 16174948553)) (node (lf 1007667) (lf 936847138179645452) (lf 1007667) (lf 1007667))) (node (node (lf 12684861595) (lf 878294296783290396) (lf 882795695508586532) (lf 12684861595)) (node (lf 1548349) (lf 1135032459752079460) (lf 1548349) (lf 1548349)) (node (lf 1117015867253227672) (lf 9150449844055423057960) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 13154803780) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1089541) (lf 3522841) (lf 103363220307976) (lf 1089541)) (node (lf 8412526040113757855876) (lf 131952670761000) (lf 15972958318) (lf 8412526040113757855876)) (node (lf 581699) (lf 7822284261949826400280) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 7822284277342989189172) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758734477) (lf 3490121) (lf 114358605185036) (lf 13758734477)) (node (lf 1062952877763625100) (lf 954870335466537012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 6862999529118679597084) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 1144046261109768278) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3391869) (lf 7305757411287486660628) (lf 1253401)) (node (lf 1515687) (lf 1117002668079775816) (lf 1515687) (lf 1515687)) (node (lf 1531287650685304852) (lf 8412526032412612132894) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389599349) (lf 1112497969141694478) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777367054) (lf 1008892087766876188) (lf 8781650068370359042084) (lf 10551960982613777367054)) (node (lf 68723839311901) (lf 139654084452478) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126021967331868826) (lf 9372080988917983051816) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000128700) (lf 13959299123) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 8781587002582412951560) (lf 11074117765)) (node (lf 15503515783) (lf 900814492802809900) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 9372062965723380514840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 1080969476167958586) (lf 15504007367) (lf 15504007367))) (node (node (lf 1712271) (lf 3473751) (lf 6051225688587089690638) (lf 1712271)) (node (lf 130854635823270) (lf 878307492936286266) (lf 130854635823270) (lf 130854635823270)) (node (lf 15906480269) (lf 7379562406379015110684) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 630578722608611336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393365) (lf 878294296514854936) (lf 7674584209669826576410) (lf 12416393365)) (node (lf 8120639541) (lf 1144030862913814612) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 8412724190796216795166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 9932529684) (lf 16980549813) (lf 16980549813))) (node (node (lf 12953313437) (lf 774706006654812190) (lf 108864805060676) (lf 12953313437)) (node (lf 139100906021021) (lf 7895909108658213191704) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612375) (lf 7822284272944942678060) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841401) (lf 1062971569863491678) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 8190993956846249820172) (lf 13355786375)) (node (lf 3959808035) (lf 1144008872681259052) (lf 3959808035) (lf 3959808035)) (node (lf 1646665) (lf 6420223628153316507676) (lf 1646665) (lf 1646665)) (node (lf 16712081637) (lf 9298194943326812946490) (lf 16712081637) (lf 16712081637))) (node (node (lf 1220629) (lf 3408231) (lf 7305793436785970806798) (lf 1220629)) (node (lf 417827) (lf 1144016569262653498) (lf 417827) (lf 417827)) (node (lf 14966972615) (lf 8486511165991677591580) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 12013600776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 1026904287253135384) (lf 936833393478991898) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 1035951068926492768) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101255833) (lf 9297942731852075089960) (lf 15101255833) (lf 15101255833)) (node (lf 1693419988264583224) (lf 12013830180) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15101075609) (lf 1026907585788018718) (lf 8781713136357328388164) (lf 15101075609)) (node (lf 9298023808193998979228) (lf 8486213926217247342616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 9372080991117006307372) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 5682236760618164142088) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 693629117995892744) (lf 1597573)) (node (lf 95119098552483) (lf 878307491728326696) (lf 13959692368) (lf 95119098552483)) (node (lf 17114325151) (lf 8486313005409049673752) (lf 17114325151) (lf 17114325151)) (node (lf 13134568224772871192612) (lf 9150620984139798331438) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7674728317161321299980) (lf 7379454317793297612932)) (node (lf 7315365933) (lf 131954482987054) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 6641611578635998052380) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 9372062987713613070400) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 8707863079980758712334) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1144019867797536832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1080956280149180446) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 16577036300) (lf 2056437) (lf 2056437))) (node (node (lf 10537312397) (lf 783712101566103580) (lf 8781541981979301953572) (lf 10537312397)) (node (lf 68723839311931) (lf 131956831969382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 1080987067146305576) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 1071964475467087940) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 6912548903) (lf 1134999474403246120) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9298122867041077215256) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 9298023803242437673012) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1215997190170861574) (lf 3342667) (lf 936825696897597452) (lf 1215997190170861574)) (node (lf 385039) (lf 1026919680415924276) (lf 385039) (lf 385039)) (node (lf 1695883) (lf 8264952078723155656732) (lf 1695883) (lf 1695883)) (node (lf 139104127639725) (lf 9298276029010826690656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1261038683667218452) (lf 3359103) (lf 7674737328758622568468) (lf 1261038683667218452)) (node (lf 1466535) (lf 1144024265844047944) (lf 1466535) (lf 1466535)) (node (lf 14295916693) (lf 7379535385880762466334) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 9530433550) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966579355) (lf 1035935127148740636) (lf 8707746011679214305340) (lf 14966579355)) (node (lf 68723570745373) (lf 1144050657881211000) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 8264925065921484406828) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 999913478498795600) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 130851011411976) (lf 13221798021)) (node (lf 2751782921) (lf 963877534184423468) (lf 2751782921) (lf 2751782921)) (node (lf 56629748359175) (lf 6420178592157042720796) (lf 56629748359175) (lf 56629748359175)) (node (lf 15503777959) (lf 8412616119798322495546) (lf 15503777959) (lf 15503777959))) (node (node (lf 1712265) (lf 3162463) (lf 8707556835206096961550) (lf 1712265)) (node (lf 1071961176664227982) (lf 963877535123947578) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376005711) (lf 9298023790048298139676) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 806234502379896840) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 878297595049787416) (lf 7231970438291049119770) (lf 1269787)) (node (lf 3825541145) (lf 1026938372113596502) (lf 3825541145) (lf 3825541145)) (node (lf 14430134423) (lf 8486529181489698734110) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040562678857908) (lf 806234503587856410) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15100797081) (lf 810734803673841694) (lf 891820486949388356) (lf 15100797081)) (node (lf 106115557073053) (lf 1080949682676662296) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 9298023798844391161900) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 129754385612908) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 6051198665889813790732) (lf 13355901063)) (node (lf 1342130966965354530) (lf 878304193596047406) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120437257) (lf 8264898035527627112476) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 1080973874617188416) (lf 16711983273) (lf 16711983273))) (node (node (lf 29139004497941) (lf 3178861) (lf 8707745986390446866446) (lf 29139004497941)) (node (lf 1466531) (lf 954868683447631936) (lf 1466531) (lf 1466531)) (node (lf 14966972559) (lf 9371954881531346681884) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 1062947927477813256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539877081226) (lf 131951597019160) (lf 10335813658) (lf 8043618172539877081226)) (node (lf 8254890043) (lf 1117015862219309152) (lf 8254890043) (lf 8254890043)) (node (lf 15101239497) (lf 8486313014205142695976) (lf 15101239497) (lf 15101239497)) (node (lf 2039993) (lf 1071955128611618852) (lf 2039993) (lf 2039993))) (node (node (lf 303139) (lf 131954482855966) (lf 8191291226307494019142) (lf 303139)) (node (lf 4362592287) (lf 6862945483724127797272) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 9150395804158429397038) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 78074452492296) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 7231790284410349322248) (lf 548869)) (node (lf 1351717) (lf 1144001176099864606) (lf 129755660517446) (lf 1351717)) (node (lf 4228243487) (lf 1080958478769815576) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 9297996778346138517550) (lf 15504007331) (lf 15504007331))) (node (node (lf 22541666164741) (lf 3473719) (lf 6936714439023520940044) (lf 22541666164741)) (node (lf 368653) (lf 954858787842981934) (lf 368653) (lf 368653)) (node (lf 14027399367) (lf 9297915703657241051164) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 9150593972437638709312) (lf 16711753897) (lf 16711753897))) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 8191246159524894654478) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1008913531800387648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 184723389923400) (lf 9150620974244193681436) (lf 184723389923400) (lf 184723389923400)) (node (lf 16175177937) (lf 806225706555179020) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 8781496945983028166692) (lf 33537050976269)) (node (lf 138001394393243) (lf 1144037463741677664) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711852185) (lf 8412553059507934543912) (lf 16711852185) (lf 16711852185)) (node (lf 8523833435) (lf 12616958003) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1204363) (lf 3227925) (lf 90169080578056) (lf 1204363)) (node (lf 99517413499013) (lf 963877533915988008) (lf 1062963869859545168) (lf 99517413499013)) (node (lf 8657575993) (lf 7896044216647034552344) (lf 8657575993) (lf 8657575993)) (node (lf 15369789605) (lf 7084387492795500675124) (lf 15369789605) (lf 15369789605))) (node (node (lf 147336437276676) (lf 3195205) (lf 882782501369053196) (lf 147336437276676)) (node (lf 130304812884133) (lf 1144009972192886830) (lf 130304812884133) (lf 130304812884133)) (node (lf 876611) (lf 8264925057125391384604) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 9371954905720602493000) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910023) (lf 3449251) (lf 84672327663636) (lf 1677910023)) (node (lf 466967) (lf 1008916280780783688) (lf 466967) (lf 466967)) (node (lf 14295916691) (lf 8264925058224903012382) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1071955127001006092) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 864776899690758172) (lf 8781587017975575740452) (lf 1302559)) (node (lf 68723570860077) (lf 1144040758518464614) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255135771) (lf 9298185926231953539112) (lf 8255135771) (lf 8255135771)) (node (lf 14020102025499227619436) (lf 13289021510) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 8191246156226359771144) (lf 4630683653)) (node (lf 11745435815) (lf 878297596391964716) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 8486529178191163850776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 9371846808334429126708) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11745353871) (lf 3342673) (lf 8707863078881247084556) (lf 11745353871)) (node (lf 7449600047) (lf 1116991672963498036) (lf 7449600047) (lf 7449600047)) (node (lf 1925259) (lf 9297969746852769595420) (lf 1925259) (lf 1925259)) (node (lf 139104127590605) (lf 1135043461646352504) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84122774184073) (lf 702645114081869848) (lf 122055723565076) (lf 84122774184073)) (node (lf 1368215) (lf 1026937276360065108) (lf 1368215) (lf 1368215)) (node (lf 134704470204565) (lf 9297996769550045495326) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 806229005626982420) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841503) (lf 1116999920441557020) (lf 8781541995173441486908) (lf 14966841503)) (node (lf 106115557187757) (lf 6346382606463792283672) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 6862999537914772619308) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 15839158380) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 8781713103371979554824) (lf 4764803079)) (node (lf 11342766245) (lf 1035935128222482476) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 8264852999531353325596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023721) (lf 1080987068354265146) (lf 15504023721) (lf 15504023721))) (node (node (lf 1812127763) (lf 3514795) (lf 90169483231246) (lf 1812127763)) (node (lf 1369129474180087848) (lf 1035935129162006586) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5302181903) (lf 9298059818845317169180) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735787) (lf 891787497708085256) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50031738740763) (lf 878307490654584856) (lf 8707745992987516633114) (lf 50031738740763)) (node (lf 12416622745) (lf 1117010368419266646) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1080958479843557416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 1062947928685772826) (lf 2040055) (lf 2040055))) (node (node (lf 12953297049) (lf 900806796221415454) (lf 936856483223175236) (lf 12953297049)) (node (lf 139100905971869) (lf 6641539518842936737816) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 1080987067414741036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 7305541231908302716936) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 6051225685288554807304) (lf 286739)) (node (lf 55528894308389) (lf 783718703467708456) (lf 8781650087062056714310) (lf 55528894308389)) (node (lf 12953575583) (lf 8264925054926368129048) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520101) (lf 9298023799943902789678) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 9740205152082650513412) (lf 3391803) (lf 8191093036038052151308) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 1008901983371526190) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 7084324429206577840156) (lf 13490512009) (lf 13490512009)) (node (lf 1117019166727536808) (lf 1080990367291850816) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 99516339658901) (lf 3309935) (lf 8191291195521168441358) (lf 99516339658901)) (node (lf 103916265447573) (lf 1035935129564659776) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 1144046257217454108) (lf 15101206733) (lf 15101206733)) (node (lf 958515) (lf 882803942651101196) (lf 958515) (lf 958515))) (node (node (lf 1279055281468375052) (lf 711654507528044572) (lf 8191237164420267802660) (lf 1279055281468375052)) (node (lf 9224227824150620029082) (lf 131956697751652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753881) (lf 9297996775047603634216) (lf 16711753881) (lf 16711753881)) (node (lf 16980599003) (lf 936856486645727300) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3424537) (lf 738665114269679624) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1026927928699289640) (lf 14899216478) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9150422813661565763608) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 8486340042399976734772) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246853) (lf 3162439) (lf 8707754992490189996044) (lf 10537246853)) (node (lf 129754989961380) (lf 864790093830291508) (lf 129754989961380) (lf 129754989961380)) (node (lf 1679555) (lf 9150368772665060474908) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 9372062992111659581512) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3187075) (lf 90169885884436) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1035937878545055816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1744981) (lf 7822230222052832739358) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 846775145766289422) (lf 1728691) (lf 1728691))) (node (node (lf 52228882882575) (lf 954848892238331932) (lf 130852890460196) (lf 52228882882575)) (node (lf 68723839311925) (lf 138554572365948) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070875) (lf 1144046258022760488) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527037) (lf 1062958375723958342) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 114358336749576) (lf 11074084997)) (node (lf 15503515811) (lf 878304193461829676) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 9298194924635115274264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238163494748198) (lf 9150620987438333214772) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14026924173) (lf 3359063) (lf 1062926486464200716) (lf 14026924173)) (node (lf 131403384938639) (lf 1144013270727770164) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432077) (lf 8486340029205837201436) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368016167084) (lf 98415686901772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416393365) (lf 711652308504789016) (lf 6936714446720102334490) (lf 12416393365)) (node (lf 4362543157) (lf 1117009265149542484) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 8265105202209998159902) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 891811142442729492) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 1144021518205829148) (lf 130854501072956) (lf 122608365592719)) (node (lf 139100906021045) (lf 7084252369413516525592) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658223678075989245982) (lf 9371756731943835041836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1148555360443678910) (lf 1466496) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 7231763265011608305676) (lf 9597689991)) (node (lf 12416524425) (lf 1116999921515298860) (lf 12416524425) (lf 12416524425)) (node (lf 8486430125394151096454) (lf 9150296715071022415900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 9150611983537613340730) (lf 16711999689) (lf 16711999689))) (node (node (lf 10403111059) (lf 3457381) (lf 7231970431693979353102) (lf 10403111059)) (node (lf 1466419) (lf 1116999922454822970) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 9298113862040845713436) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 936847137911209992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404369013426366930962) (lf 954870333587488792) (lf 114359544709146) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 1144031966183538774) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 8264925063722461151272) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 891811143516471332) (lf 2039929) (lf 2039929))) (node (node (lf 15101075613) (lf 963877533244899358) (lf 13154385988) (lf 15101075613)) (node (lf 9298023808194401697948) (lf 7895918115857467949080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 193522637217886) (lf 1144046258291195948) (lf 193522637217886) (lf 193522637217886)) (node (lf 14167680482238152835136) (lf 8707493781512778776584) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 84671522357256) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 837761898996252712) (lf 122059750096976) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 7896017195049270280216) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 1080987067548958766) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13490004101) (lf 3277117) (lf 7305757406889440149516) (lf 13490004101)) (node (lf 3020201997) (lf 1035923581135798318) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 9150359765465805717532) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1135039060378615872) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 129751902421006) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 1116999922857476160) (lf 134702859460773) (lf 134702859460773)) (node (lf 16175079633) (lf 6641584558137745408030) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 9395658764) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 774704907143184412) (lf 7674737337554715590692) (lf 86322065875085)) (node (lf 35738222026805) (lf 1135032463510175844) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117010369560772760) (lf 9298023796645367906344) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816699) (lf 13154312260) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3162395) (lf 8781496930589865377800) (lf 872488965)) (node (lf 1368103) (lf 131954482937896) (lf 8781713150650979549278) (lf 1368103)) (node (lf 1614019) (lf 8265006119719660945432) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8265006135112823734324) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3162443) (lf 8191291194421656813580) (lf 7527046286980775231620)) (node (lf 1433647) (lf 963877534721294388) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 7084360458003596869660) (lf 1695939) (lf 1695939)) (node (lf 1639370194860933164) (lf 1117024664016584800) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13745439023113) (lf 3416479) (lf 103364025614356) (lf 13745439023113)) (node (lf 1515671) (lf 1117002671837872200) (lf 1515671) (lf 1515671)) (node (lf 12544308434414017740820) (lf 8486313008707584557086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 936847138313863182) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579287) (lf 1008913529384468508) (lf 8781713118765142343716) (lf 10671579287)) (node (lf 33538661785629) (lf 1135043454868357240) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 6641611587432091074604) (lf 1826911) (lf 1826911)) (node (lf 139105000063164) (lf 13960110160) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 936823497874341896) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 900827139401121836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9372080980121890029592) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 9150449853951027707962) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155209) (lf 3490135) (lf 7305604285601620901902) (lf 1155209)) (node (lf 130853629116558) (lf 900822189384204346) (lf 130853629116558) (lf 130853629116558)) (node (lf 1062963875027648652) (lf 7822284264148849655836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9298240007367613317292) (lf 806222407751811080) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253513) (lf 774702708119928856) (lf 90170288537626) (lf 1253513)) (node (lf 4362543145) (lf 1144030866671910996) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 8486511167091189219358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 9933086740) (lf 16443547861) (lf 16443547861))) (node (node (lf 15100797085) (lf 878296495940796446) (lf 8191246189211708604484) (lf 15100797085)) (node (lf 106115557138605) (lf 8264843990133075312664) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612319) (lf 8265006130714777223212) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841377) (lf 1071978769118249054) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 8707502790911056789516) (lf 10134610055)) (node (lf 1342104577880981538) (lf 1144021519279570988) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 44535120453701) (lf 6641584557038233780252) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112393) (lf 9298276008120105762874) (lf 16175112393) (lf 16175112393))) (node (node (lf 15944596496403) (lf 3457383) (lf 7674728318260832927758) (lf 15944596496403)) (node (lf 417811) (lf 1144021520219095098) (lf 417811) (lf 417811)) (node (lf 16040714439) (lf 1080987066340999196) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 9127780360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 1026927927625547800) (lf 122056126218266) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1035951072684589152) (lf 1531963) (lf 1531963)) (node (lf 16711868617) (lf 9371729708147047514152) (lf 16711868617) (lf 16711868617)) (node (lf 2040053) (lf 16577232932) (lf 2040053) (lf 2040053))) (node (node (lf 1843393) (lf 1026927928028200990) (lf 1062957272789778500) (lf 1843393)) (node (lf 1564735) (lf 9150296712871999160344) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 6862999539014284247086) (lf 15101321425) (lf 15101321425)) (node (lf 3252619) (lf 6051171642093026263048) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 6936714436824497684488) (lf 1138823)) (node (lf 99517413499043) (lf 900812293779554344) (lf 8707863116264642429008) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 9150395792063801491480) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 9298194936729743179822) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155211) (lf 3440961) (lf 107761535320076) (lf 1155211)) (node (lf 7315234829) (lf 1116988374428614702) (lf 7315234829) (lf 7315234829)) (node (lf 1712329) (lf 6862972507520915324956) (lf 1712329) (lf 1712329)) (node (lf 8255299691) (lf 9372081002112122585152) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 8781650056275731136526) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 1144021520621748288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107603027) (lf 9150341752166807830558) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 999897532962947084) (lf 2007267) (lf 2007267))) (node (node (lf 12684861589) (lf 878297595318222876) (lf 891802894763343908) (lf 12684861589)) (node (lf 33539064504365) (lf 1117019160754192486) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087635) (lf 9150593959243499175976) (lf 6376087635) (lf 6376087635)) (node (lf 2072701) (lf 1112519962998456388) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 8781532959386884407304) (lf 1409392645)) (node (lf 3154436131) (lf 1135014319756378152) (lf 3154436131) (lf 3154436131)) (node (lf 1613893) (lf 8412724187497681911832) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 9371810779537410097204) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1216014782356905990) (lf 3178833) (lf 122055186694156) (lf 1216014782356905990)) (node (lf 909359) (lf 1026927929504596020) (lf 909359) (lf 909359)) (node (lf 1794243) (lf 8412526031313100505116) (lf 1794243) (lf 1794243)) (node (lf 139104396091621) (lf 9372063005305799114848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 108861583835156) (lf 10330428896601853558792)) (node (lf 1466519) (lf 1144024269602144328) (lf 1466519) (lf 1466519)) (node (lf 117112149942421) (lf 8264979101420431556638) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 999897533097164814) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546511) (lf 131951865454620) (lf 8781532987974186729532) (lf 10671546511)) (node (lf 95507501207548606221221916) (lf 1144052853146370172) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690001951) (lf 8412499018511429255212) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023595583) (lf 1062963873282097232) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1105927) (lf 3506473) (lf 9127854088) (lf 1105927)) (node (lf 3825541157) (lf 1008900883859898412) (lf 3825541157) (lf 3825541157)) (node (lf 56630687883271) (lf 6641539521041959993372) (lf 56630687883271) (lf 56630687883271)) (node (lf 131407143297191) (lf 8486403096093294919738) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 114358739894408) (lf 3318163) (lf 6936714440123032567822) (lf 114358739894408)) (node (lf 3154485289) (lf 1008908580441292858) (lf 3154485289) (lf 3154485289)) (node (lf 7449747535) (lf 9371810766343270563868) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182190) (lf 846775145363636232) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 103364428267546) (lf 32437673631771)) (node (lf 8120639529) (lf 1026938375871692886) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 9150611968144450551838) (lf 14967038151) (lf 14967038151)) (node (lf 991351) (lf 846775146571595802) (lf 991351) (lf 991351))) (node (node (lf 1581215) (lf 878300893987373086) (lf 114362363281476) (lf 1581215)) (node (lf 139101174472877) (lf 9150287705672744402968) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 9371810775139363586092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 130853897240686) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 7305577262904345001996) (lf 13356032135)) (node (lf 1342130966965370914) (lf 864786795295408174) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1477224663142154248) (lf 8412471988117571960860) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15369576617) (lf 9298059838636526469184) (lf 15369576617) (lf 15369576617))) (node (node (lf 46731190542357) (lf 3195245) (lf 8781532962685419290638) (lf 46731190542357)) (node (lf 1466515) (lf 954870336271843392) (lf 1466515) (lf 1466515)) (node (lf 16040714383) (lf 8486529180390187106332) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 1112518859460280328) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 131954482806808) (lf 7231970443788607258660) (lf 1286173)) (node (lf 4228341787) (lf 1117015865977405536) (lf 4228341787) (lf 4228341787)) (node (lf 16711950549) (lf 1080962877890134056) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 98417297588260) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 1116979578335592478) (lf 8707800060372300988486) (lf 319523)) (node (lf 8523358271) (lf 8264898033328603856920) (lf 8523358271) (lf 8523358271)) (node (lf 6778806307) (lf 9297969756748374245422) (lf 6778806307) (lf 6778806307)) (node (lf 3416479) (lf 8190993954647226564616) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p38212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4602983c7690f721e2c983531d850200a400b89cd177e0e943dc86bf045e2e641069180a637009c00b878b0f6a1d4c3aa811aa633131c25a8bb3175e1ee43c586d1262f1d443da531583d64c2456f89b5074a4c541b1842f081a09cc5475315936a28a41408029004e005c1158ab9022a082c84352fb87c20fa497d531382824c46545892a86470be4191530f8fb61f74582530d8dde0b5a985ca17146a29043b487cf0dde09cc507530981464b8617d92e0a29f1e2c3d950878146027c895914f0302421a983c7010f9d4c1604f8bb3260229d2981c2f906c60c7a980c6c305654bfe35f87b2a5fb0f6c1f292fb94a21f9c52f52f98dde09cc53c52f794521f8451e52f5a5e62b2e55c87e115954bce1af875f05e21cec10592f18eea0c1c977d2d112454bb69768b810fc62c12976c7e10fce2c62975c7270f6129fe20e8a7ea5d31d543da52e78eaa4b963c587b4a5c7200c45052c3a5860502417c927105d4b86205838aa5bf03d4103830494ff028c050812f14fd4b7646a88f7922623da96dd2d302794b6649b882ca5af20ac09e4915900a245438c52d5a55220aa969c82d25a324dc43c52cf8f2e1f42966c80511020cba42dc89f124e216a965c93f11e52a7e014801f0f9e1f4437786e90ac22a7a964c13d258b0cbc934882aa58720bc493889ea57f2a9c53a827315e94ad6395834a906321744898830a5572a3c1398a5e96eb007c00b92be964b2d645ba845b1649493632d834aa1db1d64182500789424aea5dbc4771dd12a7e12b834a951720044194a7f8bb6074223fc2fb08fd28e617d87690f2e1cc250fc33b0e6122d645a820d04162af245aca63041e292242fcb09041a2942190c2f906390c1617c832085b34aac95a92c3093e0b641828a39166a2a7c044898103e20b8c58a43058e0a1c1c24f86750cd2145c50f83051506283c5518a8f01121f9453f4305813e00a400b88b5046208bc15983d710be0b8c57c8089060a15ec2c38a8a916b027c15888b504c20a0c5054a1f813e287c80382b121da2edc50750ed8112098445a8a4505ca29fa803c09f0052005c118822f07ca0aca53fca7f03e2256a50fc09f0052005c50f8a8304c20b8c45a8af9046208bc1ed82b2952f15b42ef4a878f161ec242fca3d14361f94514430592e226143f2896485b34b0c3828707093e027c014801725920c143be86750eee0b6415982b104620f5c1f283e3062a217c50d8a3d0fca145c514485f803e005c42f8a87013a15ec2c382e3151712d400b802b08a2007c25e846f15f22c345848b0115fa116c22091d4950f007c25e846f258a0b8c57c8b0d08b62c042b6857b150e0b8c57e4a87896a005c015845105c62be458489a712ca110407f900690bf29fc55187e50a2e2a3a16cc4b5002e00ac228801f097a11bc014822f10be2a0c5078a971526291410682d9013a15ec2c38a8b150e116c220918890bf005c014822f10be2ede50582831169217e00b8029045e12d4015845105be298c45a820f14920be4190885f2076185482d48b581420af415f90ec90bf007c00b885982a60272182d2c925861c1c24f850314722e7c59a868f153e08ec18292ca88ff1e5c9264305813e0acc1588395040e08a456382f106a2099442c885f0ffe200443c88b5060e0c1423f87410e8e116c5db8b4f16ca0fa42b789c501fa2602964d2c30e0e19a43318a9f259a4b2428b8b7ca59b28e4965c2df14d94b2604f8029002e0acc158823107ae0f9458a87e5176d4b1e15883d704614b0600f801725724b02962c0a1057a3fea955d2ab256a1c14961d2b90142027c00f80172583037c95fc4a101394af622d9038a573028404f815701bd4ad600f8017256a4ae495dc15701394ae625e84b50142027c06f92b78bf2146295ac0a1013e128495852b391e624fc41552b1893e037a957c7df16214ab6149869b0d714aae05082d6a55324fc46752a78f161f3a7f1cfe91fca11dc7f342d9813e3f8c149902a85af0b5c1a082d8a54b080c12b4829921a20a2951c1bb036e05ec17d838d0e4a0d2a3dcc7b90e3a1eda950c2fb0f220e4294fc35b06aa35ea94ec2fb071537a674a8ec70fb23b226ebcdd70fba37a294dc4110fa14a662af846c92032404454c91f11514a5e1a0842e8aaf1d942ab524780ae491a94ac927110911be21c846ea5272eec5be87df16294a46020829701524a3e174928d902224c4436528b925e218a3fbc0a910261fdc454844490cf10cc30a804908891fee3fd8866a5131a9c2645287829a0452942c8ab10a7237c42952838b561cc2940c419069521964988864a4ff0b24060484da4ba213293ec0c124af495c432527b8b5e132293cc7070da149de024826108f249d6033808ea4e71a8415f8278a4e3154c38c88d124df24dc48b48af925e22ba936c69b0d6d49ae197887724d324fc440526790c624bc407526580da0302927c41d0f16493a931c0c124c3129413c525f901e4976497881aa4b724bc41b52599072495e498881ca4ab241446f8816a4a7204c428c91f10a1239647388e4a4a314742a9524f8ed2174c3e8524d882e0e4a925c4170f2e0e3a924c4ff0191491e2698450a48b1da4378924384a61982920c5fd0c3548fe1a782f104220eac183523d8ec61d94759523b8bfa193291cc21d044600ca3b8c75f0ee1307e1a78359183d) (ReplayFast.packedGroup 6 0xfde0f981e385b2264c1fb87b713a2078c3ee87d503ee2c620f1c98506c21d7c5208bbf0fc61cd458e81e30afa15a459e8b6d011204a4989877483c72d540f180ff03de27320f1c0a30142449c86985f503c6451c0d68a0693a30b641fb87b7130a264c013801701ea27445208bbf0fc61cd458e89d506c21d7c2be8569167a2db404481290eea278e988813e93a30b641fb87b7130a264c3ee87d5175e2c64013801713a227560f7811693a328f407a83610ebe15f42b48b3916d20224094813f105620cc4028801119e24ac3ba870d0e6e15545ca845b0cc62e8a4c2c9850faa26223dbc99303ee1eda4d3c7390ee9217e17c83db06c61d5418f47b787ee264c16c875f10be1f741ad8bb3148226244d38b550afa15a459e8b6d011204a43db8140934f0d6c39c89a713a2050c0a080ff024a27340eb8a0693a31d7c4ea49a78bf2028404f808301bd217e42f899307ee0b643af8b1d12ca286c1b089d115fa269c4f4808916b22be441581e10ae220144f18b0113da233c2e3925093d31ce41b0875f13d1269e051809f01fe22d40d289a693d3050c4eac833100224ac3ba48b581fe040c45a49d196220d843af857d0ad22be45808089025227540a0485f93260b643af80f510be259450d8361162227442be856915f22c040448129027e27564158833100a2004467892b0eea1c3439b85551612116c57849d1804e005c4a9485f93260fdc16c8027002e1f741ad8bb31482262442f895383da045a42fc0f50ebe15f42b48b3d16da0224094813f0f6f20ac41988051002233c49587750e1a1cdc2aa8b9908b6198c5d343f785b2264c55187b70bea1e2c3b487d107ee105c20e841b13f628d44be812506c2217c3a887b10d922ba45c08a9a916b269c1f38aae90bf1d7c5748a9b171a0bcc11d873711011ede3c587690052009c00b85f525361f443e683f7082e107420d86e9149a22d452487b70eaa1d444e889e313c227a44ee811b13ea08c41cb810310be083c4ea912b07d21b0c5c248b592a62594171895a8f6f293436c875f004e005c1b0812514921d543a8811b0f6e283c5118a31145a284c08182430bfa04f4959864c8f6f00a43aa80170ea208c4399836114f222d43db81ed170b027c15883ea916b0bc43a887550e66028c04f86c30f5e22d40d28b8501fa44ba5c2c35f0ebe266c11d888094f31d7c53c8aab047610041798880959724fc4904aa395462b2a50bc75f142d2e061398a6895970b645658baf0fc62c425acc08915f215f42b88afd160207b4094813d01fe269a578c66316192176489885c9597264c050809f0a2e4b02551c1f713252a7e0518a7185f61e5c1c94881865e22044028a1792421dd2505c363085d27b6094812513d9265e04f82b3013e00a400b86c104620ab24c9c2d9013e00a400b8993132e28a44b88a5f06be282c5ac8a7125da285c2089315151e08ec54f82b3055a10bc360836304612a7e5c0873525da1d7c1ca83d707ba0f1c56589b515be0bc407e840124d60c22538ca5f141625c45148029004e005c3c58b790d861edc3d892fd25f61d4455c89b5022a08c45b880fd14b3083c8974a0ba63a2e149878a5916f1265e4c982d90fc21f6c97a8a0b132e4c6453a83df2609282e51e8a0b146a29661ef8a038d861ee24cbd2f508220b643f089930ebe028c1af899714e2285c4c29315154608ec5018a59153e0504415880511020cbc2008af105f60f1c1c54a9f81460bbc17882f315962bc41eb838a94b3028404f808301122ce428a80de940704a40928b6914fe280a4cbd2f51326028c04f8029002e1e2c4cb8a6907be4c243dc931b0f6a069457486c90eaa26fc1188b8d15860e841079180932f4bd420887690f161f3c16c876f132e1654526c75314931c043d84997a5ea10443b4878b0f9e264c16c80a1013e007c00b8a7f1492265c3a9856b0f62027438180de949310443b482f906c62a7a4cbc027002e046c4cb87010f71265e05192fb07960f7c52c8997149a2754524931f820a4c2e0af9126a5eb0b643f387db13261dbc9768a5116222c74361878b0f6e1ec41f487530b2a29fc0fc499385b2264c98792f525ef2c743f38b84a5eb264c2fd8a2905ca2c1244fc89f124b249c492485f87564bca2fdc2d925da0a0405187e71622286c2fd8aaf25e60e541cf92a115a517ee1af878b0ed21d7c26284bd05f21d543d886b10d7e217c58487370eea248c3ff88ed0c3617ec2fe8731161a1ba43e787cd139310742ac85de93270b644e492f713260e5497a931d078a4c2a5acc129024a2d6453f89f0a63b4c645c287d517014c663f087db177d4c2e50b930b0fc22bc498a827315454c56050930ca617028456f8273261a2a3a50bcb790fc22eba4e4c2d913260e541408029002e0f841ed83cb045627249858a1725e62aaa985c017004e045497c93150fb625c49858ab8a62b2624567930b81fa082c89752f9936a1f6c4e64a178ed210443c587cf25e64be456149c985b2264c1e58a290fb62904208878b2615264e14080a3013e00a400b9309262a1f843ed9319139228f450b8a410f721e2c98d86bf0f6a06941178a2d0eaa264c50983a5042246024e4c281262a1f843ed9319261227245788af508224c1a4e4c281262a1f843ed93190052005c0f5931d08224c1c4e483a5085e0d8c1158acb0416)) (q (ReplayFast.packedGroup 6 0x1b0c1398956919f075405081e303ae1a0c3a9857d03ee233c57c8b350fba2cf43c585fb10fe1ec45418ad70d8609cc52a48cf83aa078c0eb86830ad217e433c81e113da028404f80df010607dc2fa897d16ca2c545c8876506b205044158805119e23cc3368b9f08b617f432585570db21ef44c98bba92fb0d840a0882b1066201440088cf12561d7c33687750e1a1cdc5c489d116b9075e0ea81e3098e12d40fb8b1103ae15fc3a98bab0fba2ecc3c587b50f6225f41f48a6d0da125f62c0897d249e27ec43f8ae90ea61e2c3da87b10ed2131c25a89bf02be29a42fa87d115e20ccc07e8ac313aa0f9454d4a698ea61e2c3d887b50ed2160426384b5004e005c29e8aaf0229075e5a581d503ee2c44051809f14d22b2c0d281d703d20e541f389fb12fa2b0c1ac81250e8e040c2c84acb94d2078c0ea84c7096a009c00b81e9033e046c3dc82f906ca1d5418e8221153708943684a69937e07540fb8b1101462b7c5658ae905f64a841e9879114d20e4c20982e115352b2e0ea8b4b15962bc40af81e113f52bc6051912695bf009c00b8151022d2b2e07f81f312f92b1e2068970955f0f9436882f90c47188c3984aa3a5de0c2253fc3e90da129b633385f50f161da426384bd1595297e3b485d10fa20d0c2b34a4d8e8a272607e8591a5b60c220eac59103aa293425e81e30b22075455787670e9219c401584c7005219f430480a113921be420d897083ab16440f181d50cfa2eac53c84c7097a02843b48411254e25c455141d583aa0f6c1f083df079616440148017046629445618ae9171a29a410889bf1586028c0138017257204544be81df01fa27ec0af912494a312f425a8a23893e146250fc2f11425283e179840302be283a509c73b143d283e3af8361024a283a4ffc55f0bbd27a60ab81f892e3091c169459183c61a0c34289e90ea6166c0f889e90ea6078c34186850b36164438292b88b23078c34189e90ea625c438d875503aa1ccc38e87cf12e21a142c88a7f0b360e540a8897114be105c50982f306820dc4051827103ca081c5118ac7169e27fc98f89c49447288c50fc75f06aa4bc24f4c02b098e00a40f186790cda182434189e906720dac50f897093d3078c342868313d21da43b6897103e216624f4c01f097a078c342866d08de19e434181d5098a00a400b89e914a225c41ef823314da09c41a381f103be166c2cc85e30a46159a536c4b50cf2005c015868508a21a0c5364ad38b3216440a9854894db0f84013801702ae04542cd85990a461522528c02b098e00a40f186790cda182450fca5113931e2c3e789c9143d29463c58a4893d300ac263802903c619e433686090d06075417c83db12e21e2c3988a4913931e2c26284bd132627243e745fb88361bbc16ec24705b907560f185fb0d0607543aa92e513d1284e5768ad30fce2b7a4f4c5fb03aa078c17c83650eaa0c74110831f01464a844b8842f02a2103c2068a13022627a251ac7290f69284e25e84c50bc64afc51a8a130fb64aaa51acaed0fb62b7a509c0a314da2df44ff89c5074a28d22fdc1e303aa0be41b28755063a089411084c7096a1b443dc41d581464a840f184bd096a00ac00b81d50bf61a1c341867d089e14645098ac315d22d2c5988b8d08822944534839f042245fa565c7d113262ae620d86f894a3027c52845fb83c617ec557836b1756290453c4aaf96f22eac3f38b109547199c37c4a9f8ea24bfa2fdc1e303aa297c01480170bf60d04547833304e219e41194a8f813e4c022fdd3070bf5297e0ab809b0b3528f61b58a408bf707540f189710bf6079c4f4c6850b3517ee4b880a32542009c00b811d147a17ec3dc497193d24a4a0eac75312e21ed43dc878b14be07540f589e894f32de43ed8bb294bf078c26384bd096a027c2c186830cfa14643688a5194260ab2526cb79255e2eca509c0a1013e09b406f41d581464a8426284bd0052005c5be8aed158e2eec94981d5175627fc2f186bf0d8617045c88a6d046608441cf918292e31d4c05192a114264b944b84a41882210ba4e6c2d30df125c60f184c5097a009c00b89712526160c2c3856d022a17743418671139a29045bc497183c6131425e802b003e28c451e85830b0e15b423685dd0d0619c44e68a4115be2ae44da8971164a0e8407e9134939b12f400f802b08da2bd456789cd16da2cf44c48ba7074203f422d9134948325f45b08ac3137e2ba407e85bd074244e251ec36b098a12f40518b7d15da2b1c4e28bbb074210bc20789ff0bc628d62e0815f22c128c601380171451284e0138017142628a60a8811494271d4c3da87b90f1617ee97c85fb15721f6c56745fb81464a84014801714261f6c5d98af50d7e1b0c1d09305046617ec5cc4a1381464a84014801715be0e845094a2395721f9c5574a1396f21afc361823316e2297c2fdc211210d0fde10382b085b31d7c39c92510eea2b2c46741e387ee0b640f189e90bf628a45828a1316f1286e197926910ad284e1719315151d27563aa83048bf70b643f381e307ee27544f48b110f16027c01480170bf6294436182b305621ec497e86370461283e0d9832f252a21224f4d30f25ed078e0f881e293ab0fdc0f182d903e24bb243fc417153d200e401887e86130bc418449d188b615524c9c7690f161f324c2cb550fba2bf23dbc9371191) (q (ReplayFast.packedGroup 6 0x139c88a48ff82da036c47f8b2d163a139c0bf9073030a061c57890db21a6028c5924b8185f6492a482cb07163e1f6c58b48ff82da036c58e84e7165a445c0b68b1d09ce1394596911909ce23fc3dc89030e0a343247fc29d01ba12940f581e50f72240c35c88ff120a24c446f886d102e02ac83d8fe1084a30e474b8b8105d9442685f818522ed3fa63ca831c9b634a341764d839b6236843ed8db4965b03540b64b29941a294c561c2e3148d0e3e17d838e92071e9488d416d963a136c0b691c8912f18e4118416d963a139c26d910d019a2c7427184db112e069c0e281b922e20a1485b8185094605b244bcb1d0142138c26d8897242e42d40bf8185030e442243ac89b10e9225e0688b1d09b60a1444b8fe920a6034425290570f4a2b0a44bcb1d09b6486458e916109b60a1405084d9094a360c59686b911fe240c498890d10da225c17582ed056e096413080c91652422a8b0cb1d084a136c90e51398a461cc248bc9170e3144d60b7800f04f944268b78b252281360e26d8d82a1530dec8ba5087804608ba6c7c3010239360e3d2921c9097239c4254baf8c161ada58ecb1d2385209647f89311181024e49888248123024c0008090963b2ebc58e4827923e209a5dfc92511c5234e49388d29777091c16a438d85f60e325d9c4c90d5e1ab43984bafa4161e949034ba7873a09ea5d1c01500460acc1174b9f886e014424d845097130acc6474b8596f2480427491fc96f3137c26e920e91934b644644b1d963a470a598c2890d712c765988b1d053a2d2c06d91fe963b2c7406d8b3123f52d3e01784c896731f2c2f14b1d96622d3c8fd80dd163a24c44368b3916f20baa5c0c515011239fa5bcc2bd16f12ce659891fb01ba2ce25bec99103be26a25bcd10920e22cb47fd4b6d8f220e325b4c43d0e612d963828a2296c30af41754b5d9b1e0e5c6c1421b8602086a5acc36b085d2d5694588fc969f03345a748f3894623ca5a7cb31169e03548e04b4f96622d2c06a80d123fe42a459690429673109459c904c96970a7414d90ae9033226c40c4b45830a02aa59ec86d05d5218e431892f10d52ca600a802316512ce69098b2d21652cc6598828505124712598c4e1220a03345984b35886e134c02b863908a12cc62709105166203448224b31a40e42ac596c03716212ca61e18301056608aa592c0eb0b5e05da58ec81111fe129435c9049215e2c6601b80a8962b21cc4624b11894a2a6a586c76d0ed2179a582c4b1095a2c063b687690bb91de63bc873095fb0c041184af9806e023a57ac293015520ee08b83d9023520de486883a82db02ac407892f106e0dec0b64af1838a06f486d4ae980a2027256fc075090a11ba56bc2d30dfd2a6e54d80a8959f0544565c543022d2b0e35c925501552abe17f82fd00652a6e92a86b894eb098410a4a6d94aa4922534c659090611ba439c8df10e52236021888c94ab06fc0e1834a949308f491d4a07807e02b492a86b693f7237c48249ed89a602da2f2c05d08a517862f284b90bc1279e25d84c30bbd1f4637686e709910e2e3b48417259d0c763b487d0843f0bec1e6831f063a0e2c02c821f01d600ca4f0c0510936114a087c2f9021e0d9c18f498985f626224e8c15103f1206e40d892f100d22f645e84aa938b229c46049bf808602a428289a79032226c4634989882a0e2a4c2c36f148126060548813011e202e48f880a92f320744b6c93111fd25a6341859887070bcc0af838292c30bcc1c1495b87f20ffc4f0887f140d227644e893d927e24f24abc5a3035a05aa479c0e302d5233e43c80a8914f24c445348b58e0a1462450c16b24b6203a446c0a7088621e640c889b115920ce459891f103d201692f80be9003140c06f45fb81420af488d45379142228c49d451b82060c220ebc93f111907560f180a1013e07540eb86830a3617d42fc81f703e6037c041809b166a14dc57c89690cf21d7c3ee835b024a2ca459e81410bf6264c374882b15061b645968805048623cc91d47ff88320b4a29bcaf9166a279c3ee924f1679146e46781e303ae1a0c0ea86790a362d3c5c88441002e12d40158475089e07b45a789c515be44ec0f980ff1301146e0eb81d50a360d841ad81f712c2259228dc1d503ee256c4d388cf08ea075c0ea81e3097a007c2fa887915fa262439c876d0ebe19e458484410eea248c49587ff1002232447688330cda2c342fe86190d621ee445a813d0a6e048428d856690f307542fc85f5134e233c0eb81e30fba25b44c2895712461ffc43c88c911da25e44df8679173126fe39c84c7097a0284220866d174e17f430c86b10e1225c437f49798fba11d425e801f12f22626336846e92f30d0c19987390eda159c28d87210e521ec433c86b10d862e6453a8441247e14dc31092df159d25b62fa876d08ea12f400f878b0fa2264c1a186e908de159c3908a4892b707544d385750eda233c23a81e303ae12f400f896d0e7207dc4b287dd13121e2c2e887d113260d0c374846f12f2159c4ad872112461ec433c87ff0d6225d447684410bfa18624d3c475119e078c0eb868303aa25842cb497d81460f3c95049618a2e4ae24adc75f12ae1e2c3ba87330e6e1ce43d886bf1689255e3af89a716a9233e0f181d70d06075405087530b0207dc467896513021f744c4878b0bf621fc3d8895b12c2) (ReplayFast.packedGroup 6 0xa34999c6a103fa4cca10dc52f0882086c08c53c78c1611129e2c43709a213229e1c6a109554f0612c808e9597016c56553bd89a24ef298cc6a709ee1c0498c539f89d64e7a9dfc02d045d4ef631f8af0a7430a5c13093a124954b6696c831e9067119408fc83324c9046608f801902314eee14b826127732c648b08af8a76f00dc9dac81d27673f849d8c28701514ebe14080a8a6534ca422153ad837203229d5c5b10e614ea62fe823d0c9a1d0c47a88ed0c354e9e0dc9336930309844c053a58826244a9d1c29724ee4e868b08b18959f016c567539f835a02fa9cec28d27372c649ccc80f272f49749b44945928a203a524c817101e1fec92e8a48a72b01040fe80ad24ce49ca9c9c631254d4e4611f881d1fc202aa9c7c0e3271b1fc49c4538b8c6212644505389901e02b29c3c48308a14e1602e863f08a94e0e9b0844ca703074c06446238c5e188a9bfc41b0f9d4df6246891aa6f7186c47788b6a6f3498497e5377895a4dd625d86d0a6e723dc4425371856e0ba29b7c05b0c624db62a18454a6d71264228536989da4c029b3c6a70e021b429b2c4fd0bc54d8e35586a926c314ec2a08730a6bf18cc117534b80a2150c9a5535d8ea61ed29adc8af100d4d6602b84d3090618e42285357801602f29aad25d017d4d4e3ab8548a6a307f413c534f884207e29a6c65908d549ee27d927aa697126c227534980ea00ca9a2c28926894d1e2af846aa68b0af49a2881d01814d16432869b057a12ac0088278a6871ff445e53418d3612aa97bd2f7088949f615e927d25314cfe23c84428c4f09e443488bc840b0814313533d8942166a99dc90d11e94ce603a889aa66f064499153358bea177a999c2cd04f14cc637f85e10c8a4cbe2a58468a65b14fc398532b80b61152994c52f022d4be60c892f88c5b18b43208730835f06bc4455327a5c61c620a7c059029d4c9648786e0a64703ac0bb5321806e029a98ec69b110d4c6e27b93198cb21be2188c5a306214c3e03080bea60f0a7c58c46278c4e4c163298608a603018493f52ff84121fc297ec061018114de29b87a8a5f713e403d80c8a5f303ac08b52cf884227a2951c0a90002030294cc69b252b0af413d526984da0272928c797082e0e3291dc2c924c900260d68957001202fa5c2c02d02292de634b82c90dc52db6246846e967319642374a6d80f6226a534c061101e49740604a498182002c13c4945a4ba08fe15e9264847308fc11c82e89287018449fc2bd018124de05192a2926b028453647f780861fda188c03f062124c626d9294925f136c934492788664b3a48fc4fb167124763b18a48923713d494c49198ec648ea327c7630c9d19463b186508c971d8c325464d8ec61932221c4330885111e2198446888b10cc22245538eca154a48bc76524a11dce3af87728eeb1d7c3ba45558eca15523e1c7610f851f163b087c488d310d42344461886a1182233c43508cd119621a8464860f0bc4183430b85e20c2a231c43508c5244e17d8b6c91cf2e14451c4db16f1226e27b8a68912b228c44a48619146218241ac8a31069220e49388828ffb226c3fe4869913621a242ac89b10a9208e44d8822895724c425547f392621fca427c931109d16a647385a891af239c46b48cb91ce232a421c8e7108523be48988ee921b24dc48b4909926e24d2476c93711d9223e49b888e907f24dc41f4845927e211246fc8df1289226646f889891bb24344a147f5923e1fd2459c91f1165221e49788868fe324bc3f848db925e242245dc92f11b91c6648e87189173246c38c48b792321c622d4c8db0b5112ae45c84aa911322ec2554887916e12aa197c889065d2216443832e9107221419747f991060cba009c7f900251fce3f980128ffb1ff400947f58fea004a3f8c7f1002549962739264a54f014422849e1886e27824f6c09f13d94a7e3b492a68bcb10dc2f2529b8ed24a6a924c35f253d05e6051817882eb028c0ba417b814605ea0bec0a302f911ce21c847288d710e4235524781424922064c0a101911f363b487cc983f0d6c60f439385f60e4a1c8c2fb07211f3e3b487ce82ef028c0bb452d887614b205bc09f016d113e21b844e8fa71da43e940f385fe03ca18fc2f9063d490e3b592428cc31dac330523f8e8a48fa238c43908e111b621c846c8c1310f4304444d886e113222ac43708a9114e21b845288a310dc22845678eda159a4adc3fd12b548f63af923c914310dc92343118302038c45080ac829f0d2c0a7831102294bde4538808a5eb13dc26452f189ea27fa487c8df121d4bb631286350e61281e34d8293140d4b963de86e2a5bf0adc37048119262204296cc059045d4b3e02182a10c2a1fda408c81125814abe03892aea5830a4c05452bf84b2191434652af80e60d2a955c6970dc5240648086b6a4df11dc021926f0a0d4a5601b9294901b226c4065295a4de49a2949c08d0a9604d42c9526f91823f84053526988f6141a925c06715f1483e24f8598a38b0cbc38c926f110508d6135834a845b08d400d822c839307241a551c1801e05ba5c2cb8509c61394910518384de0d2a445c32f1146222a41cc93110712cb634986910c06198258ec04f04da08d247fcb1d09ce23fc59690f2a2e310dc265844ea2c320247f0c93110212c962f9851895e310dc02e845091ff2c7459688ff09c6)))) (q (q (ReplayFast.packedGroup 6 0x1192a9bc29f162154d631986ce923710e4240891aaa6710e448d553189062bc2a4cc48327794fd61a994988a7304ac48b41438e7e14e209dc143064e04ea03ec07d27e954be269844eaa5b00fc05389a7934e53aaa95c92d0ee92d962798b64a67b055c99e5529830a0022a93d4750a1154960a9859aaa47019c23c808c80cb019496653af81660aca97ac51d0a6938d6a14830a996f3f849d74c15996e305407f80fd1c69305660a8bce986b10e497a4c15982a041461a5521847a547e2fe91c4aa3b01ec27c846ca69b13dc9a64b6190e62d82a8dc77511da248a5a7cb4f02f5546600a93faaa2f137c283551580b2046ca89c02d046154462a58cd789ce531a65bcbcf196e040c66b550f835a4c3aa86c7530f61542e2e99509883a1f4a1dbc75f06c2049444143b18c5a017422a43a587620edc1d28e26991b32341cd83a11b912056071803f102a05ba6e8c6590df20b4c6e3c07b16d932366468dc7075a37426e9cf091e3e06b47824dcdaa1237746e683971ba55426a848dd107463722a84c39d075e371a509c2f10742284aa83c47d007a0232a82c0430151540e27080c0a30b0a7c8c2544ba8961dcaa80c8bf0a0d002692d925d09d60022a7fcfe11182141aa7ec06100da3f9a41bc12d0065205641b88150159461614d8297230902f603080bca9f724f447054f989c2030aa7bc04d00a6037a062c06d09ce0312a7acd05197e0e8c66654f389c2141aa78c9c50a0d50ce39d9432a9df200c49d54ed8086233c22154eb89b6141aa74c4c30972539e3b587690de9539601d94e380c2023aa70c86d1fc2518aa6fc0590229537607481148fef10cc3fb546b85d605b4439946aa9b731c462f83a318c1535e071818329ad536692e9264a9af4f744abd25912ad5356957809ca9a7006400a8132a9a31a5c26f88868b9b069c2a585cca99f0a7c35c54cd834e177aa65c56d08d953260368464a6af0a2415e82eb10da21ac432925d26ae50f2a63c06d08c553162d781bd0bbd530e4d38508a9831a6c13e54bf80ce118aa5ec9c5088522de02180a690bb217445b54bb891e02742bd846ca9730c2c969813ea96f08f413246d78cea08ba367c6cf09661b5a386c12906a604f4415882d25524b442a9870d061152d62d78178849b00cc557824d069552ce0928140a5031cac392825325011e363c6878f09914ffe02d848127fd52c600a8023046552be15f827aa95b11dc28254ab8e761dd2a54c41b0dde4a7aa53c7d9294b0ffc21454a38dd21f4aa50c3fd0851527e3e887cea93b132c953549b824a5266081813ca92f2114415549587fa227e3f1835b0ee6227c2145493894a230c283549189c2141ca3a80c0a91f1e2c18e548d8e0e522e2668518a8ab06b42d19455017d52260209487854202a2a36d46d125d521632687170aa5520e0ff824304f151e6a3c822ea9034cec48e542990ba21ea991d42926454ace09e92b312394cb626186d08a8f151c996414982b205241a55355a6aa201aa3fc8651fc21a6c14984ab015602a40b1800504f951f60c881bd264551ee3b3868aa8f307ec3f953d38dae1b443c693d2a71b0a340fe938ca8ef1fd44094afd8c624d9a084cafd021151d641188c6a8e751bc42ac855120d51c640688c6a8df07f410b546d9166230aa35c8c50a0d51a601b86b728cf49540545465934e02a29b2c1c526c9518e01f80a8a8c34974435545f857a4974945927f28bb002ca1e4bb388722ecaa2dc0210139516614484e724f9515e35386faa8ab208c45e5325a64a2222a29c00b011d4bde23c803d25ed514630588a0a50b4a1410b544f8c164d9a9e1c4e527854bde93b861525ed513602984d327f9512e445892ca89316b4264544780921854223544580da139c05f54438ac611b29c9c49d27254ff624c93fca847150ca114bb389ee2ecaa20c2c9018550fe15e8276a87b1a6c1448278a8770af4a1cc69b04f14fc60bd93f102ed50de1368230a86b01d421c848f1235507603a941ca4ff13b493f543386aa1dcaa18c01526f950be0fe87f2a85b123459c542b80f64df621c937c882f1e5c20b87cea85310540bd463b8b6616c4314c6290c761cc2a13c6e1284b243c41054238902113aa10c8370025507e30a9182a83b124459c51838d2e1ada0adc2692305052e0ad814b06950d9e1b3831ea83711045855419850e49caa0bc7090d25505616782d10695504e27e84c8a823113c228862526c1503e31c85e4912b258444a8718a81b119423384e30aa5502e3508278a81301dca03c0790695501602e84b10b6616c431684548393072c0e448d1919622e23dbc51d0aa614d43db88d0a8071d3c3be8320a803016c9ffc4d127fb150c22753fb804608c29fcc6fb0cc61bfa9fbd25701854f8621c93e090b3013442c53f580fe0d2a479c8f3017d4fce2ac852ca4f71a9c051927aa7e3105448953ef80c202329f6c04325812ce627b8b38a7d718c445053e9857a07f493153e786fe0e048e240f983fa0a0c10a80f90fe94f9632c868ca7c713541548055016d4f8635392f4a7bf0a5c05453cb80864f2a97fd2ff02154e4e2689392a7ab4f5493253dd89d606b406152cf834e4b3a9edc1150eb6045a9ecc40d085d4f5e43c8444a7ab20747f080a8a7a71aa439853d181c606044ab53cf88ca4f3615b86450df14f2e4a280a8a793) (ReplayFast.packedGroup 6 0x73c20d80c8a6070f6498155bb87b656eaa97c0572a5d0816356820484fb0bcc17a86a104f908660218218abab271428355d38fe2201c04752d9a5b208b2933d26704f927164e28444a87f010ca1f92672761574620682daa7bf5644a8b4219a7be0a5c40b88530431573e3fa881e837706440dd8965081607e2026c04d029a4be255ccab90de9558602c956084330bd41788041043150fe143943eab9b10cc44647fd89c210cc17b82f500c211f401e85070ffa231a4f6c05713d9527624292a6892f125ca4e4a7585ea0bc453a543f85e60bd4a1f55cb80ce541aae4c4db08f654e2a0fc299283d0e160ca8385037605d2ae3c1bd0b5e06540bb532f8c8a4cbc2ef55bd85924a42adcc6610d19052e0a5809cab3b5644284554180864ec2a63d27f001649caa2ec8bf24ba230443282bd28ba24faa50d341118102468b08090a8fb157c246934ca7d301eca164b6988762da245ac4f311694e1615486d4a6db126459a5309aa8224ba977c2612acd4b8e9e78806a5870afc94852b980f6246a942c4950c722bc2931c56908d945d62b4846aa2b7138c443512980b64db2832c5af28f94076457868d0c8a54e25ccc49529192e46268849517212e562fc948c972318c42284b8d89a212045b8c63108992c26268938495c74a142224a6384c20a0c030803b14c52b1e432943c957b11e4a634a938abe164a547c053016d298e0478a2d900e4974404886527d1282e15e926293eb0a5c05646fd87a64e9237bc6fd09761bda4dcd5bd25de50ca4bac4d5016d2596075817492b715842ef49338fa60e2c20883f091d31d14184487f830243023e2c5bf0a7113163ad811106cd10a61af877284e74aa449941d584e6078c0ea8b95085213145cc442984e6078c050887f15c610a456387c51525227615e90d28f8b028c05081eb03be26e44fa815f0bf70af486d442984e607545ca81e316121f8c21444c58faa10a65c68683172109ce13985fb152509ce04f827314c610a41ca82ad0052005c050959d15c613145848ac7081a282c11844c5872a0e745ca8a8f171910a6050911b23a209cc531809f01420af4549842913ea131404180df0a0617e45b887c51612256c44e81ad0be22384474893d25c656e4a5089b9069e0f8c55e489d814645f23e2c27314c6028c014801701422b1c98481eb07ae28b457189b9046209840af915a898b0af4549842913ea47441398a630146131428192b912ea1f14584930903d60f5c57189b9157a28c40af80fd22511f16092835925865282262c9f5057a2a4c05187c5035a13123e2d01d01ba45d2262c4c520ca037491144c5898a12f42fa85e3262a2e32214c0a105ae028c3ff8419068e091c0e88a2d0b6e1b640ef81d9161225945c686ef17320ffc214889d0f894c261e39308ab8b161c08a55c3825204f24bec1d710ed09ce04f8273050e0a0c84942738502131c25a95c30daa00a400b80a1046625f4571827315264d9c16b55c3813e570c14390ceab87027c14990c4ab83104c16955bf8e820c22adec73b060d56ee1b183218eaa0c82acec0a32b3956e60af81ad15c621fc1e98b992b662e52adbc78512c156d620d87d2ab671f64ad8c7810f8556be2098392ab5b0f943dc55ab88261bea8e0d28b24b609ec13b84a9238155ce3b987a98f52242449153f789da4fdc999548789da55ca43cc043290e21e4a235253a4a6086244fc735113d2eae3c487c294f329e45d5422586ca1d64112830492cb0d741ab89649673122459c55a3ab4605aaad4c06900d6220a9bcc80f24ba205c3fd9378ab4f4b140a055a581c6042a093c369063d01960938064a79f139c9e74065824a0194ad1c4a3017d4c0e3ad81132605568641286b8ab3f24f442b559d88264a72acdc287057a24fc061800b02be09daaccc29301594e461439390a51b0bac94680acab2f15ec4b3546181865184175559585d20d5c175559380824f7aac8d3b31181039e130829705d90196073812502d5018e0318064ab1f11d4aaf558d80f600caac1d3690592560aac5c93f2a034974a80550f89d6543aac4c4e1127d561e15e9585927e560ea3082e8aafb0154abe5581857a0ba2abfc4c10dfd55f615280b6a95f1a84a57556780ce11ecab3892eaaf71a840fe828d0dc255ac13c45cb80f623142e5890f09521b729a3c4f5268d55ceab980c0aaf31304019410f8e9e043a9aad355011955de09a81f8aaeb104427e87d2a37b428c14891bca10f005484355739042243c37155718fbe1b8aab7c4e52a7155b6370956b90d22442245c4ef091601d4237556989c201842839567a8e2023aab2c47b125e51c4925556381de06dc0bb5561862a08aaaafc07b167118f631e862b0e61172e27c88c5117e243c45d85cb0b92069c2a580c908e60adc32286e4aabb0784064555b838a157c06484730bc20adc32287bb0dc9556626f84dd23e54cb6258932caaaf0144229555586aa0c2aaa9c2f30806222aaa8c23d2a9f17f4327554d87be1ee2aa5c4df0a1155260f693e2969f028c2d98387169d54ee273953a95e3132c57855478d2e1a7c9bd494192821f0aaa2c63309aa0aa49b353cf80da497445793cf0181550e18b8730aa83209435b553f807a11f4221553d8086110a34cc5fd0d324cec48c553b915e497403694c7017e53362a594cca907520c48c553980ce)) (q (ReplayFast.packedGroup 6 0x1914861869704b2431438485eb25ca1ef434582e30ede1fba993cf2121624fa485550b18db200f428388c1114e1114a9f88c3101622fc45780672ace52fc23295cb04c61d942a896149e4300f428388c1114e1114306953f0e862314487887310ca25b445f84332c8a592c85890ab2c9a3c84993564d89f217d4aad50b1a16250ac864564b8a0e22fc45794bf0a9642fc27e81c50bea17842ef95d70f2a1f3ab22c03d0a0e230445384452a7e230c40588bf115e1b64b17964b09fe07142fa80c92c8a42aab17c0672c5d585e2af81c50bea178423986f101912356b0b88d4ac5f00f4b17808eac974fa48564b6d89f22db2b24c77d069558bea5f84652b9604a4b1755478d3a551ab23c0d11fd559162af84730de21782a50d4a10a0d09a613484a102b6576cb21c7670b313c8e7918f1f14a9590620682d4ac7f47ecb1ed3e9243558ee32986f4abb3068c18a95d92c7300b4a6f56378d2e139444354538d2e13942554ae3807a219c30a829904c222b4571880d28a5363e0708d8ea7e710443e948b98a7a4fca2d4c5a9117158d62ac87308f331e641c853a980ce136c01e88c1117e230c45388af101654fc22295392752023ab0ac91d11f22a2cb0a813cac6752fcb18c765264f0a2413e9326ac2b03ec033803d1182229c22288c308661a6c14487f505ea58529f9c0ed27e558be48b92dd123958b61818214ac570964ab35629a45a50ac9044b318d362cc299dc5212675234628e88d125e9589e03d84df09ba4df483156258d2e1ae2b11d42b20c558863e3879cac3f08c4016811cac3b0afc14282eaac3704740168232ac3303ec3f8561791de186a494c8f712514c9e34b8289057e52bc44386b905d656543718785073a147c99394a69b8f13e46e356158c1a184401e8433125e136cab388c1117e25b445384ab115e1ae4a9f851f0f065204a9c5613a596285ab08c259045d583e3a19241a482246496588ea915757ac455560d8f761bfab05c3e3046149a602784a124d1581634b9604ac134a2ca1e5607875e26e2b02c0490c2a0a64480560385f20bf411848299052041a908c4df09b64842b00c1fd050649caaffc4a10d2557ce32295f2abfb19149d554558e825152afdc2b905761fe2afcc4a110b106660cc817aabef08bc11895f5862a0acaaf9c7090d19052e250814a828f051c0748132abe31a6c1479350abdf243c9d5549390ce012430a82991152524c48053ab8d424eaa96fd2df25f53e1e27c8f86a8e70a64a39926cab6756cc8cb5025a04a57b630a95eb93f649b2ad9c03d0512098430a946ea4db0a24936559f8d2e243c43989fb05120afc35c86e30dc20ba417595952b66567ca5b55e988f247eaaf3c2bf0dc5073e16881cf248d2d5614c869b16a957661529560846b099c11a53bf81de05f25aacb55277d55061e088bea54b196c952540b857e0a24a054b5596aa4d42a1fc96d10d9065e0758197022d5066075819929bd502e38a8b55283d4f0615f82890d2e10cc27493250dc2167c2d0890b122225b44328875283e1adc939959505d2184430681ff10ba09929dfc61505321ada9d5c2bf0dc14e9e02782b0a74b236c435526791b623f27e6c019277d3f2617c82fd04653d7e02f93c1210d3d2e0e69247004205f21d2c17f074a3d2c0c08f5e9f831da43b681c50bcd3e1e3b5876d00f611ca7b2c1b902f129d626f84dd245927fe26f84db209525960218847a8ca141a3d3c76b08e51c560fe940a8e1f1394a5f43c18b46221a1dfc2f905f60fca195c2ff05f605ea0b7c4770a0d05a60b4816e865311dca754169808610cc17a82f702d20a04054880f0fe2017c92d88170ff60bcc933927304ee12a47e482b7248e069c0dc81711ec905bea1f8f3882d350fc79c816f2a82205c3fd8169099a0bd49b394191f9108662d993aa82d305a40b7c60b043257620b4c9ff287e0cac17b871506521c3c17982f10d62010c7c3829b0152205c407889924b625947b2818502d205bc1e083bf0b4610940da87a71212211a4b2c0431f0e0a6c054881711320bcc17889651eaa061c1df84251f9925960dc804308660bd417b8f87053602a440787f100be4e9c0c884b90962130c4b280c9274a1b524ffcfb514ea579c17b82f300863d947aa8181014e203c7f0925b118205a40b781a7094616742d1850924de3f042f48fa509fa27faaf3c1b905ee0bcc17a804308660a1c9d89267102e203c35087fb0fe23f2413b805f056e491a53ac19f14ea016418a8233005a0544a6f4a759ee60a5cac9881710a629d40688ef2a4cf0bcc17a8043050e499c9d855e58962130c36a48c78f224ba2434c869118d578ea6180a6abc311f428355df803a00c411555dd861a08b2aedc76d025e0d2aa3dc76b28f54b9627492e4938b010c23b89c529d557663198f72a9730c541164ae380922b8aa2ac35329714e36020938ca82313aca2a53f78932504293ec28924f928b61418a2c9267264c49952a389c24a8a646c2cd27ed0e961d28c8ca97701d4a5d481583022052a4dc3532935525639a9494a8b301b4a2c5395850e4e5253ac03b14e92af62738abc93730d544dc4b458e6e1dd2151c2a316894a661449298ab670ffcad954c989ce53225d5c4051755555639d9554a7fb016c9fe54ab86aa52aa9f9c5ab27e5508e02d94229203240422255d789fa) (q (ReplayFast.packedGroup 6 0x2db2645d4bd0a0d2db6b2680c095f3067c18a96388c071a4c34886030c8524d61bd818523824e220aac1550a8a166a47fc7610ec61b723aec31528310c6e3bb831b0a8a1d7242ec4df108d20560c096452711024613080912b251fbe322868e8213003c0fd81088dbf0dec8e0446d8b5e3d2a232c15324d1048e091807b1fda1fbc0219577053e4b0440b89fb10e6243c2328697299e2db4a15864508da0adc36f82ea88db048c27c807b091a11b42b18b6d0cba50ac3f780432aee4b0440b89fb08ca1a5c14f91830c16507c36c880f1f0e3fb421992fb038606e440a91a72c45205640a9645242d1b7e36f86e10fb213a491148158db23d8c1a582350efa505a232cfed2c7a048a1bcc40b0796244a091cfed23f655dc3f7829f06f211e43fb860d0c22010ca76812308661194960880f115e205c3fd890f10e627ec272963288cb3fb490d437982463fb406895770fde010c960881713f60a7c82a941f1de23bb42199043101e1a5c27296372306533c3c186110c1a243c43982bf2756567c1749595296e167c42e4123aaee048c3f78fed204a010c960881710a656cc97b91a0844f166c29e8566824755dcb2a822702a21b647f681232c7d0dd63be837482471fbc02192c11026202c40788af00b203d414f80a5086611e4033837d0fee53b4046825904c6182c29795152bee0c540fd88ff0fe2119409192b284f7406c2cd422781a23fb4113904f228255dc36c8fed2c9e01e402f8023002a00843f780432582204c405880f053e3fb405284330fee53b457c808d0c16184430685312c320964131825d2cb604d409b80ff210e08c417a82b3079a0f8c1eb817503f217d4645916f242e09d42d18814844f1fbc02195772582204c405881710e613fc14f80d11fda089c12c837906fa44f49b8827a86fb11e4925437984b2010c960881710e613fc14f900b26e2592a113cfed2caa57a4113427ba78203240d381b92cb1089e7f69141044e1fbcabb829f29da1fdc3068611008659547f684330a6247ec15b92c11026202c40788170ff60a7c033924b011a5864131825d026e03fc17a89351f72322c34d827b06ee3d4c0ca91c906fa0de48e24f539eca52d42ce915b242d322e8b78fb927ce470260ac3df03f124d60d381c5037245bc1889216844f1fbcabb829f29da14bc02192c12caa203c45784ff1fda55749e080c903b24a941138f53227a3d448a1893509c61df4a5f854b0b29089e95284ff019207640ef81b9034e4f049c087ef2aee0a7ca76852f0fee182c02192c11026202c4078fed014a10ccb2c806724960234b0c810301fe07ec60a8c8b044e596a645cc8b05c6323a60acc9d05c63052b2dc22f04620acc17c830d1f762952b2cd169062247f2b0cd6190119592e9e080c920a2069c0dc964aacab03447f6904eac970c4480a50258fde010c7f680d12582409440b43c189c60f028d3d1a72c964552b13c2f90235588e910941f23451a7e34f85a1110d563eac988170ff65802abbcfed243142c634b80a9102e203c7f0890f29a2230436e85b90a11406e29185669fdb1fbc858847d08ea010c21980d12aee3fb49608817101e3f844fd890f1182563cb1384f900f611bc322829f08da152c28496230bd6406c15b85a920d5406e2f588bb25f6069c0dc901b0b725344835501b8b9e12a42d186dd2035588eb11869729a216a435c86dd0f060b1c3eb87c38f8653eea7d85ee9fdb11d423b80d108fa010c7f6906709f201ec237953320c21374b14c64528cb51949d855ef861a0dd2abbd0b108ee0344a9bc47d20894b7e94792c08b53137c96f40e581ca038c2d45465abde205a908d46529d5467652a92faa1631fbc02190b1124e4b047f088c12a2e53ac28384dd242246748dad3e9233146768ce942b236948463f790b100864b047f088c10a160a7c283953709ba53aca8b88131016205c43987f70c160344b1484dd27d217a447f9045240a071490587e505d60bb415b8259248e0054011805f1ebe08c404683d707c655da8cdc297233542c63f790b127d20a1c0219654a1631fbc90887ef01a21b6402196592162481ab2cd6512091595e1b1834aacab02a47f088c128565952908d21100865646ac88506acab545c283923789ba48da65bc043138a53ac30588c1196e08bab29c77d0b315946ac894eaac9f11e4b1f564d801650e2b25c6972c8b13a41e047ef819a1fbab18c37b295d585e0a89615833a04529e0c4fd038a03223f7c7ef21694ea637786f10d154b7e34b86e0a16300f47f8d567125e09849d447ef819a1fba7f6d3e920913b562f5905e9da31db43b485e0861f0c3c1ba47ef8fde11f4858847d08ee585423a843f1fda42ac03d84f908de19140688ff11da23b549e04fed88ea4b7c03d953301a23fb2b0ac475087e557c96fc0d11fc542c60688fee9e4301ecb0b4779869608d43bc868a8fdf3c8403d87ef09b642aa3f7cf2100f642acb2390c11e4201ec96f90b10fdd4b7e855803d0a0e230445384450c1a54fc3a188c3101622fc45788c5121e21cc432896d086652fcb18962e9e433c8426e84db25bd4c9e0a8819f062a046296fd0bf285642aa790d647218210cc28388c5117e243c79093270fde430c34b83c1215642145b681b90c8a4b7a3f7c03d0a0e230445384450c1622fc45788c511be243c033956708ca) (ReplayFast.packedGroup 6 0xaf41488a452691223619e833b1e1a3c4c14a9349283a5aec16d82ad1489112e219888d1e31025605c8fc701ae0cf419d809505a636dc2258f0b05060af405c8083150611dc7898f35269250740518f271ba63232225cdb709c2035c02182870152203c92e8f4908ea11dc15e80c10186017c0d3844b1e9e055c04e825925213d3e7ae93dd2d413d2602180a91fc22304407925d067a02e419d82d32a2e0af4541963d283a3df2541c30309222a0c9a44db785f22c7204acfc7012a24d617e82f90c6650da181c04906064094789430380921384932881d103e497445388b3117e110c66b94ad0a5e152c2f481570942164a04ac0b901ae0cf419d82ad05a624d40519349060611dc04a4303867a02e419d82d3055a0be47b78f851e9e5ae41814935867a02e419d82d301ae0ab4b5c8935012a11dc15e82fb05f236dc6dc8a451ece4d247c24095ad720af45238a45012a36ea49ad6b91ed23d247ae8f0b057a011c49a4303857a0c0c6db444b85f60bfc2254fd5a8c602ac7a4817f250d3b7e2688ede9f8712649de4f6786060dec7a3431186223f1c268863126d53b7e31893869a0306f40be43118622014402b8800862301441888efd00a2017476e80571da600d402d8ed92b26205c3fd829709a207f49398f011a020ab476f944f24a53406353805700a23b4c02e8edd00b63b64198833d04e20be44518edb1eb6060431887012d7a0fa46804f5b89a22bf2451c2fb05fe06e4225c19502e90c46188805700b63c1c01a805d1e920a3405488170ff607f49398f5b00ba016c7a48261006a0054ab3889b1e9d0c46188805708963c62397c86305d1112e1438fc31ece2dc424c844b0662014419e805d04e200d40548fe11182134402b8017002a1cac39782fb05fe3f54b4088a30d4e1c0427f9367278a5af415685b507d206e40ba48a39146211ab40c72d0bea4f040e285e1248a5a04377892f2a2e3ec27eac72d067a1cbc19f85670ada4f0434786930dd619827b3c03501523f8446084811ecd3f0e23a803501523f84460969b1ecf00547b384dd0a1217ac7e74f67aa663f0a188c05d1ef6015c79295931fc2230440b887304c20a5c00a892f05d23ebc15b92fb0902069c0dc8fd506223d9a04bc0a1012d5b0646088bf1fc2497495156bf850e3c92b5dc2bf2d755a0e01e9682ad7b134431886ccad770af47a156b9850e0a147864b1d854e18cc58e56b788ee524ab5ac47d29255ace1308f74ad631384a2e892ead5f495caf856ad927e3ceab55cf0104c23df2b54cee904c23dba025c09f00955a9e04f843700ae2abab52c5432a5d5a8e92f88b69fab3ebca998fd4ad433dbca998f788097012c9a44f35a86a3b4a148c72d0e561c8c3978f351e263e147d882911fd95a7e23e8ef4ad3b0bf417c8896ad3711ec7d35699976e3b8c23d8f8a976f11f45db5697a6fa3beab3ed37d1fad4d2617e82ff08724d2204bc06f2cf9025604a8097155d39ae38087ce9ca70aac4ba4e3785f60be471b8e531cd60e5c7264e5385f60be41ce83af1c5538de17d82f91c6e394c1d18e8885430a84a449255a4aa460a006c00d29a15a561498a9a8eb31d6439856938f7a4312b48c3130c6e08b2b47d62513f62314497568d806e11ec272884690bb00dc42e568b8c72558602d85430932114a9b7c4d126dd44a631f84d12251492e01b831500b2019c925808d04b204d45c2cb852ac15a2601b808d22c2518ab43c5a10aa54c8646088c31fc2229c40593212a7e03fcae556858c721264349568380ce11dc46088bf1186229c457880b088a5724047860b0c8a0964345568189321a32b3fc3fb25992dc6268849916e10666075819890ab215435b567d886e014455755418d425502b3dc8fd0d6d55b6350956d0e2934066808c83041e330ab3cca4b041e2992929c1870606494c0564825904a460ab3bc28f28dd3f6e26f84dd219128d67ec8fdb06951c863908a34aceb1db42ca5673a26e0614893567182520b62b37c17d02ee06541c64415882a0e4ab36c3d302f520563508814a56b1c9495a566ba98602a2b34c19f062a0faab0dc31500b2586ab33d1cd030a45e2b32c3e30235586e22284430c1614bcb0d55a586025692b31c4db29590936126825106955986a3e9104acbf50d4909565d914e03fc22155f789de57dab2dc7490f695966075819102f5595e2468a92a26b3b5482c4937926e05da251c4a3094a44d2b2ac49f09e217cca46564f8bd6446a549c5f515253cd67998f350e61447e26f911e9fdb1a847f648c9919204f2b26c0eb03220452b25c4110df558fe03a95f8ac7b3cb49328f6eac4f0bfcb1356398ed61d9c3484fed80863fb2b1bc2f905fa08aab19c1290f6d588ea0c911aac330be4b2b55f789121462ad9c8af101d567e03c92a493731f544dc5577aaee480c23c9056aaef11dc23e904ca97b06148b754678b3a05f20a7c191029d50663d29624a7cf3e8c23c8eeea7cb16a448788c52a2d4d5626e8964a56706f4978501ba0361ada4eac3f113aa0faa238c07508e1488e0e385dea38b01849aa51c18ed21bda8d3c315234d053e075814ea34f58e4ab0515b891a4f928a1cb1922c24fba89ec4a50d7140962708846a037010ca33500b86ee05d27f6c4ed1ec70b34524ca4901513d4e10c817c9e97010c2708b6d8152205c40787fb24ba))))) (q (q (q (ReplayFast.packedGroup 6 0x574a93ac03b04c249d2242c051090a01d404e54378f7650da744c7dd1d111dee133959e82ab1dec0aa431b8c6e0c6a1e0c43507813c8627a8f20a54b099c95253c3886a4f0a5bcc4ed16f15a760678122a64703ac991569180ba5a727e3c7471f8d051e135969080e301c40a34fc189fa3f027dfc0951f7d51ae358946aaab713d4aad52ff808a4bfa998c4fb26611a6630886988437012410d45cb89d2172ab63c79309915b1640788b6ad8720747f09592a8a30984ac34ae9847e2134a28453f8a7e4bb2262c0510c7209b4229822d098a2ba297cc05b02a2150c97c56b98b7e472a419c6fb0dea0adc3228832ad53182c12c915aad4312c42ef569f8d2e13a43704a0b80020014505471580861c52b4dd5fd1db5023e01d8261011d51be02b8edea8a321bc130828308ea5144a3754e584c25392b4bc50728e24fbab40c6af27ed59f623e963d89c25174283562b9136589e00a8edeac2f0aa43685615a30625e491d560b95720b4ab03c65927c2563637a8ab91fd14b8e23c92e2aaab15a4a8e54cf8d2e533aaa0c4bb0d99533623c93cea693016c9a454cb892a22d2a56c4891169510627694409ec70a4c7b1519b853e466a95ad2b50639520602080a8818b12c425680c5299a335aa3fd60b045d4dfe377937ea5d71d449758642a8db0a5c14f91aca8cf0a7c8f5544fa85237a2a1bcde9286e50a63ee9428a86f1f5474b54298fc63b2a744c7d50fb63a229fdc36b27b14e1e6ec8ded0fb237ba4eac3330856104c4ea5355a3d60a6484453498926150c8b84b6d853e0af45b653258246037a0e6c1cd0bc52a4e0a88a92a60300dc056419b833655f2943c1252aa654aa939c3090316210c43e526181fa5552929c7e32c0d3fc6183942904c93f1e1a9810306153eb63b185fd29013de614d829722fd3da602c831504653d9e35486089ebb160ca654f4f85263fb27a4d27f28ea142a096c04f27f60272079c52b025a03ca791d46d2b913c36205879c9e133f84960800728fd3b6e03d84f908dd374e41c816a90df098443740af8c6602ba188c1a127c5025618880951f29374617c82ff145136dea8b88c1108e2194680c00524e5291627092fc926b16bc17d82ff1a0102be17e82f905524f8c057823290df018451694e28607123418143a585f20bfc0299614860719643484095812a3f1c1d28ef510de0c0c305847d007a291422289351e1622b440c93b090df18cc181c2fd05f236dc02c888d0466096414082a906063b4c02180a9102e21cc17482b7057e3c0498c8bb724223ba2181c47d007a559cab483031e663c4c9aa93b910de3eb402f82b727810c0e19e833b06060b4c98c96bb10dd36de6db8edd08fa00f45228f0b050e484481293551ede3cb4a158f789b6f0124522969f126b24d41438847242240949d884a509be137440b87fb26a20adc6db8f0d1f5a5aa477493c100be4ee26dbd3191e863f5c541c1c525f524d67698dd304c20a0c43782bf126a3c9a522c2f905fe014cb0b488d85fa0be402c823090df0ba4436886f10e6219440588c5011e141c0059260874b02546db83a5176e223404a8fc71b6e0e946e880cd148a2a0c19e833b05aa2edc21982fd05f23c9c7698f1309be545c31982bf0d42559c46088c5117e12ac12c890f115e08c4371870f002a170c9e08f1e948b2edc6e88a451ba50e961d280cd0866223423a847d1e023b5cb5d84df0d423c242848edb09564c9440e890b0c8a030c37193470b823bea76dc6a11e46208448793ab0dc619142dc8eda9e470304061805f0b765a5a784c6a11182231445f84ab121e49749d586e3018619142e28edba68e3bea446cef5111a3d247a1488d89be545c45f925d26023cea1d2c3a5111a3c9c7698f051db311f4a8b947526d122366e88ed908fa3b6c4468f429db711f49ef4ed99e023b5c40ac2871fd90e966e88433067a0cec03d84f905aa4e0497d93c10372077c1d2847d1db23b4c7808efb1db60a1c40a43a583723c241d28fe11182141ca8b84dd1fad0e9617d82f90152029c14083eb07493c260dc8433067a0cc47938fdb1e463c24aa095169b6f02546e88fc7126a36da7a4c4e11e6b0184ac54dd1807a011c76c4db7812a2edc7e38db70db237446e980cd1e1a3fc477a4f0d9dd25aa4ab48f329ba73b4c78992ef1e15374604a8bb71f8e36dc36c82071ba20aa47698f071e26559c497825d118222fc45388af2a7e1114ae485332481374617c86332a8a08b4769962b1e2536de49a8a83976e2916143804324223e9a49ac4f70d4e0cf419d87011ba1112e13092908607028417e82ff0872563204ac0d7012a005401a804f01a2112c181888d126a11dc5224935850e02a47f088c101ae112c2708509111a11dc7f68fb12cfa17ac7ef488d89c25642181c0d70896035c785888d126a507478582bd05060c0a49acf272a2e2304432828326652236270808308660bec17f84771e26507479a8f27059a0a0c0fe86a1191a189c0d394671ba5112e796844b1e0902567e380d7012a24d40688f2d1e0a0124225c2872b26205c3fd844b1e661c5623b9210889750747a196bb0e290a461a995a6812b3f1c06b8095126a0534b13852f05fe0be408a819f02fe112c23b888d1e163dbc143941d052122362258477017222341438291148b50747d3429181720cf419d82db055a) (ReplayFast.packedGroup 6 0x137c34b88fd11b623fc483887524ba0b245bc927f01860bacaca83ff001a1714ad4878712813e6e02796029f2b55447a5c5fd11ea23b430f4f3f884a0baa799cfb7012e0254796c6b10e113c7e30582ee8f531ea4a19486390c60b9a789c06d09ce0b24ac24b5d85f60be45ae82fb05f20e741d78d7892f349b44bc893e9df7495ca814ee9a58252040218f6a941749b447e890724ba4a2c40c8a0b2581259615e926d287e0ba244fc4dd108d1a569d9880888c721b41fdc86526a10bbe02a9602812f1c04382809705de3efc23180cd07f61a5421f89652c7a3cea34ac7010e0a3efc04b82ef08c603341fd889f0d2a2596a3e96988d2b0cf419f8694913f033419e833f113e1a54798489f8e021c14b1e8fbe8d2b5a9ca3e808087f70fec4b284dd113e17ac34a489f9e8a227c78149659e7e59f477d489fa8ba578234ace131e750fee395833b063a1c8c19e8331067e2594b53805f010213dc32c84832a5e2cd49a688a10ada45d4138860b0f620b4c37f86950d6e23f4483925d10ea3ba41fd889f04c2562476b489fab1214821fdc2e905da360c1fd8425113e1f946cf4ee99efe3c0c767c03b04c251ca5aac261158f1384ac249659e623e84b828f9a88c71c147db42ef9f7e0bbc7db84631e523c1476984e100c2562492e88bf0a1217ac78f892f28fa3c4a231c46312ca00dc58c8fe1118224bc4e28f3292cb3b5c774806d158d148679896911e59118e4b284631136017c5638b5509ba13842904b559632203c92e96ac958f3b5c27082bd127e2db440e8005158d259602189651dae27162708b6c92cb010c23e8965204a1374290d47d1e7d118e7988ee309c200dc5b642ef9f7e1b649f48fb705de27147898ecf1da610d426d806708f63c8c497869b118222fc984896d10ca4d0445794830bfa2cc43c1846311ea1cf4290890c938b3bd458c8fe1118224bc7d34901806e211a04bc7010e0a3efc04b80d701a2013c13696030c165a44a0e89012e5e0af47998f05138a3cc2480c9011e2a3e8c79b8f8f0086139c5b6490192023c4c7998f4b1f15240626d89010e2a05bca2e8f0492033cc4932897924d9025e3828701012e032ca0e8fbf1e763e9c6df8f74812f507438087051202025c7df80d116aa205c40787fb24ba3cec11f8f6f057a57c204bcfbf1e263c2c04b8dbf1e09025e09180971e1d36fe15e96af047d2d5617c82ff29123f52480d41d1f7e014439687230c8600d4158890116aa3e540918dbf204a1c547994dbf88ee3dbc7df833d0676048c23b861505a63ccc15e8dbe96ab3efc7b88f8f02462d54b97c2bd1e6d240678a8f131e163c3c34d861508ee24022edc5db083a04bc18e87290acd5cb644d801509064d3425986af089e114429192ecae57101c09292ccaaf311f4abc57298baa3fa2734c6f90f9d3566734815f1ab137061448dc0ae4f4d5c88248cf8086233c2235725887610dc2a456f799ee5bdc6854cef8f3a2da2659c7d519652eae5d5873519dd322664387d519115c8e1af8774ae230a1cb8857219fc642d423e909eae3f1e54941571d89c211f48e2571ba182427c30a908cae330a0c8d25461857a518243fd14910fe45e2b8bc15f22c95a5e14491ea8bdf1f842f7557989c25a5aa36d46d21820a6484644c7898e55e2b8ac6930d1e194c3845713a18a06048a6571185064232ad8c4af09821b5222ac4d108a92efe23e89648f871e042e084090f850e0e20183828ee3170420495b08bdf1dc40eacbbf0bdd00ce4dd81d5006526ae4d589ad006555fe25b957ead9f5bfcb67532b89a24caa5d5c7390e7e344249ec93d17555c3e1af823b04c9344e3f087d71a255c368e4903108f646e2b85c28523995c2626a86cc9b830afc6e057078016189ab82c5eb1c255c0e80b8feb030a40d2b80c3a92ce55bfe25684b10bc5442688491caadfb47448e585eb2391181e303848d0cc15bee3d28c989a2b1f6c68a4cfd99f233ec3ea8cfcadf334343ea8d0eadef1f84686427384e61eaab39c7e123a14266b39913722be060484c56f5a2de47240c290b49ec713b434b8f62ade71d9c3b5868eade318cc34956efa3765bb63d291eaac3310343b582532c3159ceb39908103064212b39c1872ce55bae3ea8da2add300dc8a156e788160e328ded1bd053a0a7c84a56d1813e5b4235ec6bd0f715b9637782d4adc71abc2644a23899a1c1c51156e1855208bab6fcab9291d4f5e01e93d7163120ce03684e71065384e270945d0a1138267048e110fbe384ab29c1492ca5141627088a51152497445788c3288a335c2df8504adbb088419048e9874203f447456db8f261f32a92c5432a495b66381948aa513028427f9288adaf45fc1bd9150acaf1c743938642951f068c547537d86820ccc1384ae980762ba2911c55f09ea05442fa88b9091a4df4b2b93470b32151432a877d0e6201f42d69222adab1654b69c2ab0166500c08c5259a7a24964a8752b38bea16bc95955d3aba62ecab13d6272a655b4602b968109a613eca244825904a552ab67c4f10a3149c609492708543185415056cd8caa3d9ab65c4b1289310dca2493f6ad0312ccb4056c985a2491aae9c5b30b624bb2547c4d505562a3a190c3650641389e1109402874f0ee41d38e26a86f1f746d5542987320ecc1d58e329bd350dc6f494291d31567e21a806708f6)) (q (ReplayFast.packedGroup 6 0xba2792c47d2ad13c7e3aa831e9bf30a0c6fc4f1384c200ec40d4f0f84861b6c48c4f0b84763c16445892d29553c0e20189610366212c4494f01884a0a5417544718f7a4b9437284a90c8a17242a584709dd3132c2264edd853e460c47e890724ba206493f800125813b4e03a849101393a4e14c82612b053a4623d93a09cb75cb498d4e579c7e54fc07f95789c7f138423e94f09c7714a42ea85b49c6f1e141c14e3586d6091c1384e2589e214442644e0f818e4c32705ccc302062f72704c639093217926e9d50f035a168c0718dd31039381e23b88a5115254ec46185e92cc5380624993bc9bff4e5c452465f80fe197c2374dfd8e061bea6fcc2bf2ad937dea8b92412b91371697194e28d3b1a74327472f8e5e580240dc06129c6206c93f4dbd899a18c424a844d1722005c21b870726c614ecb2a96bd278a1e342da48db91822194b00400d859223f448389fb001a236c43a88c516f20bac3ef954a8853132c2144d01850e34049d84d958f5a1cc2608c2f107fa49ac60847c38fae1f0a6c2c0fd027a4c44a194d7b86c21cd4ab94d7786b61ce4a4d92d30a3535d62088fe89adb0c5402c961e8a6f14dca534c118e820ebc1834c0f86d21d3c96c9402981b3f1c96993f4975f16b42ee4b5d87ce4ba2592c12902812a9e0448138824f1d3c093417382e6262241bc74f06d20c12098c131106d29a61ed842e8c3f08443a18fc70c3e23bc43d4a3582521474081855525aa04fa505c745041e38d41324249849248e247fd6db13261b4a45ec3e10f691cb623c95388a431a8427288bc892f1a5c27688bc85fb13c459240af892a18c4346404b80960a0c17e86b1012a02bc3838f7085fb012c14480af00960a0c7bd40af80960bf435880af012a1c1c1438f1485fb012c17e80a5092d0bf6025828105fa0be439686790a4208ca396c04b05020bf417c822b0a4301541448f24892f0a7cb5f442989261142177ca691631012e02580d51e6503663ea8b1e812f00dc47f80a88097036479d8f33012e0cf439686610e0e198c3228a3505de012c7cd849708523f6415e8f251ef613b4abd4429812e10a47938f7d1f3a18545054429859213b434b86e112163f844b68ee91e16507c78742ef9e66025c38386630cd6191451a84291e023c0c77e82c909da1a5c3708aa712163b4c4b682ef11423b74a0f8ee28853025c7998707146a10a47e540d99e66127c06c442980c20b246e1852105d609845ae40d99e76025cb5d80d9012e3ccc2148f011e061c1c77e8aa701b63b4a553c697154e4a147a78ee2885310a409a80d9146a025c79980610e0e148417582e904c22d74b5592851f3a00f406d8f271632450c407847924ba3ec4060934709d63f5a5aed369103a20847f0896d121e2c647ba8b5d0d2e2de46068f29175e0bba606c7d92c492d767ee8f25084a01548e682a52c6d10a606c84291e752a9e76e80411536520440b8873121e0bac3ec8b7888533ccc19d8097146a0cf416d96bb1dea1c1c19d872b012e1f3c29082eb05d210841308aa726d220747f0896d0a2e10a47ee8f7f23063c7c8b04aa785d6108419d872b012e1f3c7ef85f908511486435925d26d23f2a214ce09085202246088c0d0fbe303a214cd771ada1f7c6b740d988520362245c56f089d036679987070916025c7d08f3b012e5aec7998707091613b406c8f6f1f5e3ecca05960128be3e2c43288fd10d6125c48582eb0c164aac3ec86ba81b3025cb5d833b0e563ccc3e78707067a0b6c932882110e60bac28b80d9056237146de87df1fba36fc7bf44299e66020c51a8097009e3e6cb1b86c10a42081c19e833b05b61cac391833105f60be433a842f0f6610a45ae8d6d1bf238047058e0f06a21d045534b5d85f60be45ae83571aea37fc7038e251c3e0e5c39d89b89aeb0d5c17d82f91aea38747028dfd047a0e743a08ff09aeb0bec17c87e324a647441ce8df696bb35a46b992531ae910a621482e316ba3e241648f2e88530cec39587cf05f60be42148e9d1c7e3a7c72d8e931b320d7c39a8aa7874626e611e8ff0885326e42148e911d36145c36d8e891fbd10a611d82fb05f210a471d8e5706a21d041d18ff088531cd4b8787d510c224b421449b985f60be46bd8d851b2a365c1d189b88a4328d47cd804f2c6e1b0430582071e660a949428097154e3d0c7a085211e0a1a8480d4aa7812e282c7938f250d42517cb3d4a0b812e282c7ec8fed23d528d604b82591e661cac391833d06760cc419f86790d061c1c3e78fd504da2a9c51a8fdf1e0238dc21787b31f1210943d285171d3e3a2474d4e379c6e3c9c58c881710e65aec1744e3780aa0a947e44aa7812e3ccc33686790d061a143838fd505f22a9c277846f2962017c136833b0e561f3c12c83311b863d0476b85171e2610bc71b4f13854a3c14b5d928f260d38de7a28f410e561c8c3d98f2f084a1e9471b8e9f0fb63a6a6e1c2c909da5612553c2591e661c1c04b86790d063f541368f130a2e1a5c19e833b05b60cfc040872b0f9e5aec12c82e910da3f844b686b901b6370c111916126a22a9c5548aaea6a31f543eb8e18a2c33ca458c8f029b870bf417c82331b86371401a87d501523ca27eac33d066203741384fa1867a0cec198833f146a3df47a18dbf1f613c4e7a08f131f5d23fe8b0837c81871b0c3ea8b1a801b) (q (ReplayFast.packedGroup 6 0x33d238bcd091ac6387c7328c4e8d770e841d18d08880f366c6be8da918b21aea058c411242228f40f5899703e2077c928937f0f9e2fec18e842f069a07dc4c2876301621c5c54f8677080e34645fe8d8d1af235ac5ffc24317fd101e3b1823d10e230147318e31185e381404482f1024a101cad34c05847a1d8c6028e29182638cc04481250e6a306e9898774980b2ffc6148bcd1097212c6184bff85e20494a558963124203f4b958c9e97e703f44b1d4ab262204f2438cd2b1a8a31845f48d47077634d238bc6d90e2e21c46958d451a8231845f4891d041e23d4968926090e308f43b186d910e239bc7188c2f1c0a2474178812517e521c636c88711c5a247439b961290e31b64178887112c52fce203937292c708f43b186d91856302c4b1891d080e1f4447d85d5111623760958c2690e30bc411e876329562484965972b123a380a38bc7631a322ff46c68d791ad61cec17882432e56285a058c4111cd610843dd84112422261451e81eb03ee07c4217834d26fe1f3c18e85b7132e077c92886e90db22fcc4388bfb0ed2012c15982af0162553410287170fa200c45b486371ee91c5e103823d08060bcc3b185b70ed21754b8f88dd0e6618dc38b8bff024a4b3443b830b060e03f4a7a4bff98962f6461f8c4910971f841dd91d08e2f306c20182f30ec60494445832f11f62364425864d03661c5c0af85531975237611e8763123a23ecaa981250256237460b4bfb816a1b1415948dd923a4b2c49088f525a2083c3a28307074252ac5ef487188060bcc3b1828111ba21c45fd8c851ae63014121812524d623a25fdc60b08060bcc3b18bfb178a31d409282431e092fee1d091d105da1a3c380870510da21cc23a91cd239225b4462850b0a0e1f8489e48dd98ee2fec6c08c7f1ad121c61408c5923a20bb44388bff11ba321460287eb02be45da5ffc6bb18fa2ffc6b78c7f8486283a62cc3a10746321c54f8c7e8d770a048e887e105da21b44b686bb239a1b0c3608da697e72fcc62c8d1f1a2e2f8c600c3a11a692fce6008d1b17e62fdc6af8c6f01fa1b0454f83a11aca3574adf4bf38e762fcc6338d5517e20e8436080fd0612357643e8843031e02941594bf397e631a454f8c7198e2536cb394bf3874247443f08d3517e62a7c5fc4d358e7603f455194aa9a3734e46998d3518be2a7c623d7011a75300648e88f525964b444908c01168a34e2600c745041e0c1c1d094ab18dd284e3e786e9063a52d42db937f1b0a30046b08d1b1a6e31ac6ae820f142530066238c811afa30046d280fd11d2049496d4c47983a38747618c471c36399467f4e1d88060bcc7858e1d1a0e313411d83a102be23a40928f6124d53c2e1078dfb14262f6a6fdc75f08060bcc0928a131e1632aa60ecdfb1c9e330460e8e658476283a6c2d2391c5e30b47398ccf1b123994092873b01fa361409e87e1105a39d4968878b153e0c2c1078e6ca47349446a1521186c60f5c217517781fa1d041dd927284a71dac129834aa2c31bd412986faa287134431f86d09cc339f4754839d1cc1406e35387010de93f7e2cd85930eee58d25b6d369059213b4a134621853e0af45b682798d360014000827924ae24fa30ec61d0e161882470c93d11c137d69c890f89bbb37746fa4fdd8eda590a7ebc1c503f13f560208fc7851a3ece270966a9f633adc75c87e31d093ebe0f9809c9f37530cac94f898bd6552a790c4dd0bd60606a6192c081ef060405280f5213203dc80b8f2122de128401f8f9b10fe03447c44f9b9f36455c027826d054e18cc7d0d08725753e6e9c991652b260a5c7f08715118245aca1a941d22ee45ecaa585eb22f93e264e290da9e4303dc0c08ebf81ba405a72bc90b25c9260614b898095fb0af494847f38eda1dac23544898e0e13bc244948a81ef060457e916f01ee035486d40f783022bf48b785f9007e03d405280611cae127c07b887f2582203c92e927f22f613cc45a84b309964594a66916b263651f415b917709d6030207bcafd030245bc2fc849f014a03d484c948d097603dc1309157054e18cc7bf40f78302018457e916f007e17e472b849f099a22d48bd927f103e202c40e95f722d610d41be808b22ca03dc70087f303fa455a72bc06103022bf48b7803f030203d405287070e0a21fc8bd92c124be49fa57ec18115fa459472b916b264224ba72bc1811cae436c79084df09ba3afa790c18115fa4594760c287177d2bf60c08e5721b63b0405280f5213213443188afd22d658ac03d84f9090654c48bd846f22ae37e626f86451bf12bf6268847b1d22455c1538afd1f1245ea72bcec10302395c8b28499277a3c848ab8e9122d5395e01f8e569e4358ac9de917b273a455a760c181014a03d401f887f1d8211d423d916b2582205c48789c521b63b6caaf942b0c8a45ec53a93aa9d83029407a887f030200fc14f9211108e409442e916b09ba436c75fd17b1e4245da745cebf1d821f8c7454f89807e4f7a7bfc4cd24f137c6082830886e30dc41b985989bbb37c46ee87d51bb537c63ee87d91be137d66fa8ddf0fc637ca7bdd665022d3dd61b1836b04613dbe0b188869e9f4fc49504f459e4e0a9cad84f43854e3da27a0d61312313cce2c6809c9e5f130425f879d163e2da43ea874f162d0366154940324a2036458b4f278f5a1ebc5b4446388c6) (ReplayFast.packedGroup 6 0x276a2f7c5ef003a00bc08a8711140a25444f587852e4a02c43a68a008e23007401781150bf626f44a589a3133e26c43b1824306a65c94602875711f624644dd45fb803a00bc08a815f224e1c442fd895c8e2303f45668ab50f0a5c94058874d159117be179897316ee27cc55d89b717062a4409287630486100c1a980fd064f49acadf4255932a268c10789ba83ab1d141078ff08287077c04383df07ba0f1c1ca8411242207540a183271c622bbc6a28cd11cee2bb41788353024a03f4adf887710fa2a2c09c80830bde1c9c3ca87930d7638142038e730dd2528c4fc8e2504aa1c249e082ab01bd1aee37793f31c4a1c24362941305ad17be9bf87cf1c0a1ba473984078ec61ea2193c1430822021c1ef83dd078e0e5490884070cea1a0c34085ef065a0c9c0928d2b1a32318469e8d4101fa022450545ef8d021a0c33a84110bde35e45568e33155638a4716835d01121cf40a0882b105a4b2c484891d0db24fcc3e7877f0f2a1e4c3d58e251e5917be35d87110bde1d143a08e708e230d4c6648a4d1cb91aee1a98c79149a361a2f7c353047a02240a08ff1105a083c9688ccd1ce203f4adf44078cea1a0c34086691b12397c7178d43199e39d47368089041e03f40929454828707540f88087078e30bc0a186691859050e04383c7082207c40ea8c2f03ee30a49088c1317d20f745e683df18621d042038c23072a17bc2df8c270ada050a2f7c087078e10440f8921118262fa40ea8c2f07ba2f341ef8c310e8207dc614840718460e5435d856d11ba17ba35dcc2318622f346098143984a050c3418bfc828704143a083511be221f433a88cb185611040a145ef8ada19d43418c2718562ff422d955125ba155a203c5770b06309c612812b0b7e04143db41d5882207c404383df07ba0f1c1ca92110bde0c749bf87cf0b6e1b6437481f703aa304c5e68c31181630b461483550fc2090c38886ba83ab1d7c1ca836103aa32d46678c6117fe327a0eac36103aa049438b41d586c2101c7198e2b0e6a1f840ea87728f53090cb9547118e2250cc494864c8bdf021c1e38411242217bc1aa8361182517be0fb85ee8e2f34d469545ef810e0e541e383dd07be104490887171c56332c69f85ef18511c5e3bf83950e2e334c0588bcc8e2f1dfc35dc6bb182630c439d87e10f511aee0588d471c6617be09284078e762722058c7e11af5021e2089211050210842178985147a07ac0fb81f103be0cd41a6925101621dfc3ca878b02f2101c2f7808710e21aec7158ccb185203f409289628d771d8c35d8cb519a62f3463c82f10e761f8411e877312425cacb728c9e8d771aec4258c128d7704945f98e330e6a1f843ba91d112562a2c09e818322f9021e3b18e31185e36346a28cd11cee0bc407e823d024a1d041dd95bf10ee21f4401972b1516210c49d82eb0272063c3d5886d010e20422f7c40701621e4c3ca871d0e5210449088a3d03d6265c0f881df24a210bc1a6833703ee26142f7871727e61bb45fd86ba8e2f1e540bc878b0f261dfc3e3871701b63894017801d138e045484c47178ec605e438486b10d821c5c6428c6f1a0633145ef823d041e17f43a28c0511e2186a38bc8e90e2d25ee0928f0291d30ea41d08e508e2f457c0af8d5f1a722fdc6b2874511d253bc3d545ef880e104451e9211132e10bc19a80b10f2a1e4c3c5871d03d607c40ef834d066e07dc4c2842112f64fcc2f785110e2d17be2db925102f217bc28685d909fa1c2416d86c1153e2eac61a91d1187e2fc43f08bf8987f057c8af4c3587520e846104bab978a2f645f08bcb041e0e8c50f4a9f85e61d8c54f8bab18e2100c0928c1d259a24843ba94ab0e6e32fa60ec23d048631d2602c1252aa52eae3b18ca718ce32f4121972b124252aa54fca9f141e2eac6998d4f074230fa5d5cc01188d2a7e196823d04862fcc6b445ef8b6e1d8c264802f003a0454b92859b0a2a1c243608c050bde2eac11e8a3f132a2a7c50a45ef92ee261c39b85ee97572eac5028b7d153e277a5d5c125141e554c5d5952a980b27cc51589b712e608f4507497b8f261e5438e87290dda2fec3e386bb899230d4017801d0ace0454b928594880f104451e9211132e10bc19a80b10e4e1e543c989f90f1607ac0f881df24a20d340fb89851b0a101c3768bfb12f61322203c4112422261451e81eb03ee07c40ef842f069a265c928833501621c9c3ca879313f23614203878b27e616dc50986c512f613242ec84fd05b6307435d8c051a0e31347598c3f81fa1c3260ecd37183a35f2602c6bb23a2301462087e1189d301635d8c050fc234d46844c059aae366c70a8e6519e925ee4de8ba1174a25ec5608a9f875234d2509c7090a2a1a3a4fcc6e92946198421c84f50992389438bc6c50e11101e2089211147a07ac0f881df24a210bc1a681f7130a101c3318d84880f1b04058878b0f261e542089211147a07ac4cb81f103be4944217834d066a07dc4c2840727e61c2433180d501b6389416d82b5174227e4519897b1582081c6fd440782f21ba45fd87d1137a2e845d283a9180902c62089211147a07ac0f881df24a210bc1a681f7130a108418e937f0f9e16dca5a86e901623614509860b153e101c38b8e4f1a0e31346b08ec50d761d040af80fd24e51c5e38b8c0507520e8c6604c05a3a21f848af8d5702be)))) (q (q (ReplayFast.packedGroup 6 0x1da437786ed0bda1ccc05a86e90db20bcc3808705097a037c04193a70bf6048460d8d07195e31bc3b18243080e301441588fb2936246467687571a0517ee0ad84a129a917b6a0480c8897b1c1438080b50dde1d3433a8681097a1f4426b84532aae00549e080de84931ccc37786e90db2317c5e58c9d1982090c3b18249180a0ae447d8cc5123219d465f424986c21ddc6624203850210449088087072a0f1c1ee83df0286077c0b18273016a1bbc37486d903e2080c380824918be2f2c64e8cc107ef0fdc1b0835d198a1a0c63b43f78ec6090c60288fb0c9a24643858cbf057219d466242498dde1ba40ef814303e2021c1ef83dd072a17b41248c6b19562f6c1a982b91a0e19d4341868119fe3204671823b0112075215cc2f30ebe1dd449082b92e55092604383dd07be17b494d87290dde1ba436c81df028607c41ca83f705e609245e48bc30802090c2fd86bb86aa0d445ef8683178917ee3b1830710ee4b2c9668651024204ac22b856717a909261a9830710ee4b4496589230eea09241218407123231bc33a8c68849332bc33a86830d0217ea101c281082248440438395078e0f741ef814303be058c13980b50dda1ba40fb876900961f1c2ef82030a461cc435d86c10d8a3d9c01487d0816b027c05a87d08407077c0fb82730dda177c3e38281082248440438395078e0f741ef814302c605e421681f10ed2012c08c80f30e021c1425e87d1016a135c35d87310aca0d2c158805d0406092444b46bb840a0ac225ec09f128e26844c689af056204941038c0c84e70a042089211010e0e541e383dd07be050c0ef8163085a07c43b4804b27e61f3c2db87290e3a1dfc3c984bd128e2f845e58bc31c4a1d0438486b10d8a0aac26485d909fa2f5406f92af272614e41398bd2897b10443e787930efe1c7439493f30b6e0a049088087072a0f1c1ee83df0286077c0b1842d0ed2012c25e8c5f198e268471287090d621b0436282ab197e132439e85d909fa32ec06f92af272609cc65c85398a9201c40ad95f884e709cc29c44bd8822484404383dd05020e541e383df0286077c0b193f30f9e1ca438e87930d7620b42f684bc905b16dc1ca8c9d1336389438486c5055613242ec84fd194a037c386939301ea040c2a48ca28d770a042089211010e0e541e383dd07be050c0ef8163262a1aea2fdc353195231d46508cab041e02244dc45ed8e8a1d0439d8d050cea344225ec35308221f3c3c9871d0e524fcc2db82812422021c1ca83c707ba0f7c0a181df02c605e40f88769009617b40508027097a005c04f898d022a0494416882b10ee526c2fd8307135e020c103854901be36f4158482d88022114408c2bd036917ee0928353028117b61a985b7072a389438486c5055613242ec84fd01be020c9c985ed028252cc0948c648bdb0d4c415882d106a4b44496851b061252ac07a854919da318c33482cb824a10041798845080e06d467882cb0eca5caa0c5c4112422021c1ca83dd07be050c0ef81f705e607c40c589b517ae319c67d8cbd0bde04941a98ca70bda03d40818ce90bf6020c06e81411056101c67a86e90f9e1c24394871d272615222fdc08707ba07dc0c589b50bde329c1ef8cfb0822484465e874103e22f5c1408395078e050c0ef816305e617ec9f987cf0f26389438486c50556132427e80de8bf70d4c63389b50dd21f4467a80b50d8a101c43b83f7060d17b61a9812525b61dca0c5c08703ee077c0a1841103e20f7c1ee83c7072a48442f680f50232062c4f88bf11a66356c2f783530e821dcc3c28d2710ee21f4968840103ae2a2c49185fa831710440f89211010e17b407a81f702860f7c1ca815f1022310c726812510e221040c5487186a6212e417813c9023050c0af80870bda03d41ca8e370f6f224c421818a8ee70d4cadf45ed8ee6050c2f6815f010e0e541e383dd07be077c0bc81f703e2310c71b818d9126210c0c680f703151dce0a185ed02be021c1e383dd03be05e489384112422021c1ca83dd07be050c0fb81df078e05e42f6815f0ee51ea6421818c8ee703dc07e818d1c9a20f40eb8e368bdb17b42089211010e0e541e383df0286077c0fb81f113e22fc46998d5b1a9a0d4c07e87850e8256fc43b887d25a2075c54589230bde349c20085fb92c204f40948d4f0ada1dd46ac45ef850210449088087072a0f1c1ee83df0286077c0b185fa8bdb0a042089211010e0e541e383dd07be050c0ef816302f210b40fb81f1084217b44f88bf11a66356c07f83530e8e1e14adf92d1100624ec3d585ef1a4e17ee9bf87930d7517be7ab82f30ed2012c15b82bf26ae57ec8a590d302421bb4a0380c88bdb057c3db8c19020a449a0b1c17903ee10440f88421005e007408a85ef27e61f3c38e877f2e4a058c4b989f3136e2d0c07f930a82c716dc00e802f022a10c40bc87730bf60adc3d48811140a25444ef874101fe0d4cadf914b224e21f4401816305d6239449d886b0bda53443d54811a63e057c4af87b781fe449a3d4c9eb12de1c460af897a8bf700740178115004a05e49e087110bf627aa3b9c94b16fa268c4e589b106a6526c08192d32b7d17be00e802f022a00940bc82f30db21ba437792470bde1c444de894b16fa268c4cf87630486100c0928353258a526a388c7110e2f041407f895e8e23449c869815f057a) (q (ReplayFast.packedGroup 6 0x2c605880bb193a04041b0835d198a31dc2c189688203049416592d681770d4c3b9887705961c3465240b1998e1c346794063882207c4908808707ba004c08c80f5016a35d42db83df0baa10b40fb81df02860e5403180b10806057c092818b03661c4c3c28849105e234c2a9813d06a63922058cd750b6e17542089211016234ec3868d528163012c3b48411097235d42ea87950f9e1ba4288937f0dda16dc90884210f0a02c409c8d371a62176469c85831a5a116c3809727240d02c63c28d750b6e1754179835302021dcc20088770162355c6a78763048604a496640b18ee6200c49d887d10861d0420887950f9e35d42db85d50ed21c34058818f0f56354405286b10e9a0ac4102971e80c710440f89211010e004c07a80b50f2a1f3c374937f1aea16dc2ea81df02860bcc1ef83950502080c0b580bb129e2f945fc8bf508021d8c0c48161048256fc43b887d00c6210c0c78275006e51dc58c424186aa0d445fb868317c506263db95b68177004c07a80b51aea16dc2ea814303e2021c1ef83950806057c05d80a5031220f40eb88451c6e06cc0958c3c8177104405a87950f9e1c1405d416b80961da42088087085a02d425c8d750baa1e543e786e90a22077c9bf86ed0b5e16740a1816b02be090475f80ba84830aac15280d701b64064809900f0a1a40520b5c04b0ed21044043842d016a12e46ba85d50f2a1f3c374851103be4dfc37681f117ea2fbc0b580bb05560a9406b9027208a3ff46df905a82d7145406e8beb02c7116c82240bb882207c40ef80b51aea17543ca87cf0dd2004c0258769010e10b49bf86ed07ba07dc90894f701be04549578071005a0d2c1fb82568027012c3b48411010e10b405a84b91aea17543ca87cf0dd214440ef937f0dda16dc1ef85af03ee050c0f8839524220a040b1816b0106035c00980bb040609245f88bf917ea2fbc32697130fc22fdc1209141227e420422d871517d6126c89d424181ee04148558bed08b6160c5f54203982e2f9c0958202817702ec09c824101ee03fc122824982be1932122cd371a6234ec6978785016242ac69c845b0b0634b2120c64d02be227469141399a6639340af8125049102ee07e80bb0f5204063868d2481770d4c07e840302be04940d994970271004e20880b50f2a1f3c374937f1aea16dc2ea81df02860bcc0f8808707be0f741ca92110f26004c64e8bc918ba32c44ce8cab194a0d4c09284030f0a3c0c38694b302ca0404415884525524b340da855704820914ae792648027104405a87950f9e1ba46ba85b70baa077c0a181f1010e0f74908801318d633045ed835305960ae2009c1430802021c1ee80b51aea175420887950f9e1ba43c985b703ee077c17981f107be0e54908824304e60a445eb8be1179625245ea874102560dfc96687f911060cbc43b888f1092235cadf8307036a1f140fe8045017656dc0b2882900250dfe20881f1010e0f749088bcb016a35d42ea81f706a20fdc5e2429185220dfc1ae8c7707ef1a144b4437f880e0ae641594b2852304941a9870a84e731945e18c5f02520a420b5c16300961da42088087085a02d425c8d750baa1e543e786e90a221b640ef937f0dda16dc1ee83df0b5e16740a182f303e20e5490882810842037c15582a504e61b141bf82b918ca2f0c6358c5f131e3174094824306a609d4386812101c6040422f942102d50ae61bf87930fa20fdc6608d0917b60d4c3a082cb057221dc68383070cea1a0c67f820f19010fde179824307ee2f2c5ea812b0d76222c47d86511232116c5ec867717a10fde1fb812504860bcc1a98883109220423e8c793193a2f246558ca506a604943e88c0511f62364a4247d1846e09c460e47938ec61d9467846c582be1b14886935724311b160af8793086a136c362934111821f42362d05b235a1b1488b47d189b610d49a0892f103a08fc7fe4793a20a1384a30451180fa11ca139c2730a22404c8a990d70d8b098403084e12b0d14462889159201e5ac486a451189b6143480c90dd00ce5142286c4db086a4d046df88c1125e3fd2139d15522e645a46df90d882c7104405a87950e0a1f3a090c765065e235c2ab40b5816a4c542f740b5810e0a042089211072a0f1c1ee83df0286077c0b180b5024210b40f882730dda037c288850d0f261ca436289dd13b225343d4c0fd11391e4eb63949e8e53009c00b81148ddb10443b4804b0bda1bb4aba40b58556036c05a87088d8b04840a1815f010e0f1c1ee81df02f2193689380f7210909ce06b8411010e03741409211072a0f1c1ee83df0286077c0b181f703e209ca25ec15f1c6e49cc44980f70f5109ce208842d04e61da402592af07ba49a425e86c5056117665f380b11a7512f69348411242212f42ec870105611766208876900964fcc3e787090e521e4c9c985390a92176451884c8897b1284208859b0b261a0c5ba87d1293e4fcc3c985d9099109ce3b4804b0e3a0c743e786ed0e024e9c4ad85fa84072f9c1018c2084931e1478142038f0a062e0af8f028243062c14084112422021c1ca83c707ba0f7c0a181df02c610b417981f10ed2012c13986e90dde1b9c37680b504061ccc38e831d049217b4326894717c22f245ed8e250fa210043b1824301be1b149d384bd17be17ec1aa87e10242512a385c40710560502326c3530096) (ReplayFast.packedGroup 6 0x4a7c52187db129d1eae08f843d087228fc51b87010f5628ec3ea87e1148628ac20887cf0fa6542c3bf87970b6e17444e98a19144e0bcc0958939066a0d341b683630cc2255450a8a332956248420382d5142124e6208842f03de0e540c589948f5728dc51f86b1098212bc334867506de28cc36a8a2f0bfa1cf430c88ef12721eac474842e8f570e541e38a190f0a1eaa4a7c1f7145525363f187e516fd25264c187e312cd251e01284b71277077c0644929954a2aa43ea8aa09213106c5dd48e9946610dc01284b7081a10442078a11148655fc06482758db609d2472c335252d237651f87d9148523661238e6891a71da43c58b689197040c896489d947a225e0f583f291273de484a82952111223e15f827491070734540487d90e228fa43dc67d045521be4378ba490e328743f18a3a90df2e843f18b0e90932bec59b87e31675210e5da8bad0fba2c4a420ca37041e2b1241ecbb1175a1f8c589482f966620a621b88292075206e40d8b7a905b07b45c14829886e10e48ef847b23a9206e5d887e1175920463c58805976a1f745d647fd95761f7c56847d1976a1f645d847c58112261a3dbc437237612fc21b802f02fe06149f891648f531d6c2a44793850e4f2a389c4e70c410dfe25f837e8e1b26f422d89b28e1702cc362cad51352117c1d096dd1561164625f802f13520eec7a78b1a8aa7506c57f45118a22294c1cf8ab08a230e641cb8a4a8773144452783b915e514461cf83a314e5118e26084af0c66585a08fc6c5019a10e408f851108c616442a9911a8d8b118c8624591aaee035c85e84772165154e05c84630a22047c26084af096e10e4362870b0aa63ca479590b301be43442c8870d21260124a4984450886433c305852f0e024f3c41986cd117e1e2cb318b690bd21d2499e470d8872118c2a990b30d8a434405c811f01be3cac794870b04da1c34b1e90ce8e1b13042578031003a12dc31987011e8a08c441992e70d99154e288870b0d8a035c2a9870d0e2600f471f84450c1646c401e8031003a0aa4b088f248e2741acaa2902e8e1b035c385870d2c7a41a2386c70d0a221c2c36282c5807a06beab4825d04c600f471f8443088a01b4270892f0ffa3c8ca4888bf11861d8c48e82c524ba22bc405962f11f606bc987470d8aa61c2c3628439233e4854aa2963d2425154e2a9870b0a22524c02480d70e1a41a413095688e1b1c34288804901ae1b14437906a8e1b144406b84c1096e1c049e7880724ee417a385c6c508c6144408f84c1096e10e490190bd2452035c82b803d0e1646a497b8261244e1c046e2470b8a22047c23190bd01ae415c01e843924065514913823f103a207c453880b088a538c3058259023e118c85e8439240612fc018801d005e08bc05982a528b247441bb817b21511b1605c8511023e1b6416486c5010600f4789936901be206c92e8259117e545c8d486ed0e120b5c54e46ed8062007431996e08d8b13b42318511023e154c91d925d117e05bc82b80d7217919464ac899901fa292a231c4630ca2154a35dc6331e89194628885d9850e1c522c8c439216612fc25b85051c0e432a1bac14906e9154e21c920a8a1b07f4130959e88c7487408fc50d0bf2118c06e84af0872035406d85910aa6047c5b290d0823f3fcc859847900ce41ec9b482c9103e047c24f880b2525164624f80dd08c617e428680d50bb212bc25b85190e0e010c21c86510d76019c23c8591101222c404681350b26152c66b870f22451aee8859213242a0a7c9cc80a88ca3010c826900320d241ac14f82c927a917662578b648b23010c7f092c12465143606e8437208217e425784b7093e035445a948d2202036c8fc91f7214e4da414f925f1631118e2fc80dd08c614342a9852f095e10e424f88b501aa036c8598ff321a241ec23c8dff0885154e01e80db1fe51436231843701b6429a231c43723de118c052852f01ba12fc01784390a1a05fc82f920b08f254f4452925d0aa65c4c8be817701aa069ca22911a8aa710e4905801d005e054408a8315274646c2231c52f01ba10e48e8855308c61444905905f08f257322a9c17f0a1a144621b91ee8a1b14bc06e905f0872573423c920a88c712fc21b802f0872061406a911b22fa05dc0d391ef241601b4273804305362014054445f93522b541d48b1a880313f405085ad2dc50fde8558dbf21190dfe017817707a205f2196c195064f06f4a5a43078d4e13cc6fe42cb80b20c54153819f170906de0db93be857303dc89d42918b5a18f213ac2bd21fd047e83d90b31fe6047c55e42739bd637bc3ed8de681330264348425782363deca014249853e370c164800125bd0916241934c84830f6c1b193d884070a944f641cd954a1f8c55041b38b5e13f40e6416b86a61d14107830b141621f41968a8b154d058639c877482870d745a2413986a603f43a083bb0b21040609493f481771a6c23140b187ca5b72043c3570bfa08f41078745060e21dc43d92cb11de2474327861b05c61a5c27282e52556499c35c4063a9fe02aa009c4112422021c1ca83dd03e2077c05a8d750baa16dc00980f500c602c46328bc30e1a317a058c08707ba02d46ba85d508221e543e786e900c61e4c0f892110026046407a937f0b6e07dc0a182f307be0e5420180b117c22f2c5e48bdb17aa0dfc121812b064d))) (q (ReplayFast.packedGroup 6 0x10dc21c880500961c0438386c32486242451d8b9314de2e845de86850bfa1f7c59b8b7f13123c9c4b0845b16ce15d42b4898316a2187c56492e906421e44136839915dd262621b84390eda3e3422d8b6692130d6c3ee8b9b17521cdc2fe951b0c31201626084af0da21eac5d64325813209d408f86bf100a09d40b986b1086e10ec3b4841b0f16523c4848622813309d40b98099023e13042578437087628744c4846314a60c943b494a90f161b44319862305063daa192cb170d622c7c58987db0d7e1a143368b0716162bec58787370bfa186447588ed2596248c192498d86c22d12192c7370eea0c941b0954f12ce116c2ba8b029313026413a897b8d862c4a4afc45b16052426b2a895084eb05cc04c86b1023e257c13a870b107a1c0433c86850cda21244378909162e030c5858b1b05ce56d439e85fd0fc227942db8619160e23ac2e892a91606116c09585569213047c4af870b04ea24243d58963977a1f645dc490982e6257c08f80990e1620f4380890892c310dc21c84252371257e0b980990d62047c21e8439143a28fc43e88dd0fca491451b8a2b14661c0434086752a1656d45108a2f13a616dc2e8873d0bfa289c30c845b025623ac954855682e7026408f8437004a12dc0b98a1d1422257c51f88dd0fca28dc51587012a1624e24afc173146e047c04c8173143a257c3b384370062007402586c30d7e1b5c7938a0d181e1b141d58a1492bf284450e8437004a12dc43e8a3b0fce1f745158a43146e493c38089398192223a474c7912cb5030e58b8b1f01862c4a3d5c7e30fba2f043618bb482e7026408f81730f562a04474870b110523a608f88e915521da4793804b153923a63ee8a9d0d062a823d5c1730132047c2608437096e1eac49c88e90ece1a0c79386fb057e3e7249cc437004a12dc3b489391e4e032415e8f3091d310dc4748b13163e012c380866d1e4e2c3c36d8f9e92731ac42608437096e1da44638f270e021be419e893912a123a647487dd175a1b0c1708a6e91d32ed436182e114ed231e20e929e8f57026408f8437004a12dc474870b111e0324173830717721f9c3ee8b832a162f02183c11f129a1f8c3ec950b17790b9e08f8b1b162e1f543f08b1f2a162c1a0b9c099023e10dc21c817305ce0c1c13a88e90e1620f444187070d0a223c42480cb2e1a10942c8470b898212bc341867d0d99164658d80b308be164406c8ab08ca30af487c4307823e02640b982e7060e1944489430782e6047c04c82e7095e0074183870b03a602da385c11f0d861c2c21b8a9d057a03348774307864212fc21b8025096e00bc0be80c9060e1c2c877915d057a29f44ed815f0166267a385c4250e150c1e21b83070d8a144456a83ab15591b16141917e860f10dc5238a4f0a220af487742e7897e10dc01284b7005e0ab4449846304ea294c53783210fce1f745308a7724a2493c527817d01921444b6b90ef15fa42520b9c099023e130421b863304da0b9c92881730e0e3dfc183828101aa257c58941738c6609ac362826704da12fc01284b7005e037c0648173126e2622362c4c1095e00c400e82a9270a231c11942e784d618cc04c811f095e00c400e82e70d8a0aa405b82330eaa067418f46c585ce09ac133826d0c661ac426084af0f561b4436280d51626130431984af0da25b74140826d097e007425b802f12c205f44b186f90ce652340f681f3022a42644e14963886e257a4b0c4c10c6612bc368828104ce09b421b84b712721be44afc425237e40c4ac190ee927310f425b84390cc219cca2b924f29191b1621b8025096e254406f80c914aa4e047c184250d891eae135826704da012c38087070f56037a1ccc3992e191eae21b8025096e10e40648a551f1a3e0c7728f9f1e223e44142968c85cf09b431984c1095e10dc21c93850d9a1c1c342868310925c3406f8025096e4e04212845e8133130425f84af08761eac1b5809904ea0b9c21793d9068a0cec208840b128e1e7431186cd0e0e24e4136938501bd24e6156865181ae4df2173c7ab013209d41408421097e10dc218802f08720a9c1ee83c702f619448c49151127223a48c982bf0d4213941738a7d133e3dbc4354939881a091c16980d11c6923a626084af096e1c0437c86670d9919463d58099023e130425786510e021b3433e886383ee206a328c42b04ea0aac1408421086e2eec4a38651214a2bf487f4651ac020afc4314275898212bc36986792b6102663d5836b086e00c400e8275085e0f841ed83df1ca6026402587010d7e3c9c1198f9f1eda4b0c788409988c613042578437003a1b44319867f0cce23a4793833d1ed637447a682710506026432848e9886e3db41418a6a88c7130425786830cfa1b4213ac36b087a009425b8439068a0cec1a0840d0822103c79380c904ea515c33088e90d9224e4231826d12be1a1c5ca80de92bf4ac4344493986760d14793836b068210442068025081e12dc064827511d209c406b82ac91d3130425786d10c6623a45354275886e1c0438386c30cda24e45338a7704ea291a49cc36b11d209b40f593e301bd23a621b827101ae224a3d5c43d086e00c400e84390f5624e451b804b0e021b0c35f8a0d145e08bcadd8a1504223db4793842f068219844744951812a3e3a4a7c283141924e63d5811f06660dbc51d8a370e02) (q (ReplayFast.packedGroup 6 0xf7c06c836f130a4f644a386fb111e2a7206cc0c307be239404c82590d921ac421e84b708721a2c06c866128ae10349ec9211069a0db45628b8f086e10ec10787450c3a23c4476880312460c2c07a8173169a16463a9854882e7040c3ba898281b3026412c86c901860f7c21b801d005e10443c59211085e09d41b6935d02362e3c562897f169a083c46540c382e62c4c04c817301b22c5c1af875f023e1b1406186b10d861b043808b1b16160b9c3f0873513ca2c1c430890926fe56d458787970ba208f42fe8ad516061864179859090c310dc01284b712722a0206cc0d90d8a0a9c1ca817301321ac408f84390ece218402586c30d821c1c340866916362c2c57d8b0f047a17f4474873d0c322ac447583cd07c63cbc96581d715aa26a4aa88e3708b627942ed8b0291d310dc21c83510e82083c8c4918b08f63fc2430c17316251b1606c81730132047c5298b1300960b7c54087010e0e096411482d7050610dc21c91891eda462c79382872b621bb4844847b0196408206cc1730132096421b80d914a608a414286c4845300c400e935e81b3036411482ac8b23100c477812b110908a60b988e91636164406c80990d62047c26084af004a12dc103822916161b3430e88f110c22584540895d162e1f84b878b070106145c4bdd55d01bd257626088e9095e164411486cd0cd225724b0c5910452130447484af0d9a24244aec1730b2208a45858099040e1ac430e88eb25962c3caa888ed124623c443088e916361cf426084af0d9a1c1c4ae89612e462c5a4b0c68115f611ec22d94b716060d74acb495d886e477a484c43d08721bac92148e982e625ea2c8c09904b209d415680d982e62c4c0b98099023e164406c8ab08b231b0458586c3055210dc107859122fd03660b986c316360aa408f940301b223a438082e691d32b5425f8437005e27940be80b308be26a4402c15f22b91f16b3c820b041a2afa30fcafb0c3e19ec41e46ed8c3e20f433d8b328c3f19dc33a88488a9f1f1459d417381320b940b986b1023e153c3e886ed12c61a0433486750c3e1ede3d58bc10fbe2e0a3d5c7e50fb22e1a30fc1e108460d5c12c8437003a009430f8bc116762e9450281f30ec208f44c3809d0112049477095a68c3f108c1ab8259086e007401287d9167e2ea45cd8a0903e61d8c11e873d0bfa262c04e8619011204944768ee10ff1153e04c81730842096408f84c1097e12bc21e8437003a10ec012802f0a9e1b3441e8bb10c5e19ec3f28a3916662dec57581ed03c207cc4e1817713fa25fc04e815f011240422a7c7bb0132047c21282e302e6108412c843708721c04383861f0d0219a433a95b10a9e17a43f28aa516762e945cb937f010e1c74566836908c65c3415383e31c1e2744182454f82e6026438082e30a9e2a945c185f52b69153e04c81730e02187c33a8669023e108c17183570d621eac5488b7716e64dfc3b1823d0e7a17f43bf87970c322b8447582f325964b3448a95510a9e2d6c707857b13e604944b947ab82e60264380861f0cea19a4340804b0ed2047c211842505c60d5c210843d0876542c3d5874f0b1a2da451c85730bea15fc3bf95b514fa25745448a99152a2a3417981290e7e14743b195208f57096413a8259097e10dc00e8025005e07b40f98177013a0c8423f83ee8c3f047c21282e3084210f421c8883248a4dfcada886f0efe1e5c2db823d0732187c4a687e3060e17445778a0116ce07b4095818b138d187e5dc8af3170607b40f081f313962814507898687331f943f38bb8864b25345dc87e7170505ce04c811f086e05cc19282f90eaa0e6430f8b690f160b943768a6f0d862eb2376c7dd0f5629da30fc4251f050e6617c842104b212dc1f28f270ed60d141a4876920360b9416a8b28864b026412c827507320c9412c8462864b10dc1928f271dca09847b643998132096413a843707320c84231c01d004a401a1ccc425023d05ce08f8767100a026412c8437004a05cc17c8f272806049c23286ed084a40c484a87b7272224c487780d5239105ce3b3809904b21ac408f843704ea05cc250849f12a23c9c212832082e7026412c8275023e1d9c21b801d004a05cc2c6809d084a0c8479383259dc609847b54321a06209848bf427580620074319823082e71d243b3809904b21ac408f8437003a009425b948d12a23c9c5b488e90f161ff413a92bb02e509d63ef8bb50d860b9453b4173886e10e45938ae1072e5c3204cc6b1023e10dc25b817304ea026419087670e92118c192857f0ada160ca4689511e4e2da4474878b0ffa2ebc30f83991455187e21b84b70d0619c480d861f237e472c3de8bb4864b118c1928a250d062d32231c76700620be479394030c66118c60786c3146d118e7138462864b1d9c402877d0e9210dc19286830d0e19c4231890912c22da43c58bb516662e743ef845b16f615cc5b14961884a3e02484c2470d6210dc79382a70676254413880d305a5201621b84391f163c9c4b0461f872a0e5c4b08ad915ce116c56e43258ece00740178a15073228ac2c689550236040c212832487331f7c51b94a914850c9621b91331e9a3c9a190c09904ea05cc08f843d08720c9419094a9248a106c344948f0b6e2eb41ad87e716f6493c2e889fd16c604ac16c857d16990c86192809904ea05cc358811f087a) (ReplayFast.packedGroup 6 0x15cc4bf926916c6082e04492bc83d310dc01581e90d065a5c53541e9823e1f8c3cf8321005610dc41e8a6f23d61ad433c8b92821f12f4015811f00620074087820b0f720f9c1f486c503d208cc3a8867910221ec20f4c02b0f720fa41f38395023e10dc40180c314de292c3f387dd14c229dc9278a8713ae1d4c52d8d7703d22562401c02b03421ee2362c20b097a00ac3dc83e900620f9c087811f086e007411592eb07321b14018801d045628544658a2e8d8b10dc401439994de28343ee8a7714d652a4561420b821e12f408f83991059043e25e820b0d8a043c47483e3280523a608788ed159a00ac4498b97086e28fc107918c912710f421b8892821f043c418c6751761043e018801d021e23b4118410f840e0f8c1108127021e28fc07a898706ae2ec434086690a9e2e9409d8831296d1b161058031003a1b14474822f11db1a0c5d848e994e619f41728a3e8d8b082c53984bd005610f421b81a30d8a224e3a58642834710dca0188370346030a362c20b172e29cc4658acc841712f401584370062007421d87b90e920f9c1f486c5112608cc4748b8f157e2dcc53286830b1a030c51789770346082c2a4912d02062d1a474c3e707d200c400e8749112608cc21b88e9158a1a0c4018a1491d30f9c1f48031003a1d244498233086e232c535868310062832465c4370422463244bc43723d5224e21e84370c8619f4aef46c58e9200ac3d887b907d21e2c08f87df14ee2ed434182e5148512f6190802b023e26a425e89c70d8a1f943ef89cb139e1c363a48a868d8b12f44e38437087226dc2c48573135a270c334870d23a912f619089a90056047c3f187e70fba272c4db89cf0f722a1c92783950ea61d544c889b1134635dc4a581f3136d0c860fb81eb0d8a12f4190802b023e12fc21b81df266e4b844e18aeb13fa057c8b3915d0f4a1ee45d848638fb62eb2362c4bd00561ee4362486196f6270c5628bb515d627f44bf83a102be04942e08f028d8b047c190881b097a049c0ef81f10d8920be3a697248e8315fc08b44bd864200ac25f8437005e12f430c8a6b03d61d041e2817b01860c54417474183e2007401781150c3212fc017882f03be05da25ec395064212fc01783d707ba0f1c1ef8ac5138605ec5758bb10e82077c0f889fd12fe0d4c25e482f93861d1621b80988d83047c00e802f022a04740fa858710351876206964a8bdf127c17e4321864218742f7866906de1d9c025802b098212fc25b801301b61c2437f93d9078e0f7c3ce87448c3b17bc0158321056600c433a801d0d064b1a2f7c02b06421a043418437003a00944178a0d14ae07c44ac809d011240ea190c02b086e47ac08f85ef0c3a0c8441781f70d8120be21b96968d8310ac21686190056047c21b801d005e29bc53089990fb61f8453b8a73291e1e2c53495c70f6202643a9811c8c3b17bc30c802b023e10dc30e894703ee10349fd93d906c6577c0618a6f14c21f6c36086ef14ed1b063ed87e114ee4a7c539461d91ca187420682d28c3b17bc30c802b023e10dc8de8a6f148e223c38281df03e207dc06f89d712b229840418361024a1f6c3f08c1b14ee29cc399914e8c3312bc00e86188bdf00ac30e87b90bdd18be0928c0c8bdf047c0fb85ee8c3b047c0fb83df0bdf004c114432187ba0f840f7828914de29cc3f08a608573174c1c540d9803a00bc08a85810239030ea33935481330ae484f402b805620bc30e80d90e02030c430811e80570c84417861d0186047c21e843b00560f1cad8862f147217ba015c099064220bc30e80d90186047c01585ef83ee08a611485ef170e1f545c145ef8fb61f845e0422997722ef43eb8b7e8057251c25f802b0bde225a04cc321072a20bc30e80d90e0e1c0402580c30132096408f84c1097e12bc00e843b07ae0f141ec82292b6202dc33b86c110c2251c06882d5069207c4311877f0f3a4fcc2db81c503ee1c4443187e12e2229ba431ca7316760a0c449471193e626dc570871112e5218621b82d7111e2a9455087e103ee2a42190c82f0c3a036438080c3023e10dc1908363085e4f642088947111e24a2190c0c311ca20bc06c8701009610dc430867710c61b0416d8321111e2a12360c4c1097e10ec1a2841108161e74311432190c6036443086770d82026412c8275018623943838701086e0074012842f05b60db404e888f0642224c14a8a4690c7036406188e50e02218a449c437087246248c5847b2041218604c825904ea0364380843d0872030c4728661105e1874383811f0d1e11d44308863ac82251a430c43708720b5c4478a9514f62a94550820f0fc246248c5919321c201b47a4482f81b2030c04c8259086e1b0c35f82292b76200e3e2918c8c3b0364380804b0186026412c843700621d9c1b786750c3a1b0c7938229181e4f643e2894722fe223c1428a468c3b03643b3804b0c3a1d163bb8b688c3b03640618675098212bc36a84bf0e8a0f1c009879c81b3130425780d90d9a187433d809904b212dc5ca8463105d1d161b784c1097e2614786842e8c3b036430e46c597622b144bf89c313fa049409c461d818605ce431811e81b3030c04c8259095e10dc00e80d9045205cc19c83311e4e29ac449861983d602da0b9c0c32b76026421b8a6b158a0b7c1058a9d1ed63db479393d881b3030c2608437096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac386420b82ca043c0bf801d005e082c1738587023a1174087817f003a082c017816505ce161c08e8437159a11645a942e785ce043c0bf820b003a00bc08a845d821e0ed421b86d723750b9e087817f041600740178115130e2b3412bc0fd08b9082e0b2810f02fe047c25f843d086e007421d8025005e10e43a78a3902f6073430f86830cd21a043a28257013a026408b856d08fe261c5b58b3b147e082c5d2425782ca00bc087817f097e10ec21e874f147205ec0e6811f0c3e19a43408745095e00ac21b801d0426045c12b856d2dde0b9c401474582ca047c21b84390af611fc5b58b3b174a116c8ea4257895e043c0bf801d016e05941098315023e00bc25f843b087a1d3c51c817b039a187c19082570ada160c17381f88c3f2ec43f28b7a85cf043c0bf84bf005e10ec21e81650e9e28e40bd81cd023e1a0c3348e0f05ce11fe3f286c516b62c9c22d8b7685cf28fc1718aa4842720dcabe8126839b0594087817f095e0074017858d0afe045c41b81272afa1d120c7c21312090596087817f0642047c0b2818f162e2c6c3ea87e1163e2c1c15c847f021e05fc190818f023e059458d8b170fc22c1c3ea8b1f057220f40e689e505ce1bbc5408437004a12dcaae8650839b2b5421b9716831f00ac08f832102ca20f4087817f095e0c9411582b9100a145c38486ef039a11fc30f957d031e0b8c06b937d10f9187e30f8324831f047c0b2822b021e05fc19282b9100a12bc23f8321107a00ac28b87090dde0734374886f0db202941ca83ef2afa204438e81cd04860b8c0d1887d12320d9447a8305107e03d40c748118642047c41e802b0a2e1c243778437004a12dc18e85d301921942402c10f02fe047c0b2832504560ae423f881102ca043c0bf832107de2012408c10f02fe047c0b2832504560ae4190802b0e8a1ecc40283f1062a0ac2402c10f02fe047c0b2832504560ae430fc1e1086e200c3f18aef0c3e2802401c43715e6187c50247b3887a10ec5c0831914710ae625f802f02f60ae40bb422b92c61f8c3ee8bc082cb08ac0b287b3021e05fc01584af003a200cad680b6900700bc087817f097e00ac1e8817b0e891ece015810f02fe0c8408f84af086e00743dc83e5062a1cd405b80c30fba294a39ac2f90eaa234c2578437003a0f9418a80b7018629da0b2c735021e05fc00e802f023a1d4c190802b023e1ec406c878b042605945834735821e0c84015843708761cd455883550e761ee41ca94ab12464b446f8859115fd1cd608f843708761f742c8810f00561ee422e84bd0daf043c0bf802b097e00bc31b817b0d67571c1c5463782fe12bc21b80992afa03348f58437087247548c68dbf21f1187e1cd88048aeb27f40af8aea897b2d5c0828ad087a31d543c883cf0f6508ae08f810f06422c5c115817f005612bc21b801d08761ee425e87530a9203641f28315016e0f4225ec02b0f72043c21b91eb097a0f941448a6e897b2d440bf801d005e2b2408e810508bb10dc89d422b82fe10dc00e802f04262dfc3b4878b0456012c5b487530eaa04745a88ac908b3041489d44318062007443d823287a3030c537437f96f608ae3f38bac8427084c5c387dd16fd084e3f387df177908265da87df16f5068e41e887d0cf22e5c3f18b9282cf2dcc3f38b9282cb1f6c58f410f897a0c840158031003a043c0b28b1b0f720f9c1f48167045608cc33c8b1282cf0c840b28b1b00561ee41f48a5307ce2ac421b92eb11962c2a0b2c437023e00ac0d1918d2dde0c840b288931616059c50e820f041a18da0b3c6831625059621b811f0056068c8c686c52dde1e7c190843108722c5c41e87d523d62c7c2ba866d0d0a19e45878afb1616116c22c845d0d6a1acc5818a530bb60f8c1e8837f13ca2ac456a9165042608240b28167268515d6190811f162e1f8458387d5163e00ac21b879f107a47ac43886d71616187c3318575161d1b5e35a820f0c6f294c1f18ab08aeb11d4190802b086e10ec21c864508b61a3c581965714bd068e08f802b0d8a10dcb77879f064210f4018801d087610e40d18b17107a1d7c3ea87350fc22c7c58386d728fe21c430f86370cc60d7c51c8b0f15aa08f422d8b030bb615d44f2928712cd1b5e342826d15f6145c41441a3823e00ac21b81a32dde0a3e018801d0cea1a0ca3f41a386422c4a087c4bd023e043c3f281a303da2dea0d1c4bd086e047c015810f2dde068c1f186d7051e067c1528031003a47ac84f913b140e182c34182308daf047c0f6894c851f10dc08f802b231a1b143f28893051e2dec5c78ac50ae62d8c1078a370b1219c4599845b17391b1621b843923a90a3e0158893023e1f9421b843923aa4634341828f0cd21a04362820f145628cc510845b0ae6289a362cabb15822acc22d8573156d0a3e21c843723aa2dcc334868117162cac0f4c45b0ae62d7a0d1c11f0fca00ac0f4828f03461a0c4498a6b171e1ad444b41a38056224c21b81a3146e29ac5c786b5041a46420d1c02b112610dc8f5918d0d8a068c35a87c5145d1b1621b918d0056224c0128a0d14c21f142c688372bf21a044ac903b0112295a147c11f0fc600ac21b8a6f23d60a3c8c641e9886e047c01596ef0fca1f8c3cf8321006200740f4947f0dda1b1443882e514dd1b16018801d086e009421c86d70cca28dc5bd8b9d0b1a) (ReplayFast.packedGroup 6 0x4dfc3e9950b0f2e16dc2e88a0515e62dac1fe82f308b604ac09042e7823e108408881d510fa0b8c44142b994722bca147c83d047a08ec43789091105075608f8679107906d6088811f084219dc41e4111806620c4019802b023e2e5c088861f0b122cec220857f16a504460198bc10cd22e945cb802b087a10ec3418681147e2cec2208b530e9a28e4579823d0ec60fe41798587130e0d64044856d16d604a49628b2481871d341474033823e10f421c87e50186044401981b5136e1edc30f924526fe19d45bb871d0f2e2dcc3418ae114560e741ab823d0d022c9c23f858712e602240ea8abb051f0da4089831f051e0c120dac03301860444015857f057206d42c4890903ba15cc20d86ef26fe542c3e9877f0f2e16dc2c6868305ce04f41fe8321144a2d244b78b41060e2b6a190c441145e2e2c4bb8b5f15ca0c1e1ab823d0252116c179812085cf28845908b2b12d62c8c56c8b2f06ae08f439f81290eca147417983f92a3d06d615c802b07a206d215cc11f084210f421d867d0e9619942c686750fa22d3451b897f173a15cc51c83570ec608f45b18aeb0a3a04a417983f9065e235c2aa845b0dd9082e7d68b2e83bb2cfc5cd844116ad00ce0618111023e1f94019861f15221a0c1718a2a8067030c0198111153a15fc5a681dd171e19f41718a3683bb00ac22081b58b122cca019c0c3022200ac018801d004a00bc2c481ed135a19d401984410afe26c20d1ca650882296a09ec9f7088227aa08ecb2f0cda2882088c11f0fc6271c08f81ed0649030e08f87e50fc6108400e802f02fe0ed406180f5027a20f4192822b0572044408a8983022e1ecc1ac8aef05e60fe408e8a01083a0c1c2b485d329461bbc5b3886f247a082a08ec1251c6e212c448411182fe047c3f2813d064a08ac15c8421107a03d41da87e303ba280408e83fd022215bc56481a316ce0bc41a795bf15de1d9409588770f2e0e2c966884526fe16dc0da82c11105047607a83b502fe0074017811d0f662bbc1fc815f031104f609e85870b1a163c23f8b26827b03d40bf811f087a007421d802f27b6045c2bf85830ada1edc30f897312d22d6c51c866906b228ac3b2812915c22ddc11e813d05e60fe4962420b910604a412192c8834703d41da817f003a00bc5648115069e56fc43b81d71c6e077450040c38186082c0bf811f04561da4210883d00960ed43f1802b226e095c84081a3225e1aec8a4829f05ce29ba0d1d081087244fc08f8421107a1f8c01581a322921c1c8a082970e29068e103811f0456108441e802b086e1ac430a8b9303460b8cb2b937f1105095e21c913f095e0074729957d22925a748978dbf21a5082e0618031003a082c19082570cf61a043438b8f04622b1452c8a3684af082c0bf83b5084200ac1fa8257097a007421c913f226e42048a0900d07de394cb4e84db00ce0ddc8a4927d21a5095e21c8b3304ae44fa25ec031003a10e434186750e0e1c14118913f201a45248a5912f08f258121fac82f023e1f9400e802507ea2ccc59386831e650fd608f87e5003a00941fa809d0b1a11fe015811f0c3e2d0c33a845988822dca1fac02b0cfa1a0c1e8cb8f08822d32190c0c304160ed40bf8421226e0fd4173802b087244fc89793a3201a0c8438584628643029415842e7887244fc01582a70f26434c06a81228417047c3f2802b0872059489f820b0c3e1a0c3408463164e095e23c900c841710e489f8837005600c400e80250b1a17e49349141201a11dcab28259196d0596257817f04264202061c17f023e1f9401584c1095e12dc21c80c305f205943b3882f0e9e049c1098b69169e03dc105861f0d061a048558463164e11e47f5420b895e05fc10984c1096e049c3b382f90e9e2da45a780f7106e00ac21b8025087216342c485f924d242d410580ff164211f47f1420b886e10e4b90896a82cb047c3f18421021e2d4407f894903e60c92087c43708761ea2061c11f0fca030c41780990b1a2aec0828b4281871f8c2108325159203f408289490b022d4204cc717156a03f44b7402b823e10dc190810f02ca082c04c80c30056082412b913b0afe12f212bc11f00560b9c08780c301321f6456683d104ae261a1e8c165023e082c01583210b1a0822173c10f02ca030c04c8321086e2ac489d80fd020a259c2c38afe84131edc58f8b1b0fae2c1a0e6c209162500ae0b287490186043c0bf802b098212bc25b87b90f622d3c31b40c381320594087817f003a00bc22e409982ca043c0bf83210056047c25f84af086e007401781cd07a205ec3dc83e5016e026439a831501860b9c52987df14c10b9e00e802f0b1a1d020e6c1cd023e082c17381650fa21a0c46e86690d0210dc00e802508722f0459d8ba50fbe2e0c2c68573013a153c95e8b6a839b10dc08f820b05ce130425f81650ece0be43a78b690f3a043c1da87ab23760e1c0e642e782ca1d9c17c874f16d2082c087817f064200ac08f84c1095e10dc25b8b1f16361f5c58381cd23d62d3c3d291ba84170594087817f064212fc21e8437087600bc21c82e7041611643a78a3902f62b5436291651626057c340866913ca2bec58785db12bd11660b2810f02fe0074017845908bb571408e445986420b9c1058ab116360594087817f0056047c21e843708765bbc1f78a390e9a116457f42e782ca)) (q (ReplayFast.packedGroup 6 0x100c521451b803a00bc4d881172131131621b801d087600bc5148548897b04542a4447f90c62dea22fc74911a511763a988d288b311e48284431a552245a205c6d90f161da421e843b009652a43748731142228cc3a88243123228ba201c4030b82274a201c5b70b7a04bc51343fd948204021fac43d08760be43ac43dd887a00c400e843b04663f24aa1412f887610e4097856687b30d841ac8b16806700cc0618b1a8203030c0808bc0878b16fc5b743bd807a548a1ddc2852c610ede3a38df08767104453443a786a6146a1d1c4350a4102be38380ae86d3126ca92435786c2570a197c3b3074d0c86210944e860f1f5c3b8430587d2280a0b0c36102c10bc631c9530849f093c30342e789e65b620cbc053032d0a3e167877a84df13dc32f40c38f3e030a134c50328d508de1378268845701ecaad40f990a203e2072c2f701c908a634b8698841358e459641e989b649ba0f3c49d0989075e274869e836b10d4a2941658f8a28bc50a82111419058e22c8b4281fb08ec11e8a9881870404019843901fa059458f81b5162619a458781e912ce030c0fc85db16061a0c3408463143a2bec0448162818700cc0b280fd162619d4585802b03ae030c0f341d7806603f40b28b1303ae07a633a8b0b0056161c57f84410b1e2bea0ebcab1162619d4585802b12ce075c0f3caff08821a0457d41d78cea2c2c21b843b0e9a160c2a4868315f603d450e816b811205aa0dac1ed02ca00cc07e857f15fe1cfc2b98b03005607cc4d48aff0a3a0074017843912ce045c07f913f0a6a23342c4883515f611e409d416583ee03f408084bf087612dc21c816506860cec208840f081606d42158b8715ee28242f1874f0ace2b445b783a32d71059607e836f085e0074017816503ae0f74908845d01fa20bc33a810100561a0400981dc83af07ac08080fd0cea56c430c81d706de00c400e802f08720fcc3a786830cd21a04231822f060a51b40f88117141a299c52b89590ada02240b18a5c83af18640178139086251b453b86b303ad059607e836f085e079c30c8a6b098212bc36984bf005e51b42188315078a0f640f8817b098212bc369882f14d6270c5a6897f10fe03fc149816483cf03f41b7842f078e0f7490886c1105e077c01784bf02f62b1457589c3169a4c7c4fe41db8382256a07ec11f01fa1f84080803303b62c7c58381e70bea0e2a0f3c11f01fa1f8401981db160e078401981db023e03f43f08b0703da00bc25f817d0066279456a87851352117c0c641db823e03f43f084bf005e076c0bf81f70452206c208801303be07c453089f302ee25cc1de81d715c20bcc3c284031c6e1c4444885b7076e4fcca5186ef16ee090c54841db83ee07ac4db413988160d8c1e2842e81fb04040198b17177a104407e8363242210bc537861907b2271c01784bf078a05ec57781df14025c440af83150c9903f65648033162e03f41dd81e681fb00cc58b8ac90272076c4c1877301fa079e0f589c683b700cc0f88b1683af1044538413980662c5c0808bbd082212fc017887703ae04e44c181db03ce28040bb89c71c6e29c4577413982022ef421c8139024a04a450085db16cd04e60198b17159207ac09c89c6820300cc08f87bb020208a40f487d503ee2c5a0c6c38302be06320f4c11f02021eec114803303ee2c6a0dac4c1097e0d142058cee82031eec08f81b5020207a4115857f05f20822115c11f020207a42bf8b4d00562b142b985890b1a2d8c599897f07a20d4c33e8665146e2e74044845b146907a65d887d716f50406340867502022e5c3dd802b097e007401284b708722cec2208b53045619a434185870ada2e0c5d28a3f013a153c5b585dd0b7a116c82341018cea012c0da87bb023e1f5c0808b730afe08242c68675157e1624595857f168e0074012802f087225dc08d81030cd21a0c5c5809d145e02240f4900882031a0408f87d70f761d8425f801d004a12dc21c810103aa08ac5a185870ada25cc3418b5b0bba19a4515809d02522ddc044835d08b608f4aa88ee7208e23ec3df888a8457012c0da87bb0afe08242c6857f156a08ac1078236845715fc2b98b410cea08ac11bc683144908ae4b78031003a009421c8259011208c404e902308b619a45a441d5964e15fc5904101823e1f5c02581b506de1eec015852f08822c9c3348b2f04122acc08085731645040608f87d700561104593873d0f0214740ea810103ea25aa104c767098212fc00e802f0b1a1d3c5b4879d078a07bc08b812683ab17f43b088fb0e323c3c17882f3150a2acc56c83c527b1040641a8100836b1eec019802b023e08242bf8b1315fe19d42c48b0b08822bea019c02b023e108401987bb0fb2082411587d10b1215fc33a8121967604465a98441172d00ce0198bc1023e04442108bb906b604845cb873703aa584c0da41d580662f0408f8111064a10845dc835b02422e5c0ea88490ae22dac39b875f2a16105c5028af307fa0bcc0958881023e20f4147868510f907565dc802b023e11045a98b45124224b496592a9036a542c502841715e607542b48b6a83ab1d7c0959553023e10f421c82370cc221bc121845b1106155c2db95b4836b20f436c86ef0dd2220c437824312310486173811f084204440198bc1107a198c437832517720d6c0da81d510fa0a3c424841b0dde) (q (ReplayFast.packedGroup 6 0x4c08f812b108607dc23f412b8256004c0808751023e12bc35f854f0cf20d6c3dc8173031e0c14abe801d004a3ebc9924305860a0f9caef4361939e271c3ee89a886b704ac00981010ea21afc33c854f023e145c0c781738f7255341ed95de8277010c9ea412b827604ac00984af096e05cc2e8851882e7145c08f8101031e1d4c29a83e107b6131209dc013027618dc095843702e61d4c21d854901ea10e408e85810ad204ec1ff8013023e210c1ad801d095e07b40b9812b002604ec08f884308be10dc3a9843b0a92036434c80b7004a12dc347890912f50d6e336835b08fa57a209dc1f703e2047422f83ff025605cc3a98013087a10dc018801d08763f742a480f5023e11fc02587310f2204ec4c183610d1e28ec484808906ba2a8411d8a0b15921a6411795ba86c312bc00e866d0aae55fc38486c303d602dc4a380de8277047c23f80f506c21f6c4b9898d12424b2c09d866d0aae2ddc7878a90827726344958a8b027628aa1b0c11f08fe03d44c58af706c22634179892112562a2c2038a430277022409d44079316012c3368ba90aae55fc5548709080e3c9c504840f16b1155e00e802f0482155a23fc47f1769117e009845f0c3218de0c7811e8c3307c409581730ea610ec21b854902e60074012809d04da56ec017855783d6045222fc08307fe04ac0b98753023a004c21b843b004a15242b4858101ea216430c866d023e07dc1adc63706b62ef44c18b6717420f64094845b0bfa04fc41592cb2552192c3de855686b71cdc1ad87dd0eea2dbc22f898a8c6f2c5c581896702520d844f1898c8c33004c2e8c1f70b7b210c08f43ff80262e4c1ff811e88bf24ac0948a8b027d0ffe5cd87dd0fb62c2c0fb8b72878b0ffc5c383c514110ffe1ff89f30b7a27ba1ffc5c10b8e2d6a1facb9b16be171c4fb43dd88822d020b9c013020104ae08e801303ba1aec0958553023e1f6c0fb816282571f7408f4013802604ac0b943b9976e4f9a009c0130256059a1d5c3ab08f211dc82943aba09211f48ff413982b61a4a095c13900261da426084af086e10ec3c5821102560eac3a9950d0f6a197c2a443ab8272004c192c3d1023904ae0958421002606361bf811e82571da43c58211002606340958ac4842310f421d8636825704e4009811d025611741e8412b86aa1cec391833b06621e2c09c80130ed2047426084af023e04ac21783df0c321b441ee946d14d504e6009876902721e2c10583f506620cec0c68ac506aa0844589842f03e20f841ca897f1a6a270a108c13900261084105833b0f16047c18e81d58bea0dfa095c33b0f1610dc21d837f063a493c2e885b713ca2c0c095877505b224844958aff25522a2c2ab85490b0211e407a813f12cd06360098bac82e707dc01941679036047a09cc03302e6004e3b484c1095e12dc02581670822030c0ea820b1772004c566836302720fd42178af30efe077c0f58395169e28140c689ca802707c4061804b0416261c21e843b0e7652ac49192d1002628e43ab8b5324a20e541d340138602004c0618a73077222749798a3e83ab059c06181f10026047426084af03aa1b54539898717722e5c4c6844112462d4c9688243159a084493081eb1395090e00980c314e61044257801d06c64c0c3ad842f016e51b418a972483ab059c0f8801300960474469845d0e661d5435d8379064a075422086b30d3e2994a55836102060e7c55141d5956a2d1c52d8211073e287a0b3c04b023a059c28b80332952234c22e820b249e1ccc09e86bb0aa60d6c0ea8b4715120b8452d86c30e121b643748b4904863d020eac11d03aa110434f8d7703e61aca0eac75507fe110455a83ab075a075452d43ff8d3e0eac1d68a6503ab0c140ea432595b6110457241d5936211044dd41678096059c105803282cf059c08e804b161611040ea8afe82cf012c08e811f064a234c22e875102ce11045a187e716a1082e3a888d283ab1174019411d9666012c0ea811d04160ffc22f803287ff04740ea8afb164e0ffc59b420b95f62c9c59f87df023d075608e81d5041607c4599804b11a61d4c3a4859a8417075408e8b27087a00c421d8b3f1666012c08f87db166e1d9c341836f0cea1d2433487310f22082c1ed8a03181d082e56c8b2b144212bc018801d156608c4107820b07c20f7c7938a57016e51b2105cb2f167e00c400e8025005e07ac9ec89ab150a55fc1d086db230d07560618b3a823b2ccc08e81d5166e145c08f80c316761b4c10586c30e121a3c37486c48417288452b82df150a242434741d59442145c2f486750ae607545958b230e8614740fb8afb01862cec10586c305ca295a105c0c316761d9c025843d08761d24398879115b20bcc3bf867516561c2436c86690415047608e8683166d047628b80c316761b4c59586c10e6e030c59d811f04b20474025835b0fba1dd459f8921124652a446992cb25a22a143aa82431566246491f86d914ae1b0c38446d380961d4408f88d30d8b2cfc3ee86c183ee2bea35dcb51166e11045c946b392d611044bb469f8ea21d5455f469987ca280a32fca7f01b1190e22d90428c6f0be430fc7550e61181e1d58a4e8ba71d9cb3a45558f16596a1ffc7e7023d0fe61ff83f915ed153e21e84370d7e190a1bfc37f1625044e568811316ad14d638387b88a432c0c2de8b1e8807) (ReplayFast.packedGroup 6 0x48c56b8a1281b304bc043809903da075406c802f0b1600742be811710be16f206cc02f0b1600742be811710be1d5425f80310b1219dc08f836104ea1a1406c822f06460f3c0bd81e1027a08343ee898315de29bc1058b92841b2bdc4c58a771736082e0af80ff041a44920eac099005e07b4097858b003a15f408b885f010e2c7c4b38aff0b120f642b88b030252217c58b82d90b8e07844f240d9948628ec3ee8a1c813307b4097858b010e07dc06c80990f2215f44d889a31352252c3a381d5074e4b444918589138e0d84a194099825e15f404c80d90f221dfc0fb80870b12047c13a820b03c204f2105c20b162e2ac456a89670e720e841c1897d074d082e1058c1f04221f745688d77131508465648aef0e8e0c244be8382827b28044f287dd1411036609e812f003a00bc10980d90096162c08a857d042202647a381e10ae9084602589c281b3084c0fb8087025e046c08f83611086058c2c5857d01b21a1433b809904221b0c9928257140508461f5821084eb2d5c5a887dd15fd0846018801d046208440b2912a8427047c04382fb023607dc4218361027a04bc257801d082a084c05b827508260e3c1578f270f5e07cc26280d901323d62157c4af003a02dc07e812e84eb0bec08d8025096e03241c9839101be0d1404d8f272bbe51b41cc8a5284271bf436187090cd655fa09ec4bf005e07840bb411b8ece1d245b44087825e021c08d87b9094204f2108c51115aa181c556413d895e007499281a1016d03f62509324810f046c3b4878b042204bc018801d027a1a1433586770d0208c41578213097e02d41ca878b0ed252a410887bb0f3e09d407e89a3137626a4043899481fb1e7c3dd87690f160844025845d072a52a45b4873304ea0b6c50986d906b603f42058a3b2596492450b40fd81fa0d441db887725a24b2c49189190eea2e4a1adcab1142a0b8c53d42db956a2bfc5a38087144909d654c8a3305c62c3a109c3e9275d082e0ea89a307362ab20eac3ad072e269209ec11b0f1604f40c6c7490f6104f609784a10236048c06f80b32a9a046c09180df023e1da43c58211095e0dfc2fa948f0f621ee41a083330ea20e54abe8271175a2b1416d8a1e823704bc26084af027a19cc04d867f0d0a1a1c368820b0426046c2c5835a82371da408f878b1e4e08440c6811b06660dac0ea948e82371da41ae82a904ce00bc00e811b097e037c13a89370a350d7626084b704e24df446c4275897e00bc1038267126e295484c8991129618bc4d1421385020964358843906620cf404a8fa31dde09c415480971e29082e097813d0d0a1304257867f0da20a0404d86b108ea14bc22e94ed06620cf404a8f15055209c209ec12f0426128409785850d62117404a84391f461da43c5821104ea04f421e843b0ea628e4777820b0b064e8c13081651e2a286450a8955147602cc1a98c0104a9084e09784bf096e084c2c785790b160d6c3808993118e177a1adc11f03e20dfa105c6b104161b2404a8eef04c2253a109c6b10ed21e2c108801d005e046c109835b04161b2404a8f510506296c525810312b10d6e10987690f1608440b286c305b721045c7418d8d860fa40f681eb0aaa0632109c02f0ed21e2c108801d023609d435887bb025e11d43cf813d1e4e047c0b191a1225e10e402391812332409c21284db00ce141c6459567118a22fc461826311be22bc40587eb0fda52fc04685eb2ce10776017801d023610e48978099233254b48464163894204ba09ec0951ee104be1e88013023a10e41dc812f0bea16342bf81e10ae60d6c0b18675027a07741fa85c707b9058e21c811d002615fc2fa835b2aee130425b83250cca19f437a8bb512fe28dc3de808920b904be01780130e921d9c16d8b690f2210e408e83b9042655dc3bf801d07ce0d6c09781cd03e2077c1e2856d022e217c430412f823a10e41ad95770426004c34186750cd204bc0ef83c50ada04f40ee85c102c504be09781f90af60f12097c1d9025e0ffc4b98b5b15c22ddc5158b8701120d743b28129164a0bcc202823d25890ffe21c85eb080614843ef898b16de2ea4044864287cf004c08e84bf096e2ebc2f1856d03be073433a812a8773004c00e802502ae0274341867d0772004c2bf83248773004c00e802502ae027434187490ece0b6c5b487910efe084c136811f039a077cadd886085b7004c08e8439077203440ab804b067a0cec260801d004a12dc04e86710dea0b6cb5d8a9c87a3004c0888749023a130425b843911a60cec19e804b07724a7c06884630ce22732109c01302221d2408e801d004a10e40f581e503da047c109867d0cea02740e683b911a5084e08f81ed03a607940f5801302221d2408e84bf003a009425b8439042602741dc88d30bc60d6c1e2856d0257058c09585528427047c0098749023a12fc25b8683039a234c19d948f0bbe15b41e84111806612fc01781eb03be05dc0fb81f100261d9c08e843d086e10ec01284b70872030c08089cb17062814208811105f21d3c51c8af302be084c2b6853916d6177c2df835a8427030c4e584af003a00bc08b82130c9904464e58013087a007421d802f022a2b34417811116a628e498f8af28223004c08e87490e9604421adc35b08ee11f4823435b88b247f2182c437003a10ec0178587097904ae3ef81dc8027)))) (q (q (ReplayFast.packedGroup 6 0xd8627d94e916010d7e23d821086bb00c440588c3125d0d6e15f943c86b3140c09196b7222d0d4600c945a868713ec1578308866b194c7b34325a35e05bc8734323a8e2142a185c3c902ed0c2627d94e7250609da182c8db0a110bde84692771fd504e635384fb1172515c37c87c70f96194c31187310eee04e217ad57105d5004e009840085b7004c712424d80260932098c01302610b6600992888577004c93d42b980262aba157c0130f19087e009821e84ef004c2644275a6c21f243ce40bb853202ea134c49b27790626432896d16623c24a1c94c10576062212bc2930e2909561539534831f136c0c7424fa47608ec40e4243aa2e0906460823b9fc22194680421780de1192089c06d0225084e4ab939e801f0af4007416f89c205ba108d23b28ea545a0b8c5eb1e022c54284400f86f6168c0d693dd103a20e4432800f02e1083614286a105920eec3fd928b10ca2084444886b1216510493f93dd0b4e0bacaca86e3035656a42128940802300442538855042d073626d84770399082e14281dd918222fc432925d298d075626d81cdaa0208fa0d7c4db08ee0124aea400f801e09da0b7d23b28ea05ba0d1c90b2755063eb00886902dd060e15f86972a2e09a4460896d10ca2e9cb124173adbe406a0b5c7a52b4224ba0b3c76b238105960c18dd282c7136c23d8435125e3c8caea8c8b2ace230445f88c30bfa184448e9341115e202c47a88f90a3e52fc1de890d11ae04a4b43415facfe20aa0a1c47b006e594209fc4252c3904f64978f23118222fc4b68865115e0a2434d8b3124da4d04a4194bf0f061cf42fe933a825f164c34085948257019c26d847b086a24bcab395d511820964305947882435754b078c8a823f09746fb411d845e5bc4127868a8237136c23d83292baa322c79188bf11861d0c2fe823d115e202c30d92410e1e0ef447581290861044e1668efb26650446269805709324fdc450879527f1043e329901a82030afc13082830e5d03f63198f4281b35a7c9d282e88187033485a40b785ea0bdc3f840b5814616cc5d940b18eae44e204cc69716d9021e47295d08067004c7f496c7063900c623d9274805f0f8c093402b818e04ca012c697001a1ada009c02b004a004c019401d876a14da009c0c3013200bc0128013177200742c18025095e12dc28c8110803b0094017874d06de1d9c04c84bf096e012c5b481010b060ff43cb80b5022252340f5824307e5004e012802f0a5e1dbc00980870a2a1a142c28a3f130e19dc5cb81431242248c49592cb25a22a2c3358ba5047a553c48e84e5003a043c2b580f506ae2daa00ec025147e2e5c39b835f0ede004c23a8031003a2b34118820f0616011c64591a0810f1dbc0438099805e15fc2be8012805f07dc0174087804a059a017c02f004a02c40b3402f804a02640618b53097e10f421d802f130a07c40f581df010e261c4e58177140a03fc893877702be0ae2058c099004a12fc05a80c3016219d434081208163030c01284c1095e004c342866b0cee1b5450986ef147e2a9416f8a72813300940804087803a00bc41d4025810e009424f8012804b009405886750d06021c24f811d0e920264257801d0a6a55340b983e107b602dc182946d034502c6043849f095e12dc95b40258e92026454380fd0132021c08f8025039a144c2c6857f0ae6047419286650cfa224c10380d916261d841fc8aeb12fe2d8c5ce8a3705e602c206ccb1f15ee2dbc4c58a4317520fe41798765016302241ac8129047a286ca5b4025823e02c407e8099010e12bc00e80250a2a145c3418675023a036429785870ada20bc04e80f502362c7c5cd898b148605ac3fe81130d320c5405b946d14ed046e25f84b70bba1d8408d8ae1160e2d6c4b98a2b05e610140448359025204fc41592cd047608f4548890916ed046e21c87df143a259c58185210112411c334845b161d0366095811c81631ee404cc0870bf2021c25b8a22810f04bc04380990162036408f40fd85f61e4408d40b183d60264043812f095e007405880b701fa15dc09e86c308fe047a09ec12f016203f42bc801d095e02dc04c813d010e026407e812f0aee077c31b413daa9a07e207ec12f0132021c09e80fd078904f60b1813d013212fc04384b70bba04bc05884750f3e12bc00e80b70502033406b843920b200f49159205222a5a3c0d74163813212fc04384b70bba02c406680d7095e007405b812f08ea1b0c1548163078a41648d58a63222904f604c84bf010e12dc2ee80b1019a035c257801d016e04bc23a813d0d860aa40b183c520a2443c53191a282c7077c0e6811e827b486405880d7209e02c4257812f08ea2b8c3dc957d234102c604c8087025e047c05881f10b1e063a058c11f0132021c09784bf0062007425b802f01fa178c0bb81f9016211fc343867b0b0615dc08b83c510be08c48d5825502ca0f7c84c40b1825e058c04c8087016203f40fc8475006200743428677264a037c3618947045e0904262816503ba468207ec11f03be03660e68681031d02c604c8087023e12fc25b8749031e077c2f18099010e047c3a4818f0ea604bc21d84390b2a159c19b8343085e1ebc07e4099813204bc2c480d907ca15f42c5801d005e02c44a98f1e8163047c04c812f0b1203640588087098212dc19a833306c6210c33b86c30cd6) (ReplayFast.packedGroup 6 0x522440b89fb10e60f7424c815701a2204c413880f0ff6014414f8435222a446c0fe92ad2bd6530448187e50c160ddc87982ed2aae558419682590a5e434c86d809d01ee038c02f92fe87bb0344b2743cf81a2439a072c3c92912205c40784db008206041db8435079e3b543fd89fb053e3bdc82c869b03fa4ab4af595f12982221c39e87850c16183c15b83772ac24f04236900d00be03dc072938c879f0edc7fe43c9a04e0ede26d847b006e04a2192c16306490e9e157845126c2006c19a435d80624302192c031064a0d7410183a181a241ca192c0312119058e1d0816300da02e426d8325231a564c407925d0ca20302192c3252726136c31091ac809b150c02643a182c600c484f908d272636fc860423789f61274028806d02ae17d4a24821109621f1cb7f85dd034e07040e382370a9617eca22877d103e166c459844907371fbc234438f82b60d421acc4b10b564bb45cf4325928a564a16fd36116e10a5601b847b09b655944978847117e0b7ca6c4211a6c23f7a101c0311fd5058e2818031027b02e406f412b89b61882094c29f108d03865b08820808f0e9c88b403181ae011c018812b0252081c0c980cd27c6445c82d936d052a47aa023c12901ae11d459a835e80631ac42818203024610fc095803109b6064cb1e90d3008e141c64588c31016035c09e80e102c6019ca8380ff05ae1c2415f8cac84070334094963d26da43e2094c12908f611dc108812908f60c9406b8202864b035c094847b08ea228430584db019a3ff4036897883ab1f2c37d4129819a0754094835d03aa0f22101d38b20b5060e32986ad0c1104ae06b812a82d74e4c8d6412b825605ac80b835d26da455a0b5c203025605ac0c1808d8072019c34d84db086a24bca508289118222fc4618f232612168c2d385a512da22bc05b880b0ec617f459894bf011a1cf49384183ac7a03347fe416b806240341ae912f030644dc14e869b02d64532101c12b04064e2c8bc42038256080c071832520b600e4286936d23590c969c5812a840700c40ea80cd21a504ae09580cd03aa43e20c1c1a1040505be0d08e5282570c940b786b1087e140c095963d079d04ae358850302460154018963d21a6011c07180d701c2058c0958281054a060c879432582de1ac428181232c7a0d64873416f871e081c281832502de048c14a911682df0e3c192839b019a0e8486d816f2a8a45ea1d0c2a9007a0154071812a873700c48a480cd076e55148a5438f864a00f41c792ef22ad0e3e19283a107360e3c1e4c0cd21cd0e861cd83a102360e3e071803d00ce10d4a17838e8743038c01e82130a0a06b4a9f80ff2e390e6e01e803125de44ba1c7c8c10651084e0368212864b03340e68128852b00f471f823f2a7e111440f925d0e86202c45988bf023e538a0d7c299052a4732070c50302463ff4b1e905a8063035c018832508ee11ec1cd847527d60d7a018c3c901c2551401883a101ea0f7477b8ef3204e08fc1c78049103a207c35186a5035e229c45986170886234466b43dd87920384380954500620ca4029819d12ea05441ee43d9a5d204621e4c031064a038436c812120b50e6ea26903c80630e84192839b079200c49fe82108063038419283d9100e55141cd93fd006246321ecc053151e1c0435380b924ba22bc93294c9056e1944322863108aa5af437b878b26b90f26192839b27fa47aa1d0c3a1019a51341ec43a18792033419280e1033a014c88b8ffd074255144ba803d1012439c140884f114e09840fe953f2b3e08542978d8e87bb2304453953f2d0614bcb6943c9819a136c283832501c2230c405944d1ff243f4018954521c10eb60ee87b48743445c7fe95450062439a192c0d70649053eab1814e864b0384a2683252c7a0d7e23b847b20750c961d0813c83bb13ec1e441138b5a09da070c0d703ba044c070905a83bb044c0ee80d720b90776089944d03ba11dc108c0d7207507763588503042204a409180d1207504a606b8ffc82275134089850302520eb4a26812908f6446416291ec8253033407a8128831f0a246dd412988f6136ca8b88bf115e52fc461880b1182229c1af90f9007a110c22295cb2ace1d0c97a812904c623220c1c4570305044e35881dc81c3014c0ce80cd09aa4f8c4ba828103ba4ff40708113064a4082089c113031e3fe2192c16f1fed038621a903f200240b40fe823f08ee01240368151103a207c3fa88a701c24ca20eed38b00a606744ba93e3019a05441ee847b05020c9408090e103ba545a192c3e700620c921eec19d27c6033409083dc87cf11ec26d8809100e202c45388af118654fca5f96630a5e152c2f496d487bb019c8c990ff145a00c2090c03d1e46559c130812087b311dc23d8ff883cf4e4c15981e687a30a9ca5c43a188ee11ec1d090f8827b1b6426d843502c63e5c7c9813d2075058e358850302463cf479c8ffd007a058a1e7d0db024645921e4c5ad0d5e09da1e2cfc321810ee6839816f213d0ede0b790d2824300f423d84db2ace08f409043b5857e4d042e192aa875b048c8f643a7824647aa049c09310ca0d6c084c00502110e86065903a8737135426991ea871f0e3c11f43998ce22ae40ad4323857a3c0208dc03d0236559a047c323011d01c62b08070871f0a0c15e83fb10390e0e875812323210dfe3b1876508c1)) (q (ReplayFast.packedGroup 6 0x1f7c42d94a4809b00c404684db009a018c8dd903b06be0a6c480406380c601340468031206a0a6c38a404d8062023402681e9076e40ea0f4c20b009b00c404680e5009a05fc10181e923d640ec1af82a7006e1a549254217849a17b20f4c031011a136c89d835f007e564208fc1510eb9018e04680e5040e0a1c08f404d83d200c40468931207500c61278031009a1ac4072826d009e018c0a68217093a027431c90872bea04b20d1c315033e537a031c06302fe095c026808d01ca0a7c24e8639173e12c40d180f7030e518c40780d124ba09b40ab926906a204b4843817702f6069c1e6944521e5068e1278374831308ec0d14005853e3f84054800510ca25b459894c107520622031c257009a039404684db053e018c0558475101e3f8492e88af118214242f482c500da51140d3826d0c72555c1cd826d02ae49a42cc812d210e00bc09383d713d10b16046804d053e02ac409882709b6018c23a825701ca09b431c95570a5e0dd401f8157074e0b1493443a789b602340268063053e02ac4078fe1118203940688639173e12b423a955704da14242f488af02ae49a402f839b298a593c88a439b8a9615b41cd437581a2434a162c06f2a32569486d4257842e093e026812b0119085e1ee804d0417095c0464063853e018a0a9c53b089d01360a9804d011a0344127911682a70dd4162804d01ca09b431983d1074e11dc1dc86a1011a039415f91bb030a085c0a9926922ca43e402f90652476082ca4391e9103a552c2dc93c28773020c04680e5040e136c21a83b58d420a1c15f80ab102e203c7f08873121e1fec44388c105d2565417593ab0dc652bcaa594b70fbe16e449e8856874f023426d83a1850e36da162c0e504d20b1404a808d01ca0e840c380f7074e3e648dd826d0c660ed21d3c08d007e0e9a1dac2a71f9a0e1418643a788ee594404643a1811a176489d42c581ca09a404681e901a237d20f4c1e9011901361d382c506ea039404683a1009a0c541da404d809a599a1d0c3a100da0b141ba808d09b6452401f93b5127d079e31c826d1746079a1dac639093a09b40a6812c874f02349c883a1879e0b121bac26901c90c5e0c39390861b09b402784a102ae49a4a6a8073085a0c341ba42c5840647ac101809507ba0b1423a91ed00da02e4072808d09b608dc3288287237624fc41091ef10e63cfa162c20307ba02e40468651050e5b04a75423784da1c04b7882050c665bcc02782a7163a09548438fcd265a0c5c3d6809d0e6215ec2c3852c8407176404641cd83da399a090c19f1ad9046e3e38832811b046c36c8031011a048423d81cd058a427a0e6c031011a048423d80e51f8658f48604121811a00c409081cd213d048608d80e5040a023401884db00ba3f0c31c849908a212d425990c11e3a3c647f58237217e5c14862408d806241cc09086b10062140c091909f0242080c23d811b01ca081436c803109b6017431c84991c121144ab084b11e3a3c5c78c908126c224bc01c808d0efe0d7446288bf1e46559c84290bf11be22bc3228259037252fc347854d218a1dbc2bf85eb1d42352c7d685c70f461fa2090c20302361b640728031078a048484f40fd95f203f2101c03104050d762fa87c726c9080eb239072823700c4861811b00620e9c23b909f01ca0e8401883a708f611d41ae820304da18e4281907324760b24410890f2be616a21d3c3a12a2e22fc92e8031247641ca1d0c031074211ecb2343a18062140c091909f01a2545c45f88af09b600c40728feb297e152c31c805d074213f40e28342874300c41ae843509b63faca8b88bf115e52fc462890f11820ed485f4387832a0e1c0bc4343893217d4b508450823700c4861811b068600c41dc43439f860392163c0192a25046e01890c306860b1c08d41138d56044a08dc0e50d62081c08d80e51f8611ec01884db214213f40e285f52a2e230445f88af297e152c2ef859d27850b1e1a186b1074200f423d80e5040e00c426d892f1e46559c64595d5118a22fc78b8f1b0c8e19241318743121e22bc30d94bf11d615442a68915259a551c3e082c70dc50e860728fc3074d0df635095e686870344101432d883a5b2200bc63109a21264228801b002e2dc42a086a7066a0d0cb5e412f8a9604ba194c5eb10490c960a48fde85ef4cbc37c429594aa03a403b813281cb039414a80310652230c40582f701ca0ca445f925d047e0a5401883a0823f54147f088c11026202c40788af08ee53b43fb874309b6010c094811f06f90a56143871501c905ae14b884681cb0c940b5958f01c906d62f591f881cb03948f6832502d6563c192816b01ca06d49c99593101e497414a80d1047e448214ac0d11b7e44620dace9120b905ae8c6832501ca46bc0da816b01a20cb481384db08f656420b5c29502d6409a14ac29521cd06d60da80d1079106d68738697053e136c036923b0592585440e8821290e5b047f0896d036a21cc28480ab2c4a1e1c17595950fae1cf400e43a78062427a0b1d35b0e1d03960b1832501ca0e9c1eec0d121f10e9e8c68e91207503960b1832501ca0e9c1e7d39301a2445a1d3c163064a039404a8499079e3a4482d8ef9074e3ff21e7c499235a3ddc87383a78d4e1c045b884d10c625af405084ff074d0cb601b803f20564dbc80240e581ca0f3c26d80410302) (q (ReplayFast.packedGroup 6 0x3a120f4c1e91b9a0cbc71e839f1cb107a621094291b99005e00b803103d247ea191c3f307e20d8c8764065850a003a00bc017006207a48cc401783d201940189045064607a400b8031220a0c948ea93eb08ea298a192c47d14c50c8e0668016852b4944ad5838c851b01ec76d857108e509460e387cb0bc1093e029819d12e9083e03f808c82d705ac6c841e98e02093c0f48017013e13549f084f70d4e4c6432c820f04a20232127c017013e13549f081e900f6083e27b8659203611cc3ca8e3a83d31c0400b84f70d4e027c26a93e10b5e581a0f1c41d291d041e14b81fd057a4de200bc1e3002e041a0f1c06527d2037a0e5cc870fca31f20b5cda10fb2368a07cc07b2759005e0328017204e005c018919901f2439c98c962b056e4634522847d24ba22fca7940f9802e00c48da401780ca005c07c81cb09ee4c6432c82b728fa416426e816b08ea557c2378ffd00be5b0c060416ba8fa416426e804102d5072e07c801703964c6415b96c31489072e00b81e301f2005c23e81cb2775078e9f4962b21f1072e02f942c81f3005c0328feb007603e4839806126321c04b1582b7213e540c23e881d103e229c40584452d52538a031c4d100c616cc9c1415f8a96172207cd3e9002d0246314932a802f0194018801701f2010482282612b260a5c40b880f1026214c454815f23aa11f42218091277214bc09a800b00be08541808103227e04640bf84ff2702067c0c882b70271057e07c80310d6202540e5815f2409072eac98fe11182072c2f5920a8397137428440178d62025403280310d4e42acac9880f1026497492d880b208a44147d584e129ca4c3c23a847d034e1c048ea96bd2802005c14a913f240a4f448b5415f8e02005a0a0c5f5064904e68e186df22d501960688064820f00c48fd40f9806242aa032c0d700c901c687a91b922c6003c8eb4065a83a0192035c87326e1019601891fb0062466401893932156475402186b1012a1c04250828d220a3eac90582972b26205c4078fb310e649742f485eb240a01940cf807102720adca7c92cf05d501967d586b1012a0a5c0218fb30bd64814127916b0bd2564c4098827101e496c92e881710e63ea40b48433010644fc07b80e301f2233c083810b25fe0194107835300d60bb4948815f028103e627d815709421c04353852f0b26166c2b08777106e382c1cc81e303a6072c0f480f90baa58ea146d0ab23aa0a34a82881710e644148e1832324150d9e26e84e1220d051602c8315033e0514a6e4071838201c21afc2a72bb90cd636582af25d1093e250824e846f128411b4309a4d257e41b342958c6213445b8849908a2006400d83350ea64d843c88f528007084c00480032711055627f86f9059e0a54a0a408b8076022a087c4b91aea1bea07dc945276103d615381a3005a3da2026c1550e6101160e3891e8063001401890b52a8a4684066910d01ae413c036800515d228b493b91de806300140188045221a00143c9936f23bd01160028031014213fc068904f00ce00147dd8fb701ea1c0435386b10db20a1c02291a1040a01348ef84792a0a025c9eb94ed101e204c12e8743115e202c92083bd2a72119c2719632809b1344b5e8b09055e151a022c03700ce00149d191df09a2016c318845108ea2602018c701000a01148a080fb23be4e4c827804d221a043c8d08031062e4722087c4e700ce00fc21a808b84c224fc516808b103d013600280fb23be1c0435396bd09a20b647e191a1014213fc1579393209e019c7ad828122823eec7db8045014a07f415683e907a61ebc18485b1009a043c3984309807e001421a916f01ee4e3a07dc005008a03ec3c9910c81f701140029141007e1ac436c843501a2413c033847927460a1c9d8809727ae53b4b44880f102609742988533026e03ec45792410fea50342ff88d4858b14c4299890c84cb01bc136804f051e052a12bc6f1282a1df4344424f857617d40de81ca84074efc1c7817c808b001402290b52a8a468406b904f04062ba48ef4203800a55148d080d70406413a07cc1dd0611022e07c808a840711e453141e989f609dc48f895b02b62dd20e5c4fb0e0212c4b7f891f0bbe256c3e3855902b6188c34686930cb65922065c17d03a605ea022c7010d4e00148a090b5221a55148d0938b008a477c065904f08f249dc1308809109e229c9e3804509aa1b4414082ab03fa58b48e44143833a4f8a070c0e1127d04ae15e82832b0903963c597290bae03942aa935d0b2903961f48c14811b582c37c4063814618ec13b404d85760c740e596c9004205d2018c6a7054e450a002c08d02860234002812b04050016072804d2d1600140468031201a00fc101905d0d2e0a7c9608a9b102e1fec0468203053e039410384db086a07a4031400581ca0134b45824f101e10d426d80e5011a00c410182571182001423a804d0d36221c2ce8639040a179477a8ef91ffa14249b0835d2269093e1018031049e023212bcfe1049f4034126c03f2581082e1539366800b269c002420381ca00c40268fc320b50016101808d04160934a31808d09b653ac00288c0849b0a4c046420b84062bd404642038062416c072808d006201341439463225240320f4c3b5075252ba031c08d053e039410384db04760afc43688c112164aac2d482e92b2a0bacaa5864904ca) (ReplayFast.packedGroup 6 0x1ac421b87010d4e13fca7380cb0056005c05082050c66515c19282d1018e07b4489810d0d960b6415785b505fe05d40778234821b005c007802b0e0213fca2b82d1122655141fe803101960c940f680c7080e18cc9968c9502f24424b8196f5215600dc44f40718056003c27f8173002e0ff401887011f86551431982a70f5a01c4a47838b065a59a4010908729620e143398b5d087a339485580f7227d01c600b8633040a0ff43588031086e1c04153800f09fe0fd401581730d4e539c147945705a218cc0a4807104d608d452a80770aba1062038c149054e0d7c7e6908704a62954207406f8056003c27f8173002e0ff401880a10e023f0caa287490cde01bc20387b5087a0abc3658de080df00ac00784ff02e619c41fe86b1006210dc38086a729ce005c14782050c66082c15383f506be12c47e6908700de0d2c1c696c880df15742968587037e04ca015c017001e1c0401584ff0d4e0ff43588031086e539c038806f065a0992038c017001e1c0412a802b24a21a9c31986cd096254d41fe86b1006210dc7e19545241601c40658fb103da470c21283a8819710e48fd40718efa10f492884ff29ce0a3c0508071043a088c34386710df22ae412b8149036e04c40aa841480e313fca73828f0efa29543bb9251040a01c42c4866f0aee163c0fc8155021a3d4c0d2407189fe539c1478a5524a2081434686f1019217b401080152a321f2418f873102a214f408b81ed1d463984b7e402b8e020ff4018802b1bd2482a015c00f09fe406c33786710e02515c16886a7002e18cc36684b12a6a09541fe86b1006210dca738fc304ca0b4427f94e7051e08143be8777069601dc03880f10aba14b42c3802a80e313fca73834b00ee028410387310f3a087c1cf82c7039205dc0c881ed03ca152421e83af2385003e06587010d4e003c27d80710c3a005caa2803107fa1ac421b863307f60704217836b06c60db4a8c926901bd070638086a709f6539c30e82050c66082c153825507ea12c4184822d296208d42b280f10382177c0fa8132801f005c380845504da003c1d6c4a12de10e7e3cc83b8871f12e4ac643598b5a0d6200ec7e500390dd627e843086cf0064201420b8c66082a1aec5ad06b902c63b680b0869f1abc1cf428d89f20a32197c4db06cd0c261b183b2852b1db42fd423789d211c2115c5d31fbd08a626e90b082970a244b2412d8bea08aa00ec7810039043e1a78c10817f1d8c114400f80e2005c3808633029608dcaa2803107fa1e7c20391d506f202fc21086a706de26149ec810f0dee19bc06f8157025a0d440f5830102f6003c8e19505102e3f8444c88c107860dd419784390a1108de35382a70f5a4ddc94d83fa829701c400b86332a8a1c04358803107fa10dc35382552a6a1b34256861d29ce48445ac88e52a32037c027814a80e301c4065cfc3002d003e203800e817f0d9c8fe84eb2205003e007909680e3005c319870108aa09b4aff80170c661a9c38086b100620ff421b8455046e02fc2aa86cd09625514136947b009e12843be815700e21f2ca6a40718efa1ddc2509251080e09b4027820502ae04b41a894d5024e032c3e480710e6214f408b817f2386003ca82880f240a45ac0049104817f005c358803107fa10dc22a823704da18cc14a87490942107418480bf0d960eb205fc295002e1ac401883fd086e115411b87490f6a1e443c786330e0209b4a3d804f2a8a128420e877d0d1a1b2c18482af09b21bcc250840702ae02741a894d500be032c20f8071034e470c05f800fa15a003c83840bfaa0a203c92e80bf22090c26136804f003e00a41848230852b005c31987010d4e1b3425684b122c2515c80d838f056e1ffcae0866f07e61e7400b86330d4e1c0436684ad08aa00c41fe80172a8a1ac421b8237080e18cc380826d28f6013c10286a70eee055c398812d06a2049c14a853d022e05fc03884072156541409cc139101d0fce27d84b12dfe15cc1f94455802e551406f408d84ce19c404641738e021a9c0b9443da3f654dc8ea410d858e0434093443b8e3e1c9c3da4411a7821bc420844398bd6481221bc0951f4510c60e29334883b013c7d0441981e204ca20ac1a5238642646648ce7073a3352209d0332772425a208c5f526c9103e2ae8132801f003c841440188160b1c20043a99d2e33641d48e5488170b1ca6f4407850a0a1c84b44058ed21e5439885290a4a165a201c52b07fd10060ba909887ff04c42b343fd8e021a9c00b863309ee19649f4808d04ce456a1fdc61d071d0fe603a848f25750e5e75b83971d710fd635394e70d9e1ebc6ca43f3871a1f2c2f342918b560a421f5c36b06bd0f9e3f9807c87bb360c3eb87e11b650f460dc8176879f3aec75c87d91d0901f603e944306950e5e3ea8eba86a70d4c8e441cd839a3a141cb8e4a85ff06e47b281750b621e3c17f861f058d0f2666f8cdd0faa336a1e2ccd919060b8c65643b9a4a256ac94e43af87720f141d78ea8878b30cc6a4862f1cf10ee67228e471a5a1f0c72043b788e615c423743b59b065bac6cf43a799fa344c68a8d10873f16b4b10439b8a8a04621ccce8b1d123af43ec8e8687131db43d34295871a539c7a9838905290e3e8b082d30df50e3620e84190df50dd68e890c5030a45f21a9d0b5030e4502197d4bd21690c9675d8eb70fba))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec485408f89f201ec2f584e90f7a231445f85cb121e22ec32292e508e612a40af40718282021c2f58029001e023c3e996db132656d406881c325f601c409fc005208901c697d84e9007a11f400295d50c165c24367828100e242aa047c141010e17ac3de8029027e03443de85eb1d76023c06680052a9609047f3408f811e552a09fc4e9007a11f409f8c8a82ab1a8415f823b1cad0506014800f02821f4cada81c325f6053600291d48283021c01485eb0f7a3aec00280cd2a962304047823b213504fe75d8eab0b1616242b881ed18a23b2475a8d0f01fe05849888356811f172c322828c810f021c0474127819a430a043c00f005217ac26e91ed019a430c021959c80e311f44df402980e2021c7de80292346003c9108127216e035c0809050824f01c4043800f2442443c40a91e0810f01c4093813f0f7a0afc0078141239210940a695b5010e3a620a6ce2327e638320a0c00f06220aac54781a101ae24cc711904f2342275413082dd1b5d049e038813f0f7a13a409381470281042e162810a828f0afc08ec6a1023a58020a0c1411e6e00a487241418282205484541418052205478a4127827e13a43de80710d62254484e90f70052049c8c5413f80e2023e007921a80e3023c88a800f0d6202540148071011e48b48f480d7027e545c23e9058827f230445f886524ba4da4b0090288273549c9b4408f811e1ef42f580710d620254014800f028204e426e85eb0a122304462886510e604fcb0090de82731354155813911fe3aec6f781f705c23a620a0c7bd09ba17ac16481390a1222fc92e9369028205c406b90348283035c813413989aa0aac54781a111fe3aec6f78e2303ee275474c82dd05ca36ba098c2610255023e03886b1012a00a40079119235e47b406b808e80e3003c0388131245a445440a90be826304c403886b1012a00a409c84dd0bd60c12098c6b1012a00a487386b1012a00a4038813909ba17ac1648509118a243c0984139801e46bc00791192186012602485eb1f8d023e82e85eb08fa018404740718d620254014800f00e2556428488c11fc204e48509593231d04e6038800f23da556428488c5121e003c44781318d424b92093c6a1059a4f2408ed56b0dc5039627681fd0d420b3414586268063364ca1b8dae8053003c01889930052027c26a93e305520c440f5819303a60b5c950841f01ca18cc9bb82af16ba1ed411694b1028e099c09880f1a43a03b6002920a81cb00a4188803127c61354007872103d60aa4aa4899300e61d9c3a4863327a500a606f8029009e003c3198155050209b49c98139000a0fe4078409b97ba31b4675862f198501ce19280730fce1f7c7644073864a3a643ed8e948053037c01880e503ee07ac0f8802900e6026c136800f132601cc53c8073009e003cb1f8501024e102c19a811c813707c40f581f70f5e1eb418a80f50596068c08c863f0c56026c07680b115a501ce07e807281cb037c02780310052053407280730281049e36382af262d01ce3a487b50e4e013c007863304da11942508ed300e656e2072c19f054e1eb407280f48053037c0a080df009e00c400787490c6609b40aa82a70d7a1b2c09387b504621e3c014827707f214020aac26d094210720a0c26d07590476319811c8273479c85e9229102a444a098c48d071201f208bc55b08d504360ca817881cb0c54b3494df023259341c98527068a18f2065d5e301ee452a038c5eb23d100c67e19535001e0aa414080cb00e200c447393f305ae07dc0ef80e5002e0afc7108e171c461f0c69440e5800a10e428488c101ca4752065d53505520a0412a800f00e2032c018c03101e342cc88592151fda4772065c0cb11ce0b5c21280f1002e0afc7064017a402005c8f240f1884a0b5c00284390a123834460888f01cb3f84a8290aa8197472400291b9212e471c7f690f080e354d415486330026037c248804f04da52ecb784031800a42f4889879323cd005e85d87932221004e2569540801f043435383fd0d6200c421b802b001e02843808017040a03c436584ff29ce01c4009935d05760b6419a80cb2a8a101c14786330bea05240a080e52036515c33982b72a2a4264855813901550436007802b0d4e1c04065801709fe0ff43588031086e539c31986cd0962071414784ff040a17d41ae806f12b61cc43bc834b046a0c4ca8c841081e3003c015801707fa1ac4018843700e21a9c38080cb09fe539c3199535265a071427f85f506ba256c97482350459032e27f82d103a901c600b820b096218cc10283fd0d6200c421b8701054e003c27f83f5005601be2ac837480571c04353800f09fe00ac30e8017040a0ff405094e70c6601bc217833706d60d8c1b6836f2a3208b449d93a900e20de439086cb0ace0b6415785b526ba0bfc0f7859480e301bc38086a7001e13fc015861d002e0ff4018842f06c618cc1b582c70d9a12c4038929d06de0db4aa2920b03d607dc0ef8401074d01c60f583d080df0ff43588031086e005c319802b001e1c0435384ff0c3a0814a73828f054e09541f583f507b60d2c52a94b101e20524207402b801e0344015800f002e0ff401887011f865514319806f00e2101c390843d2416032c086878b291e49440f192e9065a5464010805f2962096420986cb05b216d40ba81ed039904361fe8031001e) (ReplayFast.packedGroup 6 0x3440ab81730082014400282ab03ab0c24145417381a2443411e94350491010606b8041211a010404380d102ae05cc015829903aa1214a1a825904d241cc85f85eb0a12231443982e905920a82134c4e109ba41d20eac041051605ca020c08701a2055c0b9802b053e00140ea804104d201d4242943505764d2c2a182dd095a278433383b6857746ac897803f1e4109a60029198808303440ab80411e4209a4242943504b22bf488a4269800a034418441d5860a1e948c0804104d105ce04380d1216a44347dc8fb52342564c40b880f10e6243c92e817324364ce411e408781ae021a04ec509118a21cc12b408783aa021c0278157013a0aac0e1408783aa027401580872146464400291d9286a0aec8f8408783aa02740158123000a021c83b90af09c250d424790c7283a17ac1a290cc810f0754091809d005612840e19435283a021c1c1911d05771374111c5eb1f35021ea1a84e1043e3e6c28491b3010e46da10fc5eb2455075611181d5213d021e164808683ab027400282230056055c0ea821f009e0aac19a421f843e50d40688328843f001419a41d582ae02e427081d5009e0aac15d41d58942075405c8303286a507410f91930bd63f5219ac0d121e90ca687090fb00823c82181c4e101720aee00282ba8447088c04e802b02ae0c0c03a941d24d250d4091833520da070483c82990c2a0ca21a2c2c9066f021c2844335a11a430c78b81be8607088c145809c844700ac04e80431e42048c0ab84a1060601d4a1a941d24d2088c9164303813a001409191050606027218fc5eb0a110c1615a87b91bd909a68e190f3286a5bf47d9409d81ae0274886812323bd027690c809d286a02e4124c249242d027605c823c8057035c90e802b060a003c18c8051000a03440ab943504d2126c859910b242a02748cf431981a250d4002800f242a42cc8ee88152215027616495932522203c12c925d013a017c93f4313885a10ac1a5430986064412182d21d000a00acb2f921d0056001406894352166442c181c4e10c41005e007801685ff48949008713222108f690c91fb221a139c11e42f586320e6a170c005241100ae06b802a84bf01044fa425389c2447a078c2c909da1a84143823b14922074129402b803a4e4c078801d218a01d40ab926900564874068845723de06c60b49235245e10cc8d884df2b260b847cd8817101e097c12d890f24ba3f4488d927f28820b2403481b10b76170444588870dca23ec34e42e1ab7a446a0c2d1bb030a459216fc6e50dc6221430088f70c9d0b76240819f2846016c0a88543159e12b4229859b0042199423742d988ea191476d42d192160df2165c873121e49740b942bb8c4243d215cd0f52372458c151d529101e0a8a155c26d1da50a3630a88ab288d020619f833d01020ae2005c97911fa002cb044265ad2e2c6200ec01d2465094e000927e804b0eac531401d803a47bc091921d004a035c88d967d20bd07362cd85990a460ffa012c253004a03b20b0c161247500961558253003a0a340918265039a5c6c78b907328da0094150d41d218507360e682aa84cb0a3409182ab04a648bc26e829f0086211c23a81cd283a48d415082648557094c917828d02460aac7f5967d20e50aae26e829f00862efc89a8180851b00748f74253a45e094c00e812323cd070e0029206810b0f840ba401da466007406b921d003a02149b68005208a466424c803b04c2070c450408585560a3400e921d245e120ca9788a10c6a182c269809f09ba07d493688fd13f649744628507057602147fe945f20b902160428261127e439a15dd26d120e21d414482e902960afc88c42ab819a0072146d359003908a60c088c1000e4d0200ed22f243a08a400e428b800a42aa114c2292189099687381d5235d08a611480d1000a137431091048453034424d941d246a075488d401d803a43120e1c60b28e5007690e80052416099490e922f09ba007481791351f35007601b9307101e22ec40b887313f612048d88fd31f9e098494880e7056e007488d81d51cb648d200ec4dd03023f3c14f8dc727d213e403d951d01f24bec322865d246a4e042a5917d034e070caed94cf230608a42d185cf069a184c00e89c084cb431490e922f000a482c82f84dd260e205c48782650c42446a132c2f1095a38247e78fd31b8e4fa403d86450cba48d47ae85a92d0a0adc135919c829f4c8c0a74257850e5602129d10d049313ac11e40bb857a02ea11ed0b50c42443211bc6f9071a4932118c4eb0c4108b601683668447088c0ea90e884470a8410fd0fb03aa47ca10ec06112f107d629d82f10906196427b824504de1fcc2b6830304e20cc45d9972d071d07be2b6868883ab092412c82c9053e3b74305868d0c8a16a448589111fc2208c95141cd809e09b41fc41c1a142048c83a41bf853218540124179859216a20bbd5fd1b8d05ce14f8697059213b476e824924fe2de491d94412b2a1b8411e955100d210249b941619046125a0afc6a90d560b7a061c2bf050e08ec59e408f807a11f4aea4087918a22fc48788bb046d01c627c807b0f7a13742f588bf011e172c45d82b70c8a4bec2e68472805301c490b80710052033485f8071001e47a402182872762205c7f08873121e230491684df0d420afc17a954a80e301c404380c30051021e0aa80868283)) (q (ReplayFast.packedGroup 6 0x202c07982a51ebd03ce460896d009e2cc2072c0690a06048c002800d2cc24462023c0690a06011a047c7090039003608e80f300d2140c09180e5011e1b6477981bf204e003481a82a505ae1c246e0400d9de60a74006941920bd049ea99934700be191493f942502f104760348503024603947fe40f381ca01a482d40e5811e01a428181231db2011c0028ed9220a5ad423e8ed90db2439c24680e521e60a9416b82bf031d039623e951711823b644b6829d2c45011e21f8046811f01a4281932480d30014047904500d2140c007808f20b901a609380f301ca023c26f9059062203348138ffd059201a482f40e5811e40d4093905909be03cc21980cd1ffa0b24072900d29ae405c0c993e3204e05c482f40e59ffa0b2412781430502409c64680e50b8a0472096c4752d35049e079816901e6023c06692b309be10cc7798ef71ffa40d4106901681e7140c007808f01e6417204ec425013903ce0478feb011e03cc89a82412a9503ce02184df048611d4b149346811f03cc0478005019a049c76c9104824f023c15540f3811e09b4145408f84da140c007827d01e6023c093816f00aa0a0c8d741278a06003c861408f81e6023c1368ed920e605bc02a810121cd03ce047827d0a06003c11e8ed9050a43ca047c26d0a06003c093817700f613e4050803d08fa1ac421984df2a2e023c64588c1118a1d0c432890f025a2a3c26a8295040e01540cd82bf0d424eac25586450b3a147c239827701e6131c0fd827f05e609d214ac74308660a5429881011ee60afc13a4295820244ba096c26d08fa137ca8b88c5121e04b485f8071218905de13e8503001e05dc14291ce82ef137c23e9517118a243c0bb427d852a140c007827d047b446411e847d1e690a5613e826d0a06003c093427d807a11f4358843309be545c0478c8b1182231448788652c021d0c350827d0a3e12aa13ec865057e09f413a426d852a09b4155c0050a06003c90442a1848e17b214ac29504da0a1c01e847d0a06003c8129118852b50ac281800f14ea3b0213ac2752a8e12ac37186e10f0e17f49bd42758ec21d8c372426d88fa090a12dc4e109ba3ffa129c5eb20d5055e02f815680a313d40289222847b138426f91188447001482440b58d4202d203fc05709a613dc240807d11421fcc03f403b807600e489842038572475a0f3ca6d2155075626f9236838f07a48e641c3902e3f8448788c10b520b64a8b41b18906589a0b9d255163105b602e83b10c5a15ac2284169a86205ba0adcc071bc202246b341578a96497445d80c10b920adcb064153800a412a05ac2cd25c901fe3168641016901f62408152803f120c27a891b0abe17d43f9807f003e071cb29807c803f13d42fa891b0abe4bc400a801f13ce5b2a043c259234d014624687f2809317d4978401782e6035c00b816c805700141849206802f05cc00b800500564e4c06b80d103aa070a00bc17323f60124015849d02d2014400b804b02ae17d47ee808704da49a431c830d004610ac0e3947f13d1021e068910d00564e4c02480d102e601b42738087101e4974457923b24ca511415b81a705fe005c025802b093a055c2fa8fdd06b24e4c02884fb008a5a0499885df12b61f1c2ac829502b60844976877d2e290126015849d272605a400b804b02ae012413692690c72503cb7990872a322e7c18683e5079a12c42598709040a09d2024c0d702e603440d8828b065e01220d8c0d7216a03440b9910d010e203c92e823f23f5069698e880f2b3105a6068816882e700ac028801707f219b433c8adf095a52720b4c02b00a2005c24d816907f219b433c8adf095a4a9a0b4c16901ae05b614580d7216905a60159393002e1c240b98005238600ac9c980a503ce00ac9c980170f7205a40b98005050e02940b682b5038644fc024920b030e5bec025849b02ae17d47ee8359008a13ec0b481a503a6178c928820282e700ac0529393047905a624d81572ac219e433a835106d207b4565407589ba094a034c7bd023900ae06b802a809f240c879402b81a200aa024c0052416466421c8f9a805700ac84f90f9009203c48f6404982e600ac87c84e1213e003c31091ea805705cc002802b215641cc2709435091e42fc02490c3059243142f5833680930014a0e90aa805705cc00282dd00564464882911b09be01d40ab943524d2088a015c2dd02e60014015804f04da0fe4150402b82e60aac16e800503620b2ca1a816900925c4416484e100860014a828fb3102e203c2f58873121e49747e291ab00560bacaca927f04b6108c3ef806905bd01269168049235d0aae15582dd808605cc002800f283a44144e292068597001415041b1801e05cc18c81b085770a7c02080a885571c2400b4223a22a088c87342a1902a4822134cb4b239a0a7c84b424985125c2a0b9c0d723be03440b941478f7a051a0b9d0b502e6003c90d8815221905ce00b8709283a08f2020c8170596203a00bc01727260102015d2912355005e00b8041005650d4014409d853600fc0c3928c802f01049c98016810f564c8d0401781ae005c00280d1220a005c0028041001e42ac00280f12411005e068910d01ae42d402080d701e2034400b4041805605cc04382490082035c86080d1222e01441fc8259286a087c270809c849305cc02081c282e74864020c0d7010e) (q (ReplayFast.packedGroup 6 0x3b426e8509117e018c873911b04c20ed2076c03b23564454072c29916a901d624188a10c164d64066808f00ea0394080803b043a439a072c08f019a120c03a88a10c1600ec10e9118811f00ac04780e500d2120ca3e942b0076430c093907281cb023ca3e808f01ca4d64076848d0076003487c812723d90396047947d01da03c4047800d00761234a99805f01ca049c08090e081cb003487f80e5232503c602b808f0906134c22880ed05ae4d1c00f86630cce5aecb598d7081db50ac047c08f000a00ac8554095a4da2cc439e835b012a4eaa047c00d000a023c8ea409583fe03c2047d36d011e001404a9208811f00ac145808f001a00148ea809f000a015c0408fab2da103962708130811f00ac00280cd215501f6704820526c100ae052807d0076023c358802a80fb01f4052808f006e0014076803b1e42481203ec00d00760a7c01b80a9102e243c4fd80a500d2001424c80e5040e017431c8451096217d49b287bb01e61a5c8c194cf00fa137c36e873d058603c2079c0a5011e0b84052806901ca017424c863908a212c42f285410a76023c00282051f820d747d3873081cb0294034808f01ca0b841ae81c50bea3b4400280f3056e4f0400a80791f4e4fdc08e84b1008a052208ec023002a1264b4082110c4a4c12079c00508964662072c03b001a4c1c7f088c1102e243c14f80690d62140c26f869710ba05ccaa584750c1617a403e82b70db213f40e293c1002a114422983432dfe15b43dd86dd0c8a1c24344407d889601f2047c50301be023c0728069007600dc53686b10a061c2400e8f212459039695c8069801a0534006803b00d2039483780f321425c1485340f3ac7a11d4a3e81272149039601d800d006e01a407989c501c903ce079947d025103ce983880f24ba4da487c407d853e05cc983881713f6533c39e890f10e600142d482e904ba03c2034c00d00d201f49f490a480fb00ec006829f006e01a4a1580f300fa2402079d3e92ab101a601d800d01721ac4281808f00d2070403890a681e33d2caa74069801a023c05c8068811f00ec34b84df0db21ac42818037260e0a7c42e81811536205c0e18475121e0adc76d8a830c8a1b743eb808e81cb43ec790910080fb11d4aaf91f31e4247e2038c4df00e20c7a01dc03b00fa088c002807d0076003481c938b0a06003c03e803b2096003481c89ff1fce039481193bd08ea0e82072c07d00763f9c281800f2b1e412a03ec0050076481c03e8fc30a06003c002803b241200ec00280958202466203ec03b001a0532031d72d01e500ee031803b20b5018e03e806300760254a4c800d0a06003c7fc8fe5019703c481f40958076018c04a8ffd1fd6409c89a8fd4812b06c404a40b38a12552c2709000812b003481d4063812a00ec006903d00c6134c1788095007640ac006803b012a40f42418a6d1db637e4833409580c601f6a37800d007640ea031c07b007602540068063207a3fbc023889b20cd018e031949900c6134427c8f870142120c76f8631171a3b6ca8e801b2d9a15b432e92b926c615042b785690ac603949e286d5080a44d415683130732417a031c503001e00347f2903f008f0504095403b808e018c26982f1008e018c02b84d3013e032c01d809509062284a9786250c6a5a9403e811d09ee091413787f30ade15a4058972d17660abc088879b0ffe0b4c199840d21da07e405981a1038d04760659231020246b2065c04728de018e28180df00770334023807b1136011c2418edb0cba547408e806300f613e47c380950a0600eca0785631eba15a4065826b046a19b452a801d0192087cada840d0649032e023803b0906503c27c807b1eba18e40318503282d00ee02384831db61974031811d00f613e4281946d056200ec9be866d05aa0074aae821f1bcd00ee031811d03aa011c2418edb0c8a51b415880cb007604b413085030e12359a096d09128ca46da065d56102a2199c331815a80c7011ca37804709a20bc408e804709a2140c00784f91f0e028404a84831dbe4ffc76d80350c8a19540af827700c629d4096922d218648d42f580ca825b0404a32908c823b4ae4023c00d023a011c09691eb00aa027c00684d527c60aa40b78193027243e48f491bb00ca459209cc00d0a06003c44782d709ea044c1c891bb22ca0a141bd8db8825b0334023c503008e037a094c88f21fe429403093b72a05011e006804721465a5c58c8817121e04a4095c4df025a0e82023c503001e003409590a5006e4ec47f088c1008e55648f981b50a11011e281800f01720034023412b801a50ac26f8dc70c8a4eac485890f118a08ec8508f89214d04760068139023a464487e82bd050609840308ac6823b003409590e10a06003c8c986a116da191408e8143891a4d1a095c00d02020984281800f21fe1384030812a8273003409c9191020204a209cc00d231a140c007810123d904a69f491f4823b5564870918f232646542f5813881cb1d4c26884f92a3a4f141578523043216d2034d42b20dd011ea1590fe801b01a40728047001a001482e904528fa44d470940f389ee1964a16848d02ae4d32034c069008e416a072c04700d2140c0918ffc808f011c03084e108fa562a023c0472d6a01a42818123000a00f423e800d01ca446488290e7222a137409485072baa41cc461860b285a) (ReplayFast.packedGroup 6 0x49f2070c4fb08f20ef41148806801703848a380e1049201847ab8f55001645320bec6450e59038607081a902fa02e4389824f240906a60be80e101b642fa0bec4eb0c42092407080db0e0a13cc01e80b90bf2127c45a84b10966093c85584791066533440388a5077a110c09a852f0b26009c1c585db02fa084c842414d846203ca070c0e101e5050634d8289057a2cc447e925d251602f494a81a7201503861248061029a050407c800b89d610cc14481f524fa4d14070800b0b42167c21284230c22183444a410f853a3cfa085c29f2582205c4398239035206ac0718813104e203c92d87fb057a18842518237040256541758381021e042c3fc421388f2139c01e80e32a1e06b4109881d2cba4712137c5a32689092612d903b0492096c82d424984b60924137827d04f2411402192c1101e09fe382823d893e08f2136c7050bde12c413696c484fb09bc12d82490f2608c482342798f26023a13bc4cf04eb1c142f7426f84d6036c12d8fea84db17cc279953b08ea08f2135c25b00d108f62f984f305fa12c4259823c84b7037400b423d80da139c92e88af288a49940d382b705ed08be15281fb80da139c144823f047a002c40e82590c16219411781fb2875094e14c804084930924a0e905b28fa08c482c424f8bf2083a124c249283a036c7f54249a83a01a2122cb91002a12540bb84ef24c61222121c37b25324a2c47e82431661021e0ce803d054a586c456880d27de021ca7142438f4a03e20fac69b057a07d2120c4cb299508f61449586846f1a6cb4a40c5901e22bc7f084b3018a4f34a64422d817247a414f84eb0ca20bba114d53b09865332111c4b3007a5c6c855844509ce229445388af018a4f34396420f8e0a52b425984f30cb2083c59c421faa524e2210ec7932411086691890c327da47b2108d231053e430a106c2491711082e3e584b3096212d427982db0a1e0e34b7f41ff9fd61c4c82241f589d6168cb83941083bb045c0ee807083cf36fc07241dd9b7e01020eac3c72dcd071e38991d483871c4c03841c18512038208dc6af0235016e81e8efd1dfe132c24a805b03ba10a429f9170837f0a1c17741b589da0b347b1829304f106c614d9300810f04d4043416782ce08da0b6c76d02d9066e261838e80df16ac037417982f2082a013c0270459063e173800e83171c0c0074173893208420a7c191029d058621a81610b3a05ca008c5b3070d001e003801082d3416c77b8ef30575031640e88b10189018e0318169057604c20c0d6c3247505e6266800e82ef12543188ee882e71a5c164806d2476521c40f87bb116654442ee400180025bd20b8c00106a505be000971882d30004776415f80023eea0adc0012391055e00090ba82a7000485c414d80023ee20a0c0011f6904fe00090bc827300042f841318002414a096c001234904ae00091fe8253000490f41278002451208ec0012169045e0009218822300047db40f980024872079c001242d03c600090b681db00048f140e58002474a06fc00123bd03660009140816700048f240b18002415204ac0012435024e000916e811f000482140758002465a038c00123f501a6000904e80c70004778405f8002462a023c0012351010600091a080770004845402b80024432006c78903150016b7f806880030004281801680030034015903b00560014822800109ba00ac82c800109c200ac95c8ffc80030014015904500be00ec01580010c423ff2000d3e9008e017c002803b053e00ac0008ee71dd6054c7fd80412912518c811968b20110006023807100c60004015913480c71204015803b00c6007a038c02b20b9011e0388075008e017a03ac02b000a412c00092b904a6418a000c02b000201d426f84dd13fe4ae483140758002017c002803b053e00ac7cd850900ea230446284a912da21cc48786b70d721cf482e808f056e024c822400180be00ec14f802b0166230445f8fe124ba02a4000905d24fe3ff2049c4f91506416407c85a3202d023e006800500760a7c1748f950b5101d601d805f04521422034c5e30bc216ac034405f80be01c6015813e80bf00ac038805f1fd600ac12d803b00ea1204450860b001501d60158ffc80170af4005926c80bf01c4015805f1fd5018e0938ed680bf120c450860b090600aca99801f00be018c76b4071805603347f540698b5a05b2031c03b09c225e2015c06310020014015806300e2079c03440718a06018c06f802b00c60014855802b00c6023c7ed806900761ac428184831db61914038805d0c72503c29780752ac202542f5801d21864204336803b05120afc9d580d927ca242c0448092812b00341038fdb000a00ec28488c1118a25b4432890f012a430a03ac0630056023c85f4071807600ac047806300ea140c358870900761ac4281801d00e2430a03ad0c90202423a031c063019a023c03a80b1001a00ecb8291ee816300348f44075801a43e2031c0cd011e00ec031832f09324db4450860b1d9e001401d821d21c5018e241952f114218d49ac84d300ae033404f808f007601d432c84f71136045c3f9805f03ea012c5d9968102220adc07680630bd6446c07291b080c7033424180750cb213dc44d805f048a134ca9788a10c6a027c04781f50fe6015c0259681022e2ecc2ce91750cf24d642b6862501621e3c3ca8111056e)))) (q (q (ReplayFast.packedGroup 6 0xc2f98275004a029406e820b14a20d84005802d0f72031415a9185006a0234407827f23724774b768dec806b00b4072849f000617cc01280b9001613cc1b08275096212cc10581db018a461483280dd02a222e402d9505101e497401a96cf0f8e019439886530df2029415a804c80cb1c7c2a2822a809b2e044b887b90c062614a0181e9238500d61b088b9034e00d415b86f90df6059c32987c70099016e2f9826d00a6599a016c0e509e6000c2f982750962076c012800b01ba127c0a884b314a202e4043819f005a016c40b880f10e6497413f9039231201949a780e680b7002c046829f04ca016a046c00b1632023402d402d8172021c016919b0172021c0168151033e0374a82881710a603a4903406582a2069c0ef8035056e1bec0b385db0efa0dc41874035817a4112016c23d101e046a001c0e5093e17e445a84b10016000c0c8832b0069000e072849f0bf222d425980dd005a13cc01280652cce02a48f891d922ce0a1c00140a9a39a029402188b7101e047c8b6920d04d2087a032c0e5005a009405c829300ca0614055880f24ba08fc10140658bf2037402991c3240a0a8c8b5405385265414407849f116a12cc27980a5299a07fa01ac49f0bf222d425984b102a213cc03281bb00a65962016c0e5093e13cc012800b017205442fc819f116a0bd425884b3005a0cfc19d872b1ba20cac0e8803503f20c743d884210df60efc15b82810152205c43982ea805b0094016810a811b522458c9020805b039424f85f9116a12cc00581511fba0374279802501d600b402181150236203c92e808d023f4974a669445203206b4830411b814a51b4a824115833e05140d180212762203c92e811b011b41248b6950f241900b6005802501ca03ac24f85f9116a12cc0cf80dd02a213cc05c802d011a4fb440b885301d30a7c8cc904510f2249c130821a811b002c0a8819f1fba0094273806d27da205c40788130ff6497445794cd1152511493281a7056e07e437c86450cb611a4189854b01d2534c2c981150a5e0a241eb9447192a566c807402d8086127c2fc88b5096629440a8819f09e6016418a9327034614bc01681cd27da204c45484470c160234205411ba88a49940d382b703f24a9418940eb893e17e445a84b30962054427980eb070a01940cc805380a60e2c8b0410b838e47aa081c8e1027103960128045808a03940764045804a1e4c0384025804a0114b2a802501b6427c01281ab0089031610288b920ca4a743dc831b069e1cc2043c05901ba51f438285f914a2020413a820b09660d84102849f117213cc0a8819f05ea05149938731046a1f1c5d783fb2d9e1bd437d856d2bde4a02022c045004a17e406d849f031e4302022c025008a0312032c1912ac5014e24f8fdd06961df4113920e808b02e401280db008a17e406e820f02050116012849f0bf213cc3828519096612c4005806501ba036c7f580611e320114029406580ca00942fc80db010d040e7f5908d25ee42aa043c0b9041e0fda032c00b004a05440d180210eba037406d8b3929fa014e85f908509d609ba022d4e7029e59649289160804b014c08e8025001e045a012c025001641940ad824301250096022802500be003c076800b02a20e9402881e6804b01140058151074a005c0078065026204b4028802480cb01140058151074a014400b806900824bdc0384045801605440ce83a50bea55f40a295d909622c14022823480a7047406f810300a6056c03280f280a7002c00b800f00a604a409884eb00c2021c096810984c2003c15e816f2b09021e007813102a2068c0438021285a0eaa029c1030866014c079809304a607d2029c00b00a6054415283152bb2068c12c802d0466182c0a54103801e045c081815b0016067400b800b01d601a403080f309d6070493e839d0281040e005805302a2593418081970a5e005c007811f020604a4098812d02de13ac130803d03fa250c426821482070a3402040fb853a056a071c17d0d19019603280928017002c01cc039001d038601f80fa807317e401c4009a08e00248094039893e063a005c00b23d6038c124810301c2002c06f803928fa4b04407827f23a9039638980e4820f069c479410381c2040c13b800b01bd040e005909e81c7002c89d40e181c20924005822c81c3002c06f80c581b6427a017c2871631002e01782490016036c062803d0172093c07d9206818b002c860402f822e002e100802f00160924a3e80e3227e038438282750bee13ec062930681c711e489f40e18be613ec01e947d04ea127c38284cf1e0e41fc23c827f02360384452813510ce110c83e852f040a08aa017c2010e0a09240d4800b28fa09d424f84b104161c4c2f9829f01c65ba4a768de1026a040c29780ff0b36390c0178ce481c73e947d4810901ee45ac01e92c11026018421980e30fea203c92e925b2b46041c0854109807a4b0440b87fb037a5b3c3e3810902fe0c9c1bb9298821306f401e92c11026209c40b87fb10e60a7cb3781072876281c12b80192332182c220825901120422100c1a9001651f40e141a98352002c0d5c5f701b6092424f827528fa1c1427d803d21563c6423c827f0236038411188a5026a0814221852f045506a60058249023a51f403884e700c206a404992f700820154121822f02b506a60c9832706ee) (q (ReplayFast.packedGroup 6 0x266003854b0abe01d423c8163077902469a985910d99023e2a2853d0c7a4f4c39886cd054e10ea027cbdd19ca022464140038006013a046c003222d022e00190da810f000c839408180063cf203fc00321a501d6001910480db000c7fe40658006446a031c00322310186001911480bf000c8734059800643e202ac0031e7101460018f3a807f13a40a3402f801e00ae09180de803f1e6cad74017800600aa003c007002e000c06e802a802f001c00b80d3000f000c03480d51ff9000e00380db0005001e01f8007012a096c03480990c8a00bc079801f028601c200fc03f000e025412d80691d26010400182c926d2208443980f9021e056c152805503f5000e12d802f000642fc08e84f10be600fc00390c31fd602647498645211a007c8559285213e11e40b0402f80a2036c01740518b6e00fc00386b10e12007412d803f000e0254034869700a100be01f80070006430c34b825b1fd65a4c01740578fca3a9a01fc05701b600fa02bc059007f015c003809504b6580401f806880af017c02b811700c2000c08e406180c20c440ad406180c2035c0344061800e025416684ed27c60184060881d10ca064c1dd809280bf036c02cc0032182000c00390c32caa42fc06e8feb26d2208448780b52189015e020800301b64232012c49f004901463de802e807f1fec4109368805f01841649486803f121c9a34009833e0c5439480f5022618f2001c00304b60024b2a801f00064dbc06f8815005d00d62a18090800700d40178003022e45249a4881523d500d60da802f800e096c82e80350006452c032825b001259549a491f51f3a01440174035806a000c8a5825b001201942f9848904b600240328487268e17cc2af81510b321994549852f00a219c47ec888d10f23df201ac06504b60024b2a9209246211e401a402f8e26476a009c5f9091100260098009273200bc009401f80060362009c069002620540044013a076000c9a4900c8013017c003922d09d60af40df4003801200fc00f8003022e3f0c020400380064e74009403f836a004a00fc0130012000c01f801f00ae018c07992b301ee0162031c00900e1015e009800300ae4da202dc02901f1015e00480131042243c05a80f8807f004c2768003007e207c97e82cd002500fe0098003101622a400f83bd08f254f407f805a803f002406f401380ca002601f8057003e17e4003849f0006523424484d9057a4bf440e8fe1001248b48e7925922f6065410e801323d900fe02b8007246208c40038057003e48b2012c4cd291a1c1c3199374803f015c24f80250bf2001c8f68fcb003e482403187132461009624f8057004a0bf425884f10bf2522c21f800700060184052923104321c4c407920924ba496c95992f101ee041c8bd4025887e595415e85f9000e127c001803f014a01b404e9231042208648e78713004a0bbc40b880f2412182c30a8b1110e6497495993472a6646bc17580bd01ee19a43368015004651fc3f2949519f101b6003923480c713c4a464059a73222da02bc003050e4e6a009c4cd291a1c1c3188b91097212ec9bb86cd003259b2004c1870361000e13580dd0012000c02c8007057a027483540038006002413580571c02004c0c08317203d004e02b800304d600240098063048a40ca031c1872729004e02b800304d63804009902280b3001c81b401384d6015c122800380b2000a004c0590012000e00180ca8013015c135817700ae09ac2fc806d0172001c700806305ae00fc5c88631173259543838489003212e400993770f5a264c14083d307be0fa40bd80f7015a203c92e8009288a49940d396bb03f2107c9b08657029101b6700849300c602bc5c8863117321c1c00d86891ece004c3be87ad04e20cf49b040638ed60ce41a48271015d015e0368063007e1b6402b406d80c60196003809480c700fc06e816900bf001c82e4059902a016202dd6a32475016621f800300b2037482e4059802e02c202bc01700c602c2029c10100810136080805e808b028410b40078006001c01cc5f904810096a3484a505dd001e0078117002e001c052813c800f001c08e809f0006015c00b80b928fa020401240078006047426993fd0006134c02b8017007212649b684510c16001c0ad809301b203cc0b28068800f005c0d089ed050203640798069008213ac0308261000e022a01cc00f00064be401c80452566013409380e10255013601c80452566070a022c00f022e053401cc003007213ec49a81bd0b5e2c34b68811c8073000c0078039008a04a47df8153025613ac06b807f026204b40308108808b00e408e80030932000c00b952f0a7615049b680031142134c02284f70fe6044405195d2808b01d40478261017500e608e8003001e115c9b681dc804b057cb684003817200941278002804b037c00180250172093a012c26b001e009404180a52649000e0018705004a000c0c58044806b01b4273804308660a7c96094ed0fee04ec40787430c1a0b0445780b706fe335ca64851d123202fc47a8a9b110e1e0c486402da7460102001c0390005002e26685f91169000e01280a5001602e407284f3093e000c2f9827514a212c410580dd005a0be417d8331067a1c8c39580810f6201641388603006a10bc15a81e9239a3e040298f84806b05440cf83ef0232077c54b402d81ca) (ReplayFast.packedGroup 6 0x2b4018408b80de150c06f404d81f606bc096402d809a022c016404d80de003c0a88095005a01bc055811d01fa056c07c8425018500b604b808d000e00b4003808f001e0134059409781560472048c06f01d9023e03780de811b02ac08e808d26de045a046d5610c16010400382612912205c4298007006e59da045d68b01bd021e051816a80070f440014033865a000a002c005006502165368002810317b4001407f9db6000a03dc8a3000501e69d6800280ef0a3c0014075aa3a000a039d415000501be091800280db371c001406ba7d2000a034d2fb0005019eaaf800280cb55740014063a702000a030d2470005017e064800280b301e4001405580ee000a028c4ff000501260dc8002808f031c001404589f2000a021c07b00050026004804318ae1f9461d40438fae1f7c61c4039873200e43f087db0fce3a7a01cc0390fbe1f9476640399d361f5c74e403598e632440448bc6805f0354001402b81e6168c0494025adf2342a00fc0030afa555200bcfb1002e1f943f08e94802f3a5c3f38ec68027000c006834b039212e4077830b036d003600181c90bd9002e1e580848013311462187d9186d0016050800380160234001801701b600240034003800a005c9a48059001602342198817101e27ec00080db02a20184043800d00c6507c34b94cf2c8a017c045875d00050036002801701b6021c003800100c2002c046849f26920164127870500ea138c00f400b800a005c9a48059013e021c021965500c21c1c24f8007002601d427184792746017c31982872762025c40782592039001600080050016093c00b400b80ea00ac02c8005000e005c24f800d00160232006c017093e1c1403084e3001a007e23c9307053e203c04b93d7115e096430580e2800b00ac00b806100fe01640038063013e021c017805f003e01d423c80670bf2127c012808d260e0a7c3fb880f29da5a2430588af0a5e04d4002812f0e1d009624f87070c66009414094632b66001200fc45700b2027c043800700c613a421980550102004c04693070d2e0a7c40b880f110e27ec43981d70b3e460c00f86110c1a243447a954f0311004e0098016805f021c00b93a32b2601d440b84ef090e27eca0f8b95011900ae03080170072018c015805f007e0192015d285002d007e161825d05d1006e21a80b080134c1c043400588f2025c95f956e800300040029655002d001600f800100ca023400d800900b2010c149869b002e17dc2788005260e08dc40b881300061e844fd88732bda202c45486b700be182c306802b00ea083c03182d7057e030c17487e50fc6385c7088e19011219a404c846a8057010c0408055012e4cfc1de825904c60974297812100fe0b1409b87f92bf6108c175401f8002127c00b40098002006c04680170bee13c406e806d006e005c26582930d364b0440b89fb0d6e182c00f851915e2017c0808008803f125400b401b8002005c006c0db010d00263828062800b000406e806c8003035400080cd02390006000801b038a001403d95d70f9e16b40244005803600043dd809500e2139411d82d08003006c06881c500d217d42f0855f019a047404a8071006e001406f800d2746029c0008040800b034403481c5003617d4b7f80090e12033408e93650b5a130c0d98ed100de014427e80a1000a00d4a248041016e0054130829704be4f040358816801b20642fa93650b3a0e8a004c01b012a03440348009015a0032004c5f526ca16b40e285e100de5bfc028816d09863b44015829100121b3436883e90f6a1d240f5801e8013002400085f526ca16b40e285e100de5bfc028816d040e130c768829101221b3436882a70f6a4ba43a4809b03e2007e03980f8801317d49b285ad038a178403796ff00a205b42618ed109fa05440158291011e00241ec86cc800317d49b285ad038a178403796ff00a205b40d98ed109fa033400080b702a20024015400d803607142fa85e10ac2157c022817f005e00341a0801f0af215ec104401f82fe07142fa85e10ac206cc76880511fae03341898000801b011402381c50bea17842b0817f005e06cc9b28ed100a213f42db85ed003e033400080b7072a05446018d1d1b5e362c092800c808f05fc2fa81b302b23f5c066842d000100be0e285f51da2014406884fd26fa00bc0ac836b1fad01160e285f50bc215849b285ad1da2034402884fd0b6e01149be802f06e60dac0668073027e4e5402340459a3a36746418daf008a36b45ae8d7f016a04e408188e31b1624941ea94330f6a1ddc6d540b58fb61f7c6d58d930e9222f2022c7d729f60c1a017c2a10695006e02885f501aa02d43e381c51da200bc00d806f008902d60e28ed1005e006c9b285ad0b560354022c045016900be06a802e817307a41f6815a816f047407b80d880370354007812301be07142fa8ed106ba01bc02892ed038a01bc1ae80510bea3b440e793c1059e052400d84fd09324fdc0b9845309625bfc32985df26fe07ba00dc5f51da2006c976818302e501460288110808b01dc00a8021038a17d476884fd02b202dc0888044816f17d43e582512dfe15e424540b5804600549769681260a05ca051c0a30fca1f7c6da405181aa0142058c4e3034902be31c805d26d502b613080408157033404f40a9819e027a051cd990fae365a04fc0db002d))) (q (ReplayFast.packedGroup 6 0x6600380370002006a00bc03d056e02441744015805e0084052808f000a005c1b9867d0d0e19c403f8001000e00742f28453089a020c00c8015095a12c4259824700c6000c021803300ca028200ec021000e00dc000802f004a15fc051801b8012045c052808b005601c400d80f2802f00bc00f806f064200d400b802f003a00940028001000e07b41c583f107de0d9404c822121da092c34440358932037a016c06f0059007e0178005003e1a1433c806f04b200b608b802d01be228408e829f008d007e00f8041006a00bc0028259002e19f44508e971d1a047408b86b5005a5384176401f807e007c2b48041007200d401780051d2e3a0c08b8259005a01c422d8e8f0cce2284746811d0d6a011e6d8824c808300bc047403f805e023c01a802f004a54bc08e803f089a016c003403f805e00740128395000a19f41128de9007e105c0f683ee807f19f400e822504b200fc15b9291013500fe028803f089e12cc3338042807f005403240399cfa00d60178499011d00ce1a0824700861f4a012c0ab005e02340ad8021053600840038425000a09646d89300804302ac017811c80130124000819500220082002c0ab005e002402b8005004a012c24c8033011a022c008803503ee07c42cd8fdd0a764d84976868f2e2a181426886d4806b0004019817f015600bc0458049011a0044010800500ae00246ee8091001e3f0c054403380ae00bc012849900020024020870900a201ac01981eb03ca07b401c859b0b321bbc29d856700aa018a019c005001200cc03b83a700ea07dc1728ddc8067009401780410e12015c24c8005003a001c055800100120e2c374868f012218e464b8c99006a0c8c3f181f1041900960028057005e00040048033008202140f681f709325a1401283c5192a1a4402686f1126500ce02b8007015600bc000800902fe02340458049002200846f481f703e202cc1cb8499008d00861c587cd063a05d40108032800b014c02b80ab005e0004004849900fa01e4043804b0e1201a40288089007e1ba43e4868f0892001201fc009007e0e9a044c02f0e1202ac00481ed012601dc03a82e301121a3c3758caf196632c2049c6e90d1e022631c82b0810f015c24c80090d221a4c042862503da07dc00f8025248a0f1203cc05700a602ac03c40858012005c0f596f680fb02ac017808d0116004403d807900d3126429d80690e12057c03e82b080d358e4976869280a7014c020c05709a2001c017806900ee0984057804080d300bc007805700020024ada95090fa61f3403483410e4e198424c86310d1d014e01780070156014c0464077801202cc0f68c891909000e0bf8003011501d600483c903ee0e9a02bc02f0002008c0474047808e022402b8c570fc2315202bc7d70fb6314a023c0470fae1f8475740479d5a1f6c75840098012077c0048047005e001c0ec80ab03c2074c024808b078a1a0402b80750112072c63d407597c22f3c3f28bd680af339c66a87e519c1002601780010012008e007804e8013015c00080090046106c7f482b7071600bc055808f005a03cc08e8117049a027434d880f02b6025c0428093078201c2011c057005e0004047800900ea018402c8055004600543b3804b0d021ba437386750c12114c3be93610f924ad203ac02f00ae01840048001011e016402a80750efa4ad203ac0150ece0cec3e496810086199424c865326c2114a02bc02f015600040478009071600743e987cd2b6a1c249f983410666126439380690cc21a3431c90ed056202e2004c001005e0024027c0ab01e604740aa8094807702ac054803b1632205c43980e700810026017800f012202ac0478009009e028c0539386809f0024017800f01560244003808f00a21d9c1b781eb03e2013c046808b085601ec008808100e6558c077807502ea15b40ea9405015a359a027c02f0012003c0478499000e07c40f5804e801300bc00780ab0122001c047876700961a0433a800903d607c402b803505620acc1eb8077281e0b1c189856d00e9015e1b780510ece0234045842b010201ccab180ef096201d42b6844c801300bc33a86810096003c04780510ece00242b9857f0b1a1df4229801529a601cc0324009805e1a0400481f9010e161c130940f008100260f281ed010e015c00440a18e1233dc68687d71a1d015e04480571cfe0284740405780ae3a943ef8eb080af1f6402b40b387ba0ed2058c71b0e4a1ec2054c2870075014e0078095054e014a053c57f00f33824158405b8002016c26880911bb20ac4256811d1632205c43982ed05d6096415b807907c6018c31c951880f312c42568cd9011601e4001405b80b6135a051c0a3079e1f943ef8eca81470f3c74c87d71d2d02863eb8e7a807f07ac01c403b827e03c40ab803f007501e60108078813f19cc33384508123027c050828901224db40b740a18152027e14382892181026e71c8a1f1d2902661b282210107020c1384045808a0f9a04bc0490219023600e81708117007405b407580aa04ca021c0510df100f602886fe8063014437a401180920042016c0d9003b00740168070803b01ac000801d27fe02ac0368645000e025406f80f3023a00f42749464803b00040458709003a01bc24680750ac601b40a880070086011406f95612d16199c332859b03da019408c95b52c32) (q (ReplayFast.packedGroup 4 0x3ca006c00303be07840e981e3191e324c3ef8c9a800b0004017804e8007001400a842106d60004003802f03be000c0418059048e018401d4003805e02ac001808f00ba0054012842b03e207ac0fb800506d6099c31c800d002e0e9c045807b0032590424c8fdd002500660018091004a02ac017801503d607dc00b83a701160044000808f000a006413981d5012e12c404f819a8033000c01780150842001412c86850059005e00a8025085607ac0fb81df015600bc000800506d61da49f9929b00120144395808b01021bbcb7b400d805e02ac001808f0c720014133805d004a1a1c341867100fe114425684b3001a006408e400d8ece0054012842b000607ac0fb80ab005e00141b580310142022cb20807b0019000e00a81eb03ee02ac0178001000a003c9f98017000602341d38fc30d0600a200bc01503e207dc0038001000a0dac0418347049601b400b86850d0609ec4b44017800a00541b580070106091c0ef805900be12ec0178001002d000e0028267002a07ac15383bf085600bc007800127e607c40fb80ab000a0dac12a86330d0a1a0c4b495e5008a0e9c0138002802b000401780230029005eb5e8028802b00bc01080a5011e00940028259002a1c24342866d0d06019c003801901222c646ee8817056221cc05784b3002d) (ReplayFast.packedGroup 3 0x2f01f200bc0008003000a008c3dc4005805e02ac08e800700061e7c01b8237005e045c0178001000a05e40274005805e001402883950006000400780b101560ac4048801302ba0654008807b001201243d8818d0e661d4c3aa800d002a10b4005842b010203bc0394015812200546908ddf1be637946e787e71aee375c0f98c08802b024400b84270fba378c00a8dca802f02446e48ddb1baa0d5400ac10524e5003664d800d192e07dc3ee8c8e80270014003800f0156024404580030f3e0084980881713f62cc408b400d801a326c62d8c930b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38212 : (runProg 6 (evenMask 217) (s38212,get4 s38212 0) p38212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h56 h72 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z6746,(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4244,Z7774,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1564 27),Z4947,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),Z5521,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z139,Z3572,(R (R Z6911 u46 46) u110 110),Z139⟩,⟨Z1095,Z4380,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z5083,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2690 116),Z5716,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z473,Z3813,(R Z7136 u128 128),Z473⟩,⟨Z1307,Z4522,Z1307,Z1307⟩,⟨Z2009,(R Z5179 u56 56),Z2009,Z2009⟩,⟨(R u116 Z2886 116),Z6022,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z676,Z4110,(R (R Z7516 u46 46) u110 110),Z676⟩,⟨(R u21 Z1467 21),Z4666,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2262 108),Z5349,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),Z6494,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,Z6796,(R u65 Z25 65)⟩,⟨Z920,Z4276,Z7810,Z920⟩,⟨Z1606,Z4989,Z1606,Z1606⟩,⟨(R Z2567 u52 52),(R Z5582 u56 56),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3619,Z6996,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1114,Z4412,Z1114,Z1114⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5105,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5768,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z512,Z3858,Z7170,Z512⟩,⟨Z1357,Z4556,Z1357,Z1357⟩,⟨(R u57 Z2076 57),Z5221,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),Z6083,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4138,(R (R Z7540 u46 46) u110 110),(R u80 Z711 80)⟩,⟨Z1506,Z4700,Z1506,Z1506⟩,⟨(R u37 Z2290 37),Z5401,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3160,(R Z6566 u128 128),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z6847 u128 128),(R u1 Z41 1)⟩,⟨(R u27 Z951 27),Z4310,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1726,Z5037,Z1726,Z1726⟩,⟨Z2587,Z5610,Z2587,Z2587⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3690,(R (R Z7024 u46 46) u110 110),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1154 24),Z4452,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1899 101),Z5122,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,Z5852,Z2792,Z2792⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3883,(R (R Z7266 u46 46) u110 110),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z4592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2157 108),Z5252,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2953 57),Z6158,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4175 u56 56),Z7697,(R u80 Z757 80)⟩,⟨Z1525,Z4732,Z1525,Z1525⟩,⟨Z2392,(R Z5427 u56 56),Z2392,Z2392⟩,⟨Z3225,(R (R Z6653 u46 46) u110 110),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3515,Z6875,(R u1 Z89 1)⟩,⟨(R u24 Z1001 24),Z4344,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1786,Z5061,Z1786,Z1786⟩,⟨Z2646,(R Z5668 u56 56),Z2646,Z2646⟩⟩,⟨⟨Z406,Z3758,Z7085,Z406⟩,⟨(R u24 Z1203 24),Z4488,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z1962 37),Z5150,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2829 u56 56),Z5989,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z624,Z4074,Z7348,Z624⟩,⟨(R u27 Z1404 27),(R Z4634 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2203 108),Z5304,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6251,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4206,Z7743,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1542,Z4919,Z1542,Z1542⟩,⟨Z2431,(R Z5469 u56 56),Z2431,Z2431⟩,⟨Z3276,Z6713,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z6755,(R u1 Z9 1)⟩,⟨Z892,Z4252,(R (R Z7785 u46 46) u110 110),Z892⟩,⟨(R u27 Z1572 27),Z4965,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z5532,Z2537,Z2537⟩⟩,⟨⟨Z161,Z3578,Z6949,Z161⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4388,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u116 Z1850 116),Z5087,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2694 116),Z5736,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z483,Z3818,Z7142,Z483⟩,⟨Z1330,Z4530,Z1330,Z1330⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5185,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6038,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4118,Z7522,(R Z692 u16 16)⟩,⟨Z1489,Z4674,Z1489,Z1489⟩,⟨(R u108 Z2266 108),Z5358,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3118 57),Z6526,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z6801,(R u65 Z29 65)⟩,⟨Z927,Z4286,(R Z7817 u128 128),Z927⟩,⟨(R Z1629 u16 16),Z4995,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2573,Z5588,Z2573,Z2573⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3635,Z7001,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1140,Z4420,Z1140,Z1140⟩,⟨(R u37 Z1885 37),Z5109,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R Z5784 u56 56),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R Z7187 u128 128),(R u27 Z522 27)⟩,⟨(R u27 Z1367 27),Z4566,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2102 121),(R Z5231 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z6098 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z735,Z4148,(R Z7545 u128 128),Z735⟩,⟨Z1510,Z4708,Z1510,Z1510⟩,⟨(R Z2299 u46 46),Z5409,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3181 u46 46),(R (R Z6579 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z6853,(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z4318,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1755,Z5044,Z1755,Z1755⟩,⟨Z2613,Z5630,Z2613,Z2613⟩⟩,⟨⟨Z352,Z3708,Z7029,Z352⟩,⟨(R u24 Z1158 24),Z4460,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1904 101),Z5128,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,(R Z5870 u56 56),Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4051,(R (R Z7280 u46 46) u110 110),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1391 91),Z4604,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2168 u110 110),Z5258,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2973 121),Z6178,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z761,Z4182,(R (R Z7706 u46 46) u110 110),Z761⟩,⟨Z1529,Z4907,Z1529,Z1529⟩,⟨Z2403,Z5432,Z2403,Z2403⟩,⟨Z3252,(R (R Z6665 u46 46) u110 110),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R Z6882 u128 128),(R u1 Z99 1)⟩,⟨(R u116 Z1025 116),(R Z4354 u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1791,Z5067,Z1791,Z1791⟩,⟨(R u116 Z2678 116),Z5690,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,Z7090,(R u65 Z434 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4498 u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u37 Z1972 37),Z5158,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,Z5994,Z2837,Z2837⟩⟩,⟨⟨(R Z639 u5 5),Z4082,Z7362,(R Z639 u5 5)⟩,⟨(R u91 Z1424 91),Z4642,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2250 108),Z5327,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6358,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4218,(R (R Z7754 u46 46) u110 110),(R u80 Z816 80)⟩,⟨Z1546,Z4925,Z1546,Z1546⟩,⟨Z2435,Z5493,Z2435,Z2435⟩,⟨(R Z3285 u56 56),Z6723,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z6769,(R u1 Z17 1)⟩,⟨Z901,Z4260,Z7794,Z901⟩,⟨(R u91 Z1586 91),Z4978,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,Z5544,Z2558,Z2558⟩⟩,⟨⟨(R Z166 u8 8),Z3593,Z6956,(R Z166 u8 8)⟩,⟨(R u21 Z1103 21),Z4396,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 Z1854 116),Z5092,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2698 116),Z5745,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z501,Z3825,Z7150,Z501⟩,⟨Z1347,(R Z4538 u56 56),Z1347,Z1347⟩,⟨(R u72 Z2053 72),Z5190,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 Z2923 57),Z6064,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4124,Z7528,(R u80 Z698 80)⟩,⟨(R Z1498 u85 85),Z4682,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2270 108),Z5366,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3138 121),Z6540,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3436,Z6829,(R u65 Z33 65)⟩,⟨Z933,Z4294,(R (R Z7840 u46 46) u110 110),Z933⟩,⟨Z1659,Z5000,Z1659,Z1659⟩,⟨(R u116 Z2579 116),Z5595,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3644,Z7007,(R u72 Z285 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4428,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1891 101),Z5113,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,Z5788,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z558 91),Z3868,Z7212,(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),(R Z4574 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2126,Z5239,Z2126,Z2126⟩,⟨(R u121 Z2945 121),Z6130,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z744,Z4156,(R (R (R Z7556 u46 46) u110 110) u128 128),Z744⟩,⟨Z1514,(R Z4716 u56 56),Z1514,Z1514⟩,⟨(R u101 Z2320 101),Z5415,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6594,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z6858,(R u65 Z65 65)⟩,⟨(R u91 Z979 91),Z4326,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,(R Z5053 u56 56),Z1761,Z1761⟩,⟨(R Z2619 u52 52),Z5650,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3718,(R Z7036 u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1194,Z4468,Z1194,Z1194⟩,⟨(R u101 Z1937 101),Z5135,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2802,Z5953,Z2802,Z2802⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4056,Z7310,(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1396 27),Z4612,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2188,Z5289,Z2188,Z2188⟩,⟨(R u121 Z2977 121),Z6202,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4190,(R (R (R Z7722 u46 46) u110 110) u128 128),Z776⟩,⟨Z1534,Z4911,Z1534,Z1534⟩,⟨Z2414,Z5443,Z2414,Z2414⟩,⟨(R Z3260 u128 128),(R (R (R Z6671 u46 46) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3548,Z6892,(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4362,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5071,Z1815,Z1815⟩,⟨(R u116 Z2682 116),Z5696,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3783,Z7119,(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4506,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1986 101),Z5167,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2850,Z5999,Z2850,Z2850⟩⟩,⟨⟨(R Z644 u5 5),Z4094,Z7372,(R Z644 u5 5)⟩,⟨(R u91 Z1428 91),Z4650,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2254 108),(R Z5336 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6370,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4226,Z7760,(R u80 (R u72 Z820 72) 80)⟩,⟨Z1550,Z4930,Z1550,Z1550⟩,⟨(R (R Z2460 u16 16) u44 44),Z5506,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3317,Z6729,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z6776,(R u65 Z21 65)⟩,⟨Z908,Z4268,(R (R Z7805 u46 46) u110 110),Z908⟩,⟨(R u91 Z1596 91),Z4984,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2562 u52 52),Z5569,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u72 Z184 72),Z3603,(R (R Z6986 u46 46) u110 110),(R u72 Z184 72)⟩,⟨(R u24 Z1108 24),Z4404,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5100,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2708 37),(R Z5749 u56 56),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z508,Z3839,(R (R Z7161 u46 46) u110 110),Z508⟩,⟨Z1352,Z4546,Z1352,Z1352⟩,⟨Z2058,Z5196,Z2058,Z2058⟩,⟨(R u57 Z2929 57),(R (R Z6078 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z703,Z4132,(R (R Z7533 u46 46) u110 110),Z703⟩,⟨Z1502,Z4690,Z1502,Z1502⟩,⟨(R u108 Z2274 108),Z5372,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3149 121),(R (R Z6548 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z6839,(R u1 Z37 1)⟩,⟨(R u27 Z938 27),Z4302,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5010,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2583 116),(R Z5604 u56 56),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z300,Z3663,Z7013,Z300⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4442,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1895 101),Z5118,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z5848 u56 56),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z586 u16 16),Z3877,Z7243,(R Z586 u16 16)⟩,⟨(R u91 Z1382 91),Z4582,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5244,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2949 57),(R (R Z6145 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4166,Z7688,(R u80 Z752 80)⟩,⟨Z1518,Z4724,Z1518,Z1518⟩,⟨Z2385,Z5419,Z2385,Z2385⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z6607 u46 46) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3509,(R (R Z6869 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z989,Z4334,Z989,Z989⟩,⟨Z1771,Z5057,Z1771,Z1771⟩,⟨(R u116 Z2626 116),Z5661,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u72 Z392 72),Z3724,Z7060,(R u72 Z392 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4476,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z1958,(R Z5144 u56 56),Z1958,Z1958⟩,⟨Z2806,Z5962,Z2806,Z2806⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4064,Z7317,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1400 27),Z4622,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2197 108),Z5295,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R (R Z6212 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4198,Z7738,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1538,Z4915,Z1538,Z1538⟩,⟨Z2425,(R Z5460 u56 56),Z2425,Z2425⟩,⟨Z3268,Z6702,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z6899,(R u65 Z126 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4370,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1822,Z5076,Z1822,Z1822⟩,⟨(R u116 Z2686 116),Z5708,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z462,Z3791,(R (R Z7131 u46 46) u110 110),Z462⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4514,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1997 101),Z5175,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2855,(R (R Z6008 u46 46) u110 110),Z2855,Z2855⟩⟩,⟨⟨Z668,Z4102,(R (R Z7385 u46 46) u110 110),Z668⟩,⟨(R u21 Z1449 21),(R Z4658 u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2258 108),Z5340,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u116 Z3093 116),Z6382,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z826 80),Z4236,(R Z7768 u128 128),(R u80 Z826 80)⟩,⟨(R u27 Z1554 27),Z4935,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5510,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R Z6747 u128 128),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4246,(R Z7775 u128 128),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R Z4948 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z5526,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z141,Z3574,Z6923,Z141⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4382,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u116 Z1847 116),(R Z5084 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2691 116),(R Z5728 u56 56),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z475,Z3814,Z7137,Z475⟩,⟨Z1324,Z4524,Z1324,Z1324⟩,⟨Z2011,Z5180,Z2011,Z2011⟩,⟨Z2888,(R Z6026 u128 128),Z2888,Z2888⟩⟩,⟨⟨Z677,Z4112,Z7517,Z677⟩,⟨Z1470,Z4668,Z1470,Z1470⟩,⟨(R u108 Z2263 108),Z5350,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3111 57),Z6496,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,Z6797,(R u65 Z26 65)⟩,⟨Z921,Z4278,(R Z7811 u128 128),Z921⟩,⟨(R u24 Z1615 24),Z4992,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2568 116),(R Z5583 u56 56),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3620,Z6998,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1115,Z4414,Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z5106,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z5770 u56 56),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u27 Z515 27),Z3859,(R Z7172 u128 128),(R u27 Z515 27)⟩,⟨Z1358,Z4560,Z1358,Z1358⟩,⟨(R u121 Z2093 121),Z5222,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z6084,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,Z4140,Z7541,Z714⟩,⟨Z1507,Z4702,Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z5402,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3169,Z6570,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z6848,(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z5040,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2592,(R Z5613 u56 56),Z2592,Z2592⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3691,(R (R Z7025 u46 46) u110 110),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1155 24),(R Z4454 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u101 Z1901 101),(R Z5123 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,Z5854,Z2794,Z2794⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3890,Z7267,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4596,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2158 108),Z5253,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2954 57),Z6162,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4176 u56 56),(R (R Z7699 u46 46) u110 110),(R u80 Z758 80)⟩,⟨Z1526,Z4904,Z1526,Z1526⟩,⟨Z2394,Z5428,Z2394,Z2394⟩,⟨Z3234,(R (R Z6654 u46 46) u110 110),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z6876,(R u1 Z90 1)⟩,⟨(R u24 Z1006 24),Z4346,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1787,Z5064,Z1787,Z1787⟩,⟨(R u116 Z2674 116),Z5669,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3760,Z7086,(R u1 Z411 1)⟩,⟨(R u24 Z1206 24),Z4490,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z1969 37),Z5152,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),Z5990,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z628,Z4076,Z7353,Z628⟩,⟨(R u91 Z1421 91),(R Z4636 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2205 108),Z5305,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6262,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z813 80),Z4210,Z7745,(R u80 Z813 80)⟩,⟨Z1543,Z4921,Z1543,Z1543⟩,⟨Z2432,Z5478,Z2432,Z2432⟩,⟨Z3277,Z6717,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,Z6756,(R u1 Z10 1)⟩,⟨Z894,Z4254,(R (R (R Z7786 u46 46) u110 110) u128 128),Z894⟩,⟨(R u91 Z1580 91),Z4967,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z5537,Z2541,Z2541⟩⟩,⟨⟨(R Z162 u8 8),Z3579,Z6951,(R Z162 u8 8)⟩,⟨(R u21 Z1100 21),Z4390,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1851,Z5088,Z1851,Z1851⟩,⟨(R u116 Z2695 116),Z5737,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z484,Z3820,(R Z7144 u128 128),Z484⟩,⟨Z1331,Z4532,Z1331,Z1331⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5187 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2916 57),Z6046,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4120,Z7523,(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1494 u85 85),Z4676,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2267 108),(R Z5359 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),Z6534,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,Z6803,(R u65 Z30 65)⟩,⟨Z930,Z4288,(R (R Z7834 u46 46) u110 110),Z930⟩,⟨(R u80 Z1635 80),Z4996,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2574,Z5591,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3639,(R (R Z7003 u46 46) u110 110),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1141,Z4422,Z1141,Z1141⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5110,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),(R Z5785 u56 56),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3863,Z7204,(R u27 Z531 27)⟩,⟨(R u27 Z1369 27),Z4568,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u121 Z2106 121),Z5235,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R Z6100 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z738,Z4150,(R (R Z7552 u46 46) u110 110),Z738⟩,⟨Z1511,(R Z4710 u56 56),Z1511,Z1511⟩,⟨(R u101 Z2313 101),(R Z5412 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3183 u46 46),(R (R Z6580 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z6854,(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4320,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1758,Z5045,Z1758,Z1758⟩,⟨(R Z2615 u52 52),(R Z5634 u56 56),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u72 Z380 72),Z3713,(R Z7030 u128 128),(R u72 Z380 72)⟩,⟨(R u21 Z1160 21),Z4462,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1932 101),Z5131,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2799,(R Z5871 u56 56),Z2799,Z2799⟩⟩,⟨⟨(R u108 Z600 108),Z4052,(R (R Z7281 u46 46) u110 110),(R u108 Z600 108)⟩,⟨(R u91 Z1393 91),(R Z4606 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z5270,Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z6190,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,Z4184,(R (R Z7718 u46 46) u110 110),Z764⟩,⟨Z1530,Z4908,Z1530,Z1530⟩,⟨Z2406,Z5440,Z2406,Z2406⟩,⟨Z3257,(R (R Z6666 u46 46) u110 110),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,(R Z6883 u128 128),(R u1 Z100 1)⟩,⟨(R u116 Z1030 116),(R Z4356 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1812,Z5068,Z1812,Z1812⟩,⟨(R u116 Z2679 116),Z5691,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3775,Z7092,(R u65 Z437 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4500 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u37 Z1973 37),(R Z5161 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,Z5995,Z2839,Z2839⟩⟩,⟨⟨(R Z640 u5 5),Z4084,(R (R Z7364 u46 46) u110 110),(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),Z4644,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),Z5328,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6362,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4220,(R (R Z7756 u46 46) u110 110),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1547,Z4927,Z1547,Z1547⟩,⟨Z2443,(R Z5503 u56 56),Z2443,Z2443⟩,⟨(R Z3286 u56 56),(R (R Z6725 u46 46) u110 110),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,Z6770,(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4262,(R Z7795 u128 128),Z903⟩,⟨(R u91 Z1590 91),Z4979,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2559,Z5550,Z2559,Z2559⟩⟩,⟨⟨(R Z167 u8 8),Z3595,(R Z6958 u128 128),(R Z167 u8 8)⟩,⟨(R u21 Z1105 21),Z4398,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1855 108),Z5095,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2699 116),Z5746,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z504,Z3830,(R Z7151 u128 128),Z504⟩,⟨Z1348,(R Z4540 u56 56),Z1348,Z1348⟩,⟨(R u72 Z2055 72),Z5191,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2924 57),Z6066,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4126,Z7529,(R u80 Z699 80)⟩,⟨(R Z1499 u85 85),Z4684,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2271 108),(R Z5369 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3142 121),(R (R Z6545 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,Z6830,(R u65 Z34 65)⟩,⟨Z934,Z4296,(R (R (R Z7841 u46 46) u110 110) u128 128),Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5002,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2580 116),Z5596,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3645,(R Z7008 u128 128),(R u72 Z287 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4432,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1892 101),Z5114,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,Z5829,Z2758,Z2758⟩⟩,⟨⟨Z560,Z3873,Z7238,Z560⟩,⟨(R u91 Z1379 91),(R Z4576 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2137,Z5240,Z2137,Z2137⟩,⟨Z2946,Z6134,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4160,Z7558,(R Z747 u16 16)⟩,⟨Z1515,(R Z4718 u56 56),Z1515,Z1515⟩,⟨(R u101 Z2322 101),Z5416,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3206 u128 128),(R Z6598 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z6860,(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4328,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,Z5054,Z1762,Z1762⟩,⟨(R u116 Z2621 116),Z5656,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u72 Z386 72),Z3719,(R (R Z7047 u46 46) u110 110),(R u72 Z386 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4470,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1938 101),Z5136,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2803,Z5954,Z2803,Z2803⟩⟩,⟨⟨(R u108 Z606 108),Z4058,Z7311,(R u108 Z606 108)⟩,⟨(R u27 Z1397 27),Z4616,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2193 u44 44),Z5290,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2978 121),Z6204,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4192,Z7733,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1535,Z4912,Z1535,Z1535⟩,⟨Z2418,Z5452,Z2418,Z2418⟩,⟨(R Z3262 u128 128),(R (R (R Z6672 u46 46) u110 110) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R (R Z6895 u46 46) u110 110),(R u65 Z117 65)⟩,⟨(R u21 Z1044 21),Z4364,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1817,Z5073,Z1817,Z1817⟩,⟨(R u116 Z2683 116),Z5699,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z455,Z3784,(R (R Z7122 u46 46) u110 110),Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4508,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1987 101),Z5170,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2851,(R (R Z6005 u46 46) u110 110),Z2851,Z2851⟩⟩,⟨⟨Z647,Z4096,Z7374,Z647⟩,⟨(R u91 Z1429 91),Z4652,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2255 108),Z5337,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3074 u52 52),(R (R Z6377 u46 46) u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4228,Z7761,(R u80 (R u72 Z821 72) 80)⟩,⟨Z1551,Z4931,Z1551,Z1551⟩,⟨(R u108 Z2466 108),Z5507,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3319,(R Z6730 u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z6777,(R u65 Z22 65)⟩,⟨Z909,Z4270,(R (R Z7806 u46 46) u110 110),Z909⟩,⟨(R u91 Z1597 91),Z4985,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2563 u52 52),Z5572,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z186 72),Z3613,Z6992,(R u72 Z186 72)⟩,⟨(R u24 Z1109 24),(R Z4406 u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 Z1859 108),Z5101,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5750,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z509,Z3840,(R (R (R Z7162 u46 46) u110 110) u128 128),Z509⟩,⟨Z1353,Z4548,Z1353,Z1353⟩,⟨Z2064,Z5203,Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R Z6079 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z4134,Z7536,Z705⟩,⟨Z1503,Z4692,Z1503,Z1503⟩,⟨(R u108 Z2275 108),Z5398,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3150 121),Z6550,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R (R Z6842 u46 46) u110 110),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5011,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2584,Z5605,Z2584,Z2584⟩⟩,⟨⟨Z317,Z3668,Z7014,Z317⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4444,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1896 101),Z5119,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z5849 u56 56),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3879,(R (R Z7251 u46 46) u110 110),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z4584,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2145 108),Z5245,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R (R Z6146 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4168,(R (R Z7691 u46 46) u110 110),(R u80 Z753 80)⟩,⟨Z1519,Z4726,Z1519,Z1519⟩,⟨Z2386,Z5421,Z2386,Z2386⟩,⟨Z3211,(R (R Z6608 u46 46) u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R (R Z6871 u46 46) u110 110),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),Z4336,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1773,Z5058,Z1773,Z1773⟩,⟨(R u116 Z2627 116),Z5662,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3739,(R (R Z7062 u46 46) u110 110),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1199 u88 88),Z4480,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z1959 37),Z5145,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,Z5966,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z611 108),Z4066,(R Z7319 u128 128),(R u108 Z611 108)⟩,⟨(R u27 Z1401 27),Z4624,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2198 108),Z5296,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),Z6226,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4200,Z7739,(R u80 Z809 80)⟩,⟨Z1539,Z4916,Z1539,Z1539⟩,⟨Z2427,Z5461,Z2427,Z2427⟩,⟨Z3270,Z6704,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R Z6900 u128 128),(R u65 Z127 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4372,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1825,Z5077,Z1825,Z1825⟩,⟨(R u116 Z2687 116),Z5710,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z463,Z3792,Z7132,Z463⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4516,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1998 101),Z5176,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,Z6010,Z2856,Z2856⟩⟩,⟨⟨Z669,Z4104,(R (R Z7386 u46 46) u110 110),Z669⟩,⟨(R u21 Z1455 21),(R Z4660 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2259 108),Z5341,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3094 108),Z6390,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z830,(R Z4238 u56 56),(R (R Z7770 u46 46) u110 110),Z830⟩,⟨(R u27 Z1558 27),Z4939,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2488,Z5516,Z2488,Z2488⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,Z6750,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4248,(R (R Z7782 u46 46) u110 110),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z4949,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),Z5529,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z151,Z3575,(R (R Z6926 u46 46) u110 110),Z151⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4384,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z1848,Z5085,Z1848,Z1848⟩,⟨(R u116 Z2692 116),(R Z5734 u56 56),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z478,Z3816,(R (R Z7139 u46 46) u110 110),Z478⟩,⟨Z1328,Z4526,Z1328,Z1328⟩,⟨(R (R Z2033 u8 8) u38 38),Z5181,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u116 Z2891 116),Z6030,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z679,Z4114,Z7519,Z679⟩,⟨Z1476,Z4670,Z1476,Z1476⟩,⟨(R u108 Z2264 108),Z5352,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3112 57),Z6498,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z6798,(R u65 Z27 65)⟩,⟨Z924,Z4280,Z7815,Z924⟩,⟨(R u24 Z1621 24),Z4993,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2570 116),Z5584,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z247,Z3632,Z6999,Z247⟩,⟨Z1138,Z4416,Z1138,Z1138⟩,⟨(R u37 Z1880 37),Z5107,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5772,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3860,Z7174,(R u27 Z518 27)⟩,⟨(R u27 Z1364 27),Z4562,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2096 121),Z5227,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),Z6090,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4144,Z7543,(R Z722 u110 110)⟩,⟨Z1508,Z4704,Z1508,Z1508⟩,⟨(R u37 Z2294 37),Z5403,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,(R (R Z6577 u46 46) u110 110),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R (R Z6850 u46 46) u110 110),(R u1 Z43 1)⟩,⟨(R u27 Z956 27),Z4314,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1735 u38 38),Z5041,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z5615,Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3694,(R (R (R Z7026 u46 46) u110 110) u128 128),(R Z326 u5 5)⟩,⟨(R u24 Z1156 24),(R Z4456 u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z1902 101),Z5124,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2795,Z5866,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z592 80),Z3891,Z7269,(R u80 Z592 80)⟩,⟨(R u91 Z1389 91),Z4598,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2159 108),Z5255,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2955 57),(R Z6166 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4178,Z7702,(R u80 Z759 80)⟩,⟨Z1527,Z4905,Z1527,Z1527⟩,⟨Z2398,Z5430,Z2398,Z2398⟩,⟨Z3236,(R (R Z6655 u46 46) u110 110),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R Z6877 u128 128),(R u1 Z91 1)⟩,⟨(R Z1013 u52 52),Z4348,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1788,Z5065,Z1788,Z1788⟩,⟨(R u116 Z2675 116),Z5688,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,Z7087,(R u1 Z415 1)⟩,⟨(R u24 Z1212 24),Z4492,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z1970 37),(R Z5153 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),Z5992,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z630,Z4078,(R (R Z7356 u46 46) u110 110),Z630⟩,⟨(R u91 Z1422 91),Z4638,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2209,Z5310,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6269 u46 46) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4212,Z7746,(R u80 (R u72 Z814 72) 80)⟩,⟨Z1544,Z4923,Z1544,Z1544⟩,⟨Z2433,Z5480,Z2433,Z2433⟩,⟨Z3280,Z6721,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R (R Z6758 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z896,Z4256,Z7788,Z896⟩,⟨(R u91 Z1584 91),Z4968,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,(R Z5538 u56 56),Z2547,Z2547⟩⟩,⟨⟨(R Z163 u8 8),Z3589,(R (R Z6953 u46 46) u110 110),(R Z163 u8 8)⟩,⟨(R u21 Z1101 21),Z4392,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5090,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2696 116),(R Z5739 u56 56),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z491,Z3823,(R (R Z7146 u46 46) u110 110),Z491⟩,⟨Z1344,Z4534,Z1344,Z1344⟩,⟨(R u72 Z2047 72),(R Z5188 u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2917 57),Z6058,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4122,(R (R Z7525 u46 46) u110 110),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1495 u85 85),(R Z4678 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2268 108),Z5360,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3136 121),Z6536,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,Z6804,(R u65 Z31 65)⟩,⟨Z931,Z4290,(R (R Z7835 u46 46) u110 110),Z931⟩,⟨(R u80 Z1644 80),Z4997,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2577,Z5592,Z2577,Z2577⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3641,Z7004,(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4424,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1889 101),(R Z5111 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),Z5786,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3864,Z7205,(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),Z4570,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2112,Z5237,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z6114,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,Z4152,(R (R Z7554 u46 46) u110 110),Z739⟩,⟨Z1512,(R Z4712 u56 56),Z1512,Z1512⟩,⟨(R u101 Z2316 101),(R Z5413 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,Z6582,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z6855 u128 128),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4322,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,Z5048,Z1759,Z1759⟩,⟨(R Z2616 u52 52),Z5636,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3715,Z7034,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u21 Z1164 21),Z4464,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1934 101),Z5132,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,Z5872,Z2800,Z2800⟩⟩,⟨⟨(R u80 Z602 80),Z4054,(R (R (R Z7282 u46 46) u110 110) u128 128),(R u80 Z602 80)⟩,⟨Z1394,(R Z4608 u56 56),Z1394,Z1394⟩,⟨Z2181,Z5278,Z2181,Z2181⟩,⟨(R u121 Z2975 121),Z6194,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4186,(R (R Z7720 u46 46) u110 110),Z765⟩,⟨Z1531,Z4909,Z1531,Z1531⟩,⟨Z2407,Z5441,Z2407,Z2407⟩,⟨(R Z3258 u128 128),(R (R (R Z6669 u46 46) u110 110) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z6887,(R u1 Z101 1)⟩,⟨(R u116 Z1031 116),Z4358,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1813,(R Z5069 u56 56),Z1813,Z1813⟩,⟨(R u116 Z2680 116),Z5693,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,Z7093,(R u65 Z441 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4502,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u37 Z1974 37),Z5162,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2840,Z5997,Z2840,Z2840⟩⟩,⟨⟨(R Z642 u5 5),Z4086,Z7367,(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),Z4646,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),Z5329,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6364,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4222,(R (R Z7757 u46 46) u110 110),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1548,Z4928,Z1548,Z1548⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z5504 u56 56),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R Z3288 u56 56),Z6726,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,Z6771,(R u65 Z19 65)⟩,⟨Z904,Z4264,(R Z7796 u128 128),Z904⟩,⟨(R u91 Z1591 91),Z4980,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z5567,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z174 72),Z3596,Z6982,(R u72 Z174 72)⟩,⟨(R u24 Z1106 24),Z4400,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u116 Z1856 116),(R Z5098 u56 56),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2700,(R Z5747 u56 56),Z2700,Z2700⟩⟩,⟨⟨Z506,Z3833,(R (R Z7158 u46 46) u110 110),Z506⟩,⟨Z1350,Z4542,Z1350,Z1350⟩,⟨(R u72 Z2056 72),Z5192,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2925 57),Z6070,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4128,(R Z7530 u128 128),(R u80 Z700 80)⟩,⟨Z1500,Z4686,Z1500,Z1500⟩,⟨(R u108 Z2272 108),Z5370,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),(R (R Z6546 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z6833 u46 46) u110 110),Z35⟩,⟨Z935,(R Z4298 u56 56),(R (R (R Z7842 u46 46) u110 110) u128 128),Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5003,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2581 116),Z5599,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3658,(R (R Z7010 u46 46) u110 110),(R u72 Z289 72)⟩,⟨(R Z1147 u88 88),Z4436,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1893 101),Z5115,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,(R Z5834 u56 56),Z2771,Z2771⟩⟩,⟨⟨Z565,Z3874,Z7239,Z565⟩,⟨(R u91 Z1380 91),Z4578,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5241,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2947 57),Z6136,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4162,Z7559,(R Z749 u16 16)⟩,⟨Z1516,(R Z4720 u56 56),Z1516,Z1516⟩,⟨(R Z2325 u110 110),Z5417,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z6605 u46 46) u110 110),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z6861,(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4330,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,Z5055,Z1763,Z1763⟩,⟨(R u116 Z2623 116),(R Z5659 u56 56),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3721,Z7054,(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4472,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1941 101),Z5138,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,Z5955,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z607 108),Z4060,Z7312,(R u108 Z607 108)⟩,⟨(R u27 Z1398 27),Z4618,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2194 u44 44),Z5292,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z6209 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4194,(R (R Z7735 u46 46) u110 110),(R u80 Z806 80)⟩,⟨Z1536,Z4913,Z1536,Z1536⟩,⟨Z2420,Z5455,Z2420,Z2420⟩,⟨Z3265,Z6678,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,Z6896,(R u65 Z118 65)⟩,⟨(R u21 Z1053 21),Z4366,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1818,Z5074,Z1818,Z1818⟩,⟨(R u116 Z2684 116),Z5700,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z459,Z3786,Z7128,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4510,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1995 101),Z5173,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,(R (R Z6006 u46 46) u110 110),Z2853,Z2853⟩⟩,⟨⟨Z665,Z4098,(R Z7376 u128 128),Z665⟩,⟨Z1446,Z4654,Z1446,Z1446⟩,⟨(R u108 Z2256 108),Z5338,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6378 u46 46) u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z822 80),Z4230,Z7766,(R u80 Z822 80)⟩,⟨Z1552,Z4932,Z1552,Z1552⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5508,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3321,Z6732,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R Z6778 u128 128),(R u65 Z23 65)⟩,⟨Z910,Z4272,(R (R (R Z7807 u46 46) u110 110) u128 128),Z910⟩,⟨(R u91 Z1598 91),Z4986,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2564 u52 52),Z5578,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z191,Z3614,Z6993,Z191⟩,⟨(R u24 Z1110 24),(R Z4408 u56 56),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u116 Z1860 116),Z5102,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2712 37),Z5751,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z510,Z3841,Z7164,Z510⟩,⟨Z1355,Z4550,Z1355,Z1355⟩,⟨(R u57 Z2067 57),(R Z5204 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z6080 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4135,Z7537,(R u80 Z708 80)⟩,⟨Z1504,(R Z4696 u56 56),Z1504,Z1504⟩,⟨Z2276,(R Z5399 u56 56),Z2276,Z2276⟩,⟨Z3155,Z6562,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z6845,(R u1 Z39 1)⟩,⟨(R u27 Z945 27),Z4306,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5034,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,Z5606,Z2585,Z2585⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3670,(R Z7015 u128 128),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4446,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1897 101),Z5120,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2788,Z5850,Z2788,Z2788⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3880,Z7257,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4586,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2147 108),Z5248,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R (R Z6147 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4172,Z7694,(R u80 Z754 80)⟩,⟨Z1520,Z4728,Z1520,Z1520⟩,⟨Z2388,Z5424,Z2388,Z2388⟩,⟨Z3219,Z6610,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R Z6872 u46 46) u110 110),(R u65 Z71 65)⟩,⟨(R u24 Z995 24),Z4340,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1775,Z5059,Z1775,Z1775⟩,⟨(R u116 Z2630 116),Z5666,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3750,Z7065,(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1200 u85 85),Z4484,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1960 37),Z5146,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2827 u56 56),Z5974,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z618,Z4068,Z7343,Z618⟩,⟨(R u27 Z1402 27),Z4626,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2200 108),Z5298,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2998,Z6238,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z810 80),Z4202,(R Z7740 u128 128),(R u80 Z810 80)⟩,⟨Z1540,(R Z4917 u56 56),Z1540,Z1540⟩,⟨Z2429,Z5462,Z2429,Z2429⟩,⟨Z3271,(R Z6706 u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,Z6903,(R u65 Z129 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4376,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1831,Z5081,Z1831,Z1831⟩,⟨(R u116 Z2688 116),(R Z5713 u56 56),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z471,Z3810,Z7134,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4518,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1999 101),Z5177,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,Z6018,Z2857,Z2857⟩⟩,⟨⟨Z670,(R Z4106 u56 56),(R (R (R Z7387 u46 46) u110 110) u128 128),Z670⟩,⟨(R u21 Z1456 21),Z4662,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2260 108),Z5347,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6394,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4240 u56 56),Z7771,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),Z4940,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),Z5518,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,(R (R Z6742 u46 46) u110 110),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z6754,(R u1 Z7 1)⟩,⟨Z883,Z4250,(R (R Z7784 u46 46) u110 110),Z883⟩,⟨(R u27 Z1570 27),(R Z4962 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),Z5530,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z155,Z3577,Z6948,Z155⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4386,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u108 Z1849 108),Z5086,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2693 116),Z5735,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z481,Z3817,Z7140,Z481⟩,⟨Z1329,Z4528,Z1329,Z1329⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5184,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u116 Z2897 116),Z6034,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z688,Z4116,Z7520,Z688⟩,⟨Z1483,Z4672,Z1483,Z1483⟩,⟨(R u108 Z2265 108),Z5357,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3117 57),(R (R Z6509 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R (R Z6800 u46 46) u110 110),(R u65 Z28 65)⟩,⟨Z926,Z4284,(R Z7816 u128 128),Z926⟩,⟨(R u24 Z1624 24),Z4994,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u116 Z2571 116),Z5587,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3633,(R Z7000 u128 128),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1139,Z4418,Z1139,Z1139⟩,⟨(R u37 Z1883 37),Z5108,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),Z5773,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z520 27),Z3861,(R (R Z7182 u46 46) u110 110),(R u27 Z520 27)⟩,⟨(R u27 Z1365 27),Z4564,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2100 121),Z5228,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z6094,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,Z4146,Z7544,Z724⟩,⟨Z1509,Z4706,Z1509,Z1509⟩,⟨(R u37 Z2296 37),Z5406,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3179 u46 46),(R (R Z6578 u46 46) u110 110),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z6851,(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4316,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z5042,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,Z5616,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z334 72),Z3696,Z7028,(R u72 Z334 72)⟩,⟨(R u24 Z1157 24),Z4458,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z1903 101),Z5125,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2796,(R Z5869 u56 56),Z2796,Z2796⟩⟩,⟨⟨Z593,Z4050,(R (R Z7278 u46 46) u110 110),Z593⟩,⟨(R u91 Z1390 91),Z4600,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2163,Z5256,Z2163,Z2163⟩,⟨(R u57 Z2956 57),Z6170,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4180,Z7703,(R u80 Z760 80)⟩,⟨Z1528,Z4906,Z1528,Z1528⟩,⟨Z2401,Z5431,Z2401,Z2401⟩,⟨Z3251,(R (R Z6662 u46 46) u110 110),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,Z6881,(R u1 Z92 1)⟩,⟨(R u116 Z1019 116),Z4352,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1789,Z5066,Z1789,Z1789⟩,⟨(R u116 Z2677 116),(R Z5689 u56 56),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3763,(R (R Z7089 u46 46) u110 110),(R u1 Z417 1)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4496,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u37 Z1971 37),Z5155,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2834,Z5993,Z2834,Z2834⟩⟩,⟨⟨Z634,Z4080,Z7359,Z634⟩,⟨(R u91 Z1423 91),Z4640,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,(R Z5323 u56 56),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6282,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4214,(R Z7747 u128 128),(R u80 Z815 80)⟩,⟨Z1545,Z4924,Z1545,Z1545⟩,⟨Z2434,(R Z5490 u56 56),Z2434,Z2434⟩,⟨Z3283,Z6722,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z6765,(R u1 Z15 1)⟩,⟨Z898,Z4258,Z7789,Z898⟩,⟨(R u91 Z1585 91),Z4972,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2548,Z5540,Z2548,Z2548⟩⟩,⟨⟨(R Z164 u8 8),Z3591,Z6954,(R Z164 u8 8)⟩,⟨(R u21 Z1102 21),Z4394,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z1853 108),Z5091,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2697 116),(R Z5743 u56 56),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z497,Z3824,Z7147,Z497⟩,⟨Z1345,Z4536,Z1345,Z1345⟩,⟨(R u72 Z2052 72),(R Z5189 u56 56),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2918 57),Z6062,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4123,Z7526,(R (R Z697 u16 16) u46 46)⟩,⟨Z1496,(R Z4680 u56 56),Z1496,Z1496⟩,⟨(R u108 Z2269 108),Z5361,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3137 121),Z6538,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R Z6805 u128 128),(R u65 Z32 65)⟩,⟨Z932,Z4292,(R (R (R Z7836 u46 46) u110 110) u128 128),Z932⟩,⟨(R (R Z1654 u88 88) u128 128),Z4999,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2578 116),Z5593,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u72 Z284 72),Z3642,Z7006,(R u72 Z284 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4426,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1890 101),Z5112,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),Z5787,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3866,(R (R Z7209 u46 46) u110 110),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z4572,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2117,Z5238,Z2117,Z2117⟩,⟨(R u121 Z2944 121),Z6126,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z742,Z4154,(R (R Z7555 u46 46) u110 110),Z742⟩,⟨Z1513,(R Z4714 u56 56),Z1513,Z1513⟩,⟨(R u101 Z2317 101),(R Z5414 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3202,Z6590,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R (R Z6857 u46 46) u110 110),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4324,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z5049,Z1760,Z1760⟩,⟨(R Z2618 u52 52),Z5644,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z383 72),Z3716,(R Z7035 u128 128),(R u72 Z383 72)⟩,⟨Z1193,Z4466,Z1193,Z1193⟩,⟨(R u101 Z1935 101),Z5133,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2801,Z5879,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z603 80),Z4055,Z7309,(R u80 Z603 80)⟩,⟨(R u27 Z1395 27),Z4610,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2185,Z5285,Z2185,Z2185⟩,⟨(R u121 Z2976 121),Z6198,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4188,(R (R Z7721 u46 46) u110 110),Z770⟩,⟨Z1533,Z4910,Z1533,Z1533⟩,⟨Z2408,Z5442,Z2408,Z2408⟩,⟨(R Z3259 u128 128),(R (R (R Z6670 u46 46) u110 110) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,Z6891,(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),Z4360,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1814,Z5070,Z1814,Z1814⟩,⟨(R u116 Z2681 116),Z5695,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7118,(R u65 Z443 65)⟩,⟨Z1254,Z4504,Z1254,Z1254⟩,⟨(R u101 Z1985 101),Z5163,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2841,Z5998,Z2841,Z2841⟩⟩,⟨⟨(R Z643 u5 5),Z4088,(R (R Z7371 u46 46) u110 110),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),Z4648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),Z5333,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,Z6366,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z819 80),Z4224,(R (R (R Z7758 u46 46) u110 110) u128 128),(R u80 Z819 80)⟩,⟨Z1549,Z4929,Z1549,Z1549⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z5505 u56 56),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨(R Z3289 u56 56),Z6728,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R (R Z6773 u46 46) u110 110),(R u65 Z20 65)⟩,⟨Z906,Z4266,(R (R Z7803 u46 46) u110 110),Z906⟩,⟨(R u91 Z1592 91),Z4983,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,(R Z5568 u56 56),Z2561,Z2561⟩⟩,⟨⟨(R u72 Z180 72),Z3602,Z6983,(R u72 Z180 72)⟩,⟨(R u24 Z1107 24),Z4402,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z5099,Z1857,Z1857⟩,⟨(R u37 Z2703 37),(R Z5748 u56 56),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z507,Z3835,(R (R Z7160 u46 46) u110 110),Z507⟩,⟨Z1351,Z4544,Z1351,Z1351⟩,⟨(R u72 Z2057 72),Z5195,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2926 57),(R (R Z6077 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z702,Z4130,Z7531,Z702⟩,⟨Z1501,Z4688,Z1501,Z1501⟩,⟨(R u108 Z2273 108),Z5371,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3144 121),(R (R Z6547 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z6837,(R u1 Z36 1)⟩,⟨Z936,(R Z4300 u56 56),Z7846,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5005,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2582 116),Z5601,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z298,Z3661,Z7011,Z298⟩,⟨Z1148,Z4440,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z5116,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z5847 u56 56),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z567,Z3875,(R (R Z7242 u46 46) u110 110),Z567⟩,⟨(R u91 Z1381 91),Z4580,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2141 u44 44),Z5242,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2948 57),Z6138,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4164,Z7564,(R u80 Z751 80)⟩,⟨Z1517,Z4722,Z1517,Z1517⟩,⟨Z2382,Z5418,Z2382,Z2382⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z6606 u46 46) u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R Z6862 u128 128),(R u65 Z68 65)⟩,⟨Z985,Z4332,Z985,Z985⟩,⟨Z1765,Z5056,Z1765,Z1765⟩,⟨(R u116 Z2624 116),Z5660,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3722,Z7059,(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4474,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z1957 u110 110),Z5139,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨Z2805,Z5958,Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4062,(R (R Z7314 u46 46) u110 110),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1399 27),Z4620,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2195 u44 44),Z5293,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z6211 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4196,Z7736,(R u80 Z807 80)⟩,⟨Z1537,Z4914,Z1537,Z1537⟩,⟨Z2424,Z5457,Z2424,Z2424⟩,⟨Z3267,Z6682,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z6898,(R u65 Z125 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4368,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1819,Z5075,Z1819,Z1819⟩,⟨(R u116 Z2685 116),Z5705,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z460,Z3789,Z7129,Z460⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4512,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1996 101),(R Z5174 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,(R (R Z6007 u46 46) u110 110),Z2854,Z2854⟩⟩,⟨⟨Z666,Z4100,(R (R Z7383 u46 46) u110 110),Z666⟩,⟨Z1447,Z4656,Z1447,Z1447⟩,⟨(R u108 Z2257 108),Z5339,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6380 u46 46) u110 110),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4232,(R Z7767 u128 128),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,Z4934,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z5509,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3322,Z6734,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z6795,(R u65 Z24 65)⟩,⟨Z914,Z4274,Z7809,Z914⟩,⟨Z1603,Z4988,Z1603,Z1603⟩,⟨(R Z2565 u52 52),Z5579,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3616,(R (R Z6995 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1111 24),Z4410,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5103,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 Z2714 37),Z5752,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z511,Z3854,Z7165,Z511⟩,⟨Z1356,Z4552,Z1356,Z1356⟩,⟨(R u57 Z2070 57),Z5205,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),Z6082,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4136,(R Z7538 u128 128),(R u80 Z709 80)⟩,⟨Z1505,Z4698,Z1505,Z1505⟩,⟨(R u37 Z2287 37),Z5400,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3158,Z6564,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z6846,(R u1 Z40 1)⟩,⟨(R u27 Z947 27),Z4308,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1712,Z5036,Z1712,Z1712⟩,⟨Z2586,Z5607,Z2586,Z2586⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3689,(R (R Z7022 u46 46) u110 110),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4448,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1898 101),Z5121,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2790,Z5851,Z2790,Z2790⟩⟩,⟨⟨(R Z589 u44 44),Z3881,(R (R Z7259 u46 46) u110 110),(R Z589 u44 44)⟩,⟨(R u91 Z1385 91),Z4588,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2152,Z5251,Z2152,Z2152⟩,⟨(R u57 Z2952 57),Z6150,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4174 u56 56),Z7695,(R u80 Z755 80)⟩,⟨Z1521,Z4730,Z1521,Z1521⟩,⟨Z2389,Z5425,Z2389,Z2389⟩,⟨Z3221,Z6618,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z88,Z3514,(R (R (R Z6873 u46 46) u110 110) u128 128),Z88⟩,⟨(R u24 Z1000 24),Z4342,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1785,Z5060,Z1785,Z1785⟩,⟨Z2639,Z5667,Z2639,Z2639⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3756,Z7084,(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1202 24),Z4486,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z1961 37),Z5147,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2828 u56 56),Z5986,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z621,Z4072,(R (R Z7347 u46 46) u110 110),Z621⟩,⟨(R u27 Z1403 27),Z4628,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2201 108),Z5300,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6250,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4204,(R (R Z7742 u46 46) u110 110),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1541,Z4918,Z1541,Z1541⟩,⟨Z2430,Z5463,Z2430,Z2430⟩,⟨Z3274,(R Z6710 u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,Z6908,(R u65 Z130 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4378,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5082,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2689 116),Z5715,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z472,Z3811,Z7135,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4520,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2000 101),Z5178,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z6020,Z2858,Z2858⟩⟩,⟨⟨Z671,(R Z4108 u56 56),Z7512,Z671⟩,⟨(R u21 Z1461 21),Z4664,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2261 108),(R Z5348 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R Z6398 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4242,Z7773,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1560 27),Z4945,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2497 57),Z5519,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3331,Z6743,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38212 ok38212)
