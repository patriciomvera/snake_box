import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755302262030364) (lf 57349) (lf 57349)) (node (lf 855771900802154638) (lf 140746884644876) (lf 855771900802154638) (lf 855771900802154638)) (lf 8523341883) (lf 9298240007368016167116)) (node (node (lf 110512261243017) (lf 6346436651858344083484) (lf 110512261243017) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 87971265249306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12175328519692063621130) (lf 8523833435)) (node (node (lf 46731190509587) (lf 9372080982320913285148) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 129755526299716) (lf 15906250925) (lf 15906250925)) (lf 14430150857) (lf 9482770506747171569856)) (node (node (lf 102814874558611) (lf 107761266884616) (lf 102814874558611) (lf 102814874558611)) (lf 134702322458773) (lf 17248821409) (lf 3195205))) (node (node (node (lf 1089541) (lf 131952670801960) (lf 1089541) (lf 1089541)) (node (lf 106113677910161) (lf 8117306060842591354894) (lf 106113677910161) (lf 106113677910161)) (lf 8657575985) (lf 9372026984762365821102)) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419399) (lf 90170691190816) (lf 11745419399) (lf 11745419399)) (lf 909391) (lf 114852675792889672658419804)) (node (node (lf 7822122132367603810436) (lf 9297969755648862617644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 1949806) (lf 12819243183) (lf 12819243183)) (lf 15101141145) (lf 3260685)) (node (node (lf 15944730714125) (lf 8117206980551277395980) (lf 15944730714125) (lf 15944730714125)) (lf 4362543145) (lf 130307497681061) (lf 3424599))) (node (node (node (lf 11074117765) (lf 1116994971833925690) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 129751902421006) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 2056419)) (node (node (lf 927837191354318991) (lf 7379535384781250838556) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716705222821) (lf 130852622024736) (lf 101716705222821) (lf 101716705222821)) (lf 14295916691) (lf 141304358887615)) (node (node (lf 14429642887) (lf 9298167918430513791028) (lf 14429642887) (lf 14429642887)) (lf 26941189365801) (lf 1126020867820241050) (lf 3195163)) (node (node (lf 88521223397525) (lf 84671790792716) (lf 88521223397525) (lf 88521223397525)) (lf 4228341787) (lf 130857387704486) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1144037460319125600) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608580) (lf 96766955749396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 117661570236550) (lf 16980549813)) (node (node (lf 792721505079378056) (lf 9371900838335818137628) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128655344124076) (lf 107763951239216) (lf 128655344124076) (lf 128655344124076)) (lf 121510330785989) (lf 70926620958785)) (node (node (lf 88520954912905) (lf 1135039062794535012) (lf 88520954912905) (lf 88520954912905)) (lf 132503030833321) (lf 139103053766813) (lf 3211569)) (node (node (lf 18144022454295) (lf 8707655913298387664908) (lf 18144022454295) (lf 18144022454295)) (lf 4362510381) (lf 1639378441399517284) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 1008892088102420508) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 81373390077966) (lf 53328528793625) (lf 53328528793625)) (lf 12953575599) (lf 9298226494919463764140)) (node (node (lf 7379454317793297612932) (lf 1080956280014962716) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412526040113556504708) (lf 96767358402586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794255) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 6641602578033813061672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390243469) (lf 130855037943876) (lf 97318390243469) (lf 97318390243469)) (lf 16711950551) (lf 3162371)) (node (node (lf 120409073901723) (lf 120955406614536) (lf 120409073901723) (lf 120409073901723)) (lf 1098979476296204436) (lf 6778806307) (lf 3342661))) (node (node (node (lf 4630585349) (lf 837764098355052588) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893777) (lf 8117360104038119899150) (lf 106113677893777) (lf 106113677893777)) (lf 141300197744817) (lf 141303419363505)) (node (node (lf 918828891648401540) (lf 7822203199355556839452) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 107762877497376) (lf 1384489) (lf 1384489)) (lf 1695887) (lf 141304224719085)) (node (node (lf 7822230220957885309060) (lf 1080969475228434476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 140753327095916) (lf 131403519221927) (lf 131403519221927)) (lf 1117015867253227672) (lf 3211535)) (node (node (lf 51129237069837) (lf 5682263784414951669772) (lf 51129237069837) (lf 51129237069837)) (lf 12953526453) (lf 130307497435301) (lf 3277149))) (node (node (node (lf 13221798021) (lf 1116998270368809024) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 8117261028144852451348) (lf 15235063971) (lf 15235063971)) (lf 11953940559313576148996) (lf 2007157)) (node (node (lf 97316511015053) (lf 1080966175619760156) (lf 97316511015053) (lf 97316511015053)) (node (lf 6789194545579406164104) (lf 96768029491236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 981902380739747986) (lf 140754603163838)) (node (node (lf 18143619751945) (lf 1080973874617188416) (lf 18143619751945) (lf 18143619751945)) (lf 1369129474381430824) (lf 51133398294557) (lf 3211553)) (node (node (lf 121506572230805) (lf 8117288045344570212364) (lf 121506572230805) (lf 121506572230805)) (lf 16845856923) (lf 8255299691) (lf 3162479))) (node (node (node (lf 1122313) (lf 139654084034686) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 120956211920916) (lf 99517413499043) (lf 99517413499043)) (lf 1646665) (lf 9298276040562678857908)) (node (node (lf 5570207763) (lf 9150593952646429409308) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 8707854091473201627184) (lf 3288703013) (lf 3288703013)) (lf 16443482325) (lf 141304359002305)) (node (node (lf 10268876937) (lf 76974940848136) (lf 10268876937) (lf 10268876937)) (lf 132504104607913) (lf 9298167940976811344028) (lf 3359031)) (node (node (lf 10551816850933027127318) (lf 9445615748240659480588) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8389140525) (lf 1639378441399468076) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134992877669023772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 84671925010446) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12819325087) (lf 13503516619794991923246)) (node (node (lf 122891) (lf 6641602571436743295004) (lf 122891) (lf 122891)) (node (lf 3154452519) (lf 120956614574106) (lf 3154452519) (lf 3154452519)) (lf 14832738501) (lf 17114816699)) (node (node (lf 99516071190675) (lf 8265096200508301541416) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 129757136912476) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16711868569) (lf 3383707)) (node (node (lf 981886983952629915) (lf 140746616209416) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515687) (lf 15504007331) (lf 3178833))) (node (node (node (lf 2483200005) (lf 1135001673762045996) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454617) (lf 107761669537806) (lf 123708011454617) (lf 123708011454617)) (lf 141300197695649) (lf 140753663541424)) (node (node (lf 9961593097067773902854) (lf 9150368772665060474908) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786647049) (lf 8707854082677108604960) (lf 26940786647049) (lf 26940786647049)) (lf 184724396556360) (lf 1153060609606975708)) (node (node (lf 5838725143) (lf 1080989266438029356) (lf 5838725143) (lf 5838725143)) (lf 16040452263) (lf 1794139) (lf 3391763)) (node (node (lf 51129505521685) (lf 81373255860236) (lf 51129505521685) (lf 51129505521685)) (lf 12953526441) (lf 1062975421309026468) (lf 3440993))) (node (node (node (lf 2617319431) (lf 1135017066924834888) (lf 2617319431) (lf 2617319431)) (node (lf 24741763391523) (lf 87970862596116) (lf 24741763391523) (lf 24741763391523)) (lf 954875284611965060) (lf 8389566565)) (node (node (lf 88520417976457) (lf 1080969474154692636) (lf 88520417976457) (lf 88520417976457)) (node (lf 828759099802173576) (lf 120957285662756) (lf 828759099802173576) (lf 828759099802173576)) (lf 64327672045637) (lf 70927023841401)) (node (node (lf 10330428900450345598996) (lf 1135039060378615872) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106114751783081) (lf 68725718556701) (lf 3227941)) (node (node (lf 121506840682637) (lf 8117306059743079727116) (lf 121506840682637) (lf 121506840682637)) (lf 4362559517) (lf 1941739) (lf 3473779))) (node (node (node (lf 9740205143286557491204) (lf 1080973871932833816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905692598437) (lf 1212436) (lf 125905692598437) (lf 125905692598437)) (lf 13490495625) (lf 206716776947768)) (node (node (lf 10403094675) (lf 9150611967044938924060) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 129754184122416) (lf 7315267629) (lf 7315267629)) (lf 134705007206597) (lf 141304224751809)) (node (node (lf 12416458905) (lf 81372987424776) (lf 12416458905) (lf 12416458905)) (lf 8855234388183685070992) (lf 1843297) (lf 3522871)) (node (node (lf 88521357582479) (lf 8781641047976964751372) (lf 88521357582479) (lf 88521357582479)) (lf 8389042205) (lf 132507057823949) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 774711504548495400) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 87970459942926) (lf 88521357631633) (lf 88521357631633)) (lf 17114325151) (lf 140203907735727)) (node (node (lf 1206988890263601156) (lf 7822194192156302082076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 130852219371546) (lf 11342766215) (lf 11342766215)) (lf 14832738445) (lf 70926889492573)) (node (node (lf 99516071190661) (lf 1080989266169593896) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026184060943) (lf 130856648556636) (lf 61026184060943) (lf 61026184060943)) (lf 16711852233) (lf 3326217)) (node (node (lf 18143888236565) (lf 9445804897225986129928) (lf 18143888236565) (lf 18143888236565)) (lf 1368215) (lf 64328745918533) (lf 3293521))) (node (node (node (lf 10000343173) (lf 1135006071808557108) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 1163278) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1153027620231119008) (lf 1666398940121808978)) (node (node (lf 113811198713999) (lf 7084360458003596869660) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920724719606218145800) (lf 129753110380576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5839167571) (lf 2089087)) (node (node (lf 10671546515) (lf 1080966177230372916) (lf 10671546515) (lf 10671546515)) (lf 131403384938639) (lf 16846135515) (lf 3326229)) (node (node (lf 1946329101) (lf 5903651734897633214476) (lf 1946329101) (lf 1946329101)) (lf 16711622825) (lf 196819964190818) (lf 3457381))) (node (node (node (lf 10134560903) (lf 1026943870007279712) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 90169885884436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15503909065) (lf 16712114405)) (node (node (lf 6493974569610265067656) (lf 8412670146501176623132) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12550774947) (lf 140748495257636) (lf 12550774947) (lf 12550774947)) (lf 12544308438262509764628) (lf 70927023808577)) (node (node (lf 10268893333) (lf 1080989269927690336) (lf 10268893333) (lf 10268893333)) (lf 132504104607919) (lf 12839492372788973043740) (lf 3408169)) (node (node (lf 990879889489084556) (lf 9445471633052583362572) (lf 990879889489084556) (lf 990879889489084556)) (lf 8389091381) (lf 1925347) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 8264852999531353325596) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517413499013) (lf 129752305074196) (lf 99517413499013) (lf 99517413499013)) (lf 745551) (lf 140754200461496)) (node (node (lf 945840594210685075) (lf 1135039057962696732) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 59926403915789) (lf 120959433146436) (lf 59926403915789) (lf 59926403915789)) (lf 1761491) (lf 141303956119745)) (node (node (lf 85231410240267290920763402) (lf 90169080578056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1482805) (lf 1585337444088905760) (lf 3326269)) (node (node (lf 7010483411371519295630) (lf 130851279847436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 11658900736126092673052) (lf 132507057627309) (lf 756690508969213980))))) (node (node (node (node (node (lf 155653) (lf 864776900026302492) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 9445804899425009385484) (lf 855771350710796430) (lf 855771350710796430)) (lf 4228243487) (lf 9298240007368016167084)) (node (node (lf 6198790635083801870468) (lf 6862945485923151052828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855906) (lf 87971265249306) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1695949) (lf 8523833403)) (node (node (lf 46731190542357) (lf 8412490003615593103390) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611185293) (lf 130855037943876) (lf 11611185293) (lf 11611185293)) (lf 16711868629) (lf 9482770506746634698944)) (node (node (lf 120407060603027) (lf 107761266884616) (lf 120407060603027) (lf 120407060603027)) (lf 101167217803412) (lf 140752589652128) (lf 3227973))) (node (node (node (lf 872488965) (lf 1134999474738790440) (lf 872488965) (lf 872488965)) (node (lf 123705863954577) (lf 90169483231246) (lf 123705863954577) (lf 123705863954577)) (lf 8657575969) (lf 9372022478413690945710)) (node (node (lf 112711552868493) (lf 9297933718055750565916) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 96767761055776) (lf 15503581351) (lf 15503581351)) (lf 647183) (lf 141304224768237)) (node (node (lf 7822230220957885309074) (lf 7084387488397454164012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702671) (lf 2097280) (lf 11879702671) (lf 11879702671)) (lf 16711753881) (lf 3293453)) (node (node (lf 1946378261) (lf 78074720927756) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 125909316706469) (lf 3490139))) (node (node (node (lf 13221601413) (lf 1135009370343440442) (lf 13221601413) (lf 13221601413)) (node (lf 2617548835) (lf 130851414065166) (lf 2617548835) (lf 2617548835)) (lf 55531042054213) (lf 2056403)) (node (node (lf 927837191354310790) (lf 7822257242551085383708) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121808009) (lf 140748226822176) (lf 97318121808009) (lf 97318121808009)) (lf 14698602707) (lf 140204578824383)) (node (node (lf 7895918115861830975622) (lf 8265006138411358617658) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416605737) (lf 1810525) (lf 3277083)) (node (node (lf 88521223397517) (lf 84671790792716) (lf 88521223397517) (lf 88521223397517)) (lf 1414197357364863002) (lf 1925227) (lf 3260781))) (node (node (node (lf 1171591) (lf 131956697333860) (lf 1171591) (lf 1171591)) (node (lf 95119098552483) (lf 8117450179329202356244) (lf 95119098552483) (lf 95119098552483)) (lf 126457663258758) (lf 16443547861)) (node (node (lf 792721505079361672) (lf 9298122869240100470812) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 128655344107682) (lf 107763951239216) (lf 128655344107682) (lf 128655344107682)) (lf 121510330785941) (lf 141304359002361)) (node (node (lf 101715631349909) (lf 1135043461646352504) (lf 101715631349909) (lf 101715631349909)) (lf 106114751766673) (lf 139103053717661) (lf 3309873)) (node (node (lf 18144022454287) (lf 107761535320076) (lf 18144022454287) (lf 18144022454287)) (lf 4362510365) (lf 1639370194860933164) (lf 3506553)))) (node (node (node (node (lf 286727) (lf 1026906486611935260) (lf 286727) (lf 286727)) (node (lf 53330676293663) (lf 81373390077966) (lf 53330676293663) (lf 53330676293663)) (lf 12953575583) (lf 9298240007367613317292)) (node (node (lf 7379454317793767399558) (lf 9297915703657241051164) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8412526040113757855876) (lf 107762474844186) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1925327) (lf 16980598971)) (node (node (lf 83418980840616371656237074) (lf 7379472340983537303592) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304007577765) (lf 140750642741316) (lf 130304007577765) (lf 130304007577765)) (lf 15101255833) (lf 3195139)) (node (node (lf 120409073868947) (lf 1114120) (lf 120409073868947) (lf 120409073868947)) (lf 134152566636692) (lf 15504023779) (lf 3490121))) (node (node (node (lf 1409392645) (lf 864785696119324716) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 96766553096206) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744801) (lf 141303419347121)) (node (node (lf 918828892453732493) (lf 7895990175650529263644) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663461) (lf 107762877497376) (lf 26940786663461) (lf 26940786663461)) (lf 16040714383) (lf 141304224719069)) (node (node (lf 1677910035) (lf 9298023798844391161900) (lf 1677910035) (lf 1677910035)) (node (lf 131404458762415) (lf 140753461313646) (lf 131404458762415) (lf 131404458762415)) (lf 1117010369560772760) (lf 3244303)) (node (node (lf 6241361947) (lf 7231790286609372577804) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 134705543946405) (lf 3293533))) (node (node (node (lf 7231862348606289805445) (lf 1135012668878323776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 84672327663636) (lf 1368227) (lf 1368227)) (lf 11953940565910645915652) (lf 8121131109)) (node (node (lf 88520417992841) (lf 9150422815860589019164) (lf 88520417992841) (lf 88520417992841)) (node (lf 828759099802173604) (lf 8707655926492527198244) (lf 828759099802173604) (lf 828759099802173604)) (lf 1744981) (lf 140754603065534)) (node (node (lf 31338296188949) (lf 1080987068756918336) (lf 31338296188949) (lf 31338296188949)) (lf 1369129474381414440) (lf 68725987057749) (lf 3277089)) (node (node (lf 121506572230797) (lf 87970325725196) (lf 121506572230797) (lf 121506572230797)) (lf 137451705688218) (lf 16040960235) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 1135043455203901560) (lf 40134925950981) (lf 40134925950981)) (node (lf 125906229436579) (lf 120956211920916) (lf 125906229436579) (lf 125906229436579)) (lf 4899512329) (lf 206716776947828)) (node (node (lf 1812127763) (lf 9298167905236374257692) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 1441840) (lf 26941055082509) (lf 26941055082509)) (lf 14832803989) (lf 141304358904033)) (node (node (lf 12416393365) (lf 76974940848136) (lf 12416393365) (lf 12416393365)) (lf 132503030800529) (lf 9298167940976811278492) (lf 3408183)) (node (node (lf 88521357615255) (lf 120955675049996) (lf 88521357615255) (lf 88521357615255)) (lf 8389140509) (lf 132507057873125) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1144000076923781148) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652056) (lf 8781343811501069385742) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 17114325179) (lf 13503584176538449985582)) (node (node (lf 221195) (lf 6862963500321660567580) (lf 221195) (lf 221195)) (node (lf 6912548903) (lf 9445723842328297963546) (lf 6912548903) (lf 6912548903)) (lf 15906480325) (lf 16846119099)) (node (node (lf 99516339626131) (lf 9298113868637915480104) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 130856648556636) (lf 1433647) (lf 1433647)) (lf 15101239497) (lf 3178761)) (node (node (lf 981886983818403986) (lf 129751499767816) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515671) (lf 1053968771944571042) (lf 3211601))) (node (node (node (lf 4630683653) (lf 131953073455150) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 120955809267726) (lf 123708011454609) (lf 123708011454609)) (lf 141300197630113) (lf 140753663525040)) (node (node (lf 9961593105863866925062) (lf 9297942725255005323292) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31338833158153) (lf 8781641058972081029152) (lf 31338833158153) (lf 31338833158153)) (lf 22549217352) (lf 1153060609606910172)) (node (node (lf 10268893331) (lf 1135039059036438572) (lf 10268893331) (lf 10268893331)) (lf 12819226767) (lf 6241869851) (lf 3195157)) (node (node (lf 2214830093) (lf 8707529812508821061644) (lf 2214830093) (lf 2214830093)) (lf 12953526425) (lf 1099004218327990436) (lf 3490145))) (node (node (node (lf 1543626759) (lf 1026937272937513044) (lf 1543626759) (lf 1543626759)) (node (lf 55528088969251) (lf 8707583860102396117012) (lf 55528088969251) (lf 55528088969251)) (lf 1026932878649892996) (lf 8389566549)) (node (node (lf 97316510998665) (lf 1080973872201269276) (lf 97316510998665) (lf 97316510998665)) (node (lf 828759099802157192) (lf 8781641061171104284708) (lf 828759099802157192) (lf 828759099802157192)) (lf 51132995510293) (lf 70927023841377)) (node (node (lf 10330428900450345598984) (lf 1144046259633373248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 97318524493969) (lf 12839492374438441861204) (lf 3309861)) (node (node (lf 121506572181645) (lf 90169349013516) (lf 121506572181645) (lf 121506572181645)) (lf 8389140539) (lf 16040943843) (lf 3506547))) (node (node (node (lf 9740205152082650513412) (lf 1080987066072563736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517145063557) (lf 129752305074196) (lf 99517145063557) (lf 99517145063557)) (lf 1646729) (lf 17249018101)) (node (node (lf 14161191059) (lf 9298185919634883772444) (lf 14161191059) (lf 14161191059)) (node (lf 59926672416781) (lf 130853695766576) (lf 59926672416781) (lf 59926672416781)) (lf 121510330671253) (lf 141304224686273)) (node (node (lf 12416393353) (lf 81372987424776) (lf 12416393353) (lf 12416393353)) (lf 8855301943827497320592) (lf 8657838173) (lf 3359035)) (node (node (lf 105014166282383) (lf 9445723834631716569100) (lf 105014166282383) (lf 105014166282383)) (lf 8388976669) (lf 132507057823917) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 837761899331797032) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 87970459942926) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588751483038) (lf 140203773452463)) (node (node (lf 1206988891270258698) (lf 8264916049926136627228) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 129752707727386) (lf 15503532199) (lf 15503532199)) (lf 15906480269) (lf 8658067565)) (node (node (lf 117110136316053) (lf 6862999537914772619308) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049777679) (lf 140752253354076) (lf 61026049777679) (lf 61026049777679)) (lf 14295834777) (lf 3178765)) (node (node (lf 18143888236557) (lf 5460875833932270125068) (lf 18143888236557) (lf 18143888236557)) (lf 104465954029718) (lf 59930162274341) (lf 3342673))) (node (node (node (lf 11074084997) (lf 954865385248292922) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 129751902421006) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1153027620231053472) (lf 2056437)) (node (node (lf 783713206245908614) (lf 1080962877084827676) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318121824421) (lf 130852622024736) (lf 97318121824421) (lf 97318121824421)) (lf 6107603027) (lf 1720445434923532398)) (node (node (lf 14429642899) (lf 9297996781644673400884) (lf 14429642899) (lf 14429642899)) (lf 131404458745999) (lf 14832853147) (lf 3375385)) (node (node (lf 51129237020685) (lf 6051225687487578062860) (lf 51129237020685) (lf 51129237020685)) (lf 16711622809) (lf 196819494387750) (lf 3457383))) (node (node (node (lf 11208302727) (lf 131956428898400) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 90169885884436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 15503794311) (lf 16712114357)) (node (node (lf 720655664502898824) (lf 1080980469271134236) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15772115117) (lf 129753378816036) (lf 15772115117) (lf 15772115117)) (lf 14832804051) (lf 70927023611969)) (node (node (lf 88520954929289) (lf 1117024664016584800) (lf 88520954929289) (lf 88520954929289)) (lf 132503030849681) (lf 12839492374438441811996) (lf 3457321)) (node (node (lf 990878240020267148) (lf 7231916387398939181068) (lf 990878240020267148) (lf 990878240020267148)) (lf 3959791645) (lf 2056427) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 8412426952121298173980) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229502117) (lf 130851816718356) (lf 125906229502117) (lf 125906229502117)) (lf 876623) (lf 8523849851)) (node (node (lf 1220629) (lf 1144046257217454108) (lf 1220629) (lf 1220629)) (node (lf 7315234829) (lf 8707854102468317904964) (lf 7315234829) (lf 7315234829)) (lf 1761431) (lf 141303419248833)) (node (node (lf 85232590831888008332066826) (lf 90169080578056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 3557072917) (lf 17248821469) (lf 3350935)) (node (node (lf 720663361889681550) (lf 140746884644876) (lf 720663361889681550) (lf 720663361889681550)) (lf 1564735) (lf 139104127590605) (lf 774704907478728732))))) (node (node (node (node (node (lf 286725) (lf 900805697045331996) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 5682263785514463297550) (lf 1318945) (lf 1318945)) (lf 8523341855) (lf 8855504637150434525356)) (node (node (lf 7379382255801213173892) (lf 7822176177757792567324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 8117306067439661121562) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794253) (lf 17114833147)) (node (node (lf 46732801155093) (lf 1080958479172468766) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 140750642741316) (lf 15906218149) (lf 15906218149)) (lf 14430150809) (lf 9482770504547611443392)) (node (node (lf 120409073885339) (lf 8781532959386884407304) (lf 120409073885339) (lf 120409073885339)) (lf 134152768102564) (lf 1859683) (lf 3260741))) (node (node (node (lf 1409359877) (lf 1144006673993547816) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 90169483231246) (lf 88521223381137) (lf 88521223381137)) (lf 70922862469153) (lf 141303419363565)) (node (node (lf 774704907479523460) (lf 9371720694350722990108) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515783) (lf 96767761055776) (lf 15503515783) (lf 15503515783)) (lf 7449731087) (lf 141304224768221)) (node (node (lf 7822230218758660702340) (lf 1080966176693501996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 130857722298476) (lf 16040468655) (lf 16040468655)) (lf 1117015867253227720) (lf 3326221)) (node (node (lf 51129237069845) (lf 78074720927756) (lf 51129237069845) (lf 51129237069845)) (lf 8120639529) (lf 134706081079493) (lf 3195229))) (node (node (node (lf 11074183301) (lf 1008911879311720512) (lf 11074183301) (lf 11074183301)) (node (lf 11208532131) (lf 140747018862606) (lf 11208532131) (lf 11208532131)) (lf 11953940565910847266882) (lf 1859795)) (node (node (lf 79724190736521) (lf 8264979100320919928860) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716168319113) (lf 7231916400593078714404) (lf 101716168319113) (lf 101716168319113)) (lf 14430134419) (lf 140754603163886)) (node (node (lf 1253401) (lf 9298023806540972556346) (lf 1253401) (lf 1253401)) (lf 1369121227842879528) (lf 53332555817045) (lf 3490079)) (node (node (lf 121506840682651) (lf 9445426597056309575692) (lf 121506840682651) (lf 121506840682651)) (lf 12819325083) (lf 7449976939) (lf 3309933))) (node (node (node (lf 1237127) (lf 136355549151352) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 107762072190996) (lf 99517145063587) (lf 99517145063587)) (lf 126458200129670) (lf 16443547829)) (node (node (lf 1204243) (lf 8412724189696705167388) (lf 1204243) (lf 1204243)) (node (lf 128655344124066) (lf 120958090969136) (lf 128655344124066) (lf 128655344124066)) (lf 117112149942421) (lf 141304359002353)) (node (node (lf 10805780629) (lf 1144050660901109880) (lf 10805780629) (lf 10805780629)) (lf 132504104607917) (lf 9298167940976811344076) (lf 3326257)) (node (node (lf 34636831121423) (lf 107761535320076) (lf 34636831121423) (lf 34636831121423)) (lf 8389140533) (lf 1639378441399517228) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 131951865495580) (lf 548871) (lf 548871)) (node (lf 35736342732825) (lf 8781316789903305113614) (lf 35736342732825) (lf 35736342732825)) (lf 17114341567) (lf 1957999)) (node (node (lf 7379454317793767399556) (lf 9371702679952213475356) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1368103) (lf 107762474844186) (lf 1368103) (lf 1368103)) (lf 1925339) (lf 17114816747)) (node (node (lf 83418980840616371454885892) (lf 1080958479843557416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304007577741) (lf 9445795923012080205892) (lf 130304007577741) (lf 130304007577741)) (lf 16711868617) (lf 3252619)) (node (node (lf 837756402579759250) (lf 129751499767816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103722518) (lf 15772459235) (lf 3162443))) (node (node (node (lf 2483134469) (lf 1026915282704957484) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454621) (lf 96766553096206) (lf 123708011454621) (lf 123708011454621)) (lf 106115288670369) (lf 140753663541484)) (node (node (lf 918828892453707908) (lf 8264925057125391384604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 22542605918217) (lf 120957017227296) (lf 22542605918217) (lf 22542605918217)) (lf 6510207049) (lf 141304224653533)) (node (node (lf 2080579607) (lf 1080980470344876076) (lf 2080579607) (lf 2080579607)) (lf 131403519221903) (lf 1117015867253129368) (lf 3293455)) (node (node (lf 18143888187405) (lf 8117234002149041668108) (lf 18143888187405) (lf 18143888187405)) (lf 12416622745) (lf 1099008066820260036) (lf 3342685))) (node (node (node (lf 1105927) (lf 1144019868133081152) (lf 1105927) (lf 1105927)) (node (lf 1859747) (lf 6051252713483388846100) (lf 1859747) (lf 1859747)) (lf 112713432342661) (lf 8121131093)) (node (node (lf 97316511015049) (lf 9297996768450533867548) (lf 97316511015049) (lf 97316511015049)) (node (lf 792726454291169416) (lf 107763145932836) (lf 792726454291169416) (lf 792726454291169416)) (lf 51132995625029) (lf 140204511707326)) (node (node (lf 31337759285257) (lf 9298167925027583557696) (lf 31337759285257) (lf 31337759285257)) (lf 97318524526761) (lf 53332555767837) (lf 3326241)) (node (node (lf 88521223348365) (lf 87970325725196) (lf 88521223348365) (lf 88521223348365)) (lf 4362559541) (lf 15906726115) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 1144050654458658936) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413531813) (lf 8707854076080038838292) (lf 99517413531813) (lf 99517413531813)) (lf 180324806459400) (lf 1693423836756607032)) (node (node (lf 10109185061857406386195) (lf 9371954881531346681884) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 59926672416805) (lf 129754184122416) (lf 59926672416805) (lf 59926672416805)) (lf 16443416773) (lf 141304358904001)) (node (node (lf 101715631349897) (lf 78074452492296) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607889) (lf 9298154428528259072156) (lf 3424567)) (node (node (lf 88521357615247) (lf 120955675049996) (lf 88521357615247) (lf 88521357615247)) (lf 3557138461) (lf 139104127639781) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 900806796556959774) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225564) (lf 6051252710184853962766) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12819226783) (lf 140203907735783)) (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 1261594) (lf 11342766243) (lf 11342766243)) (lf 13758931085) (lf 9372081034554964132026)) (node (node (lf 117110136283283) (lf 9298167911833444024360) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026184060967) (lf 140752253354076) (lf 61026184060967) (lf 61026184060967)) (lf 16711950549) (lf 3211529)) (node (node (lf 981886983952621714) (lf 130851011411976) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564839) (lf 1876069) (lf 3244369))) (node (node (node (lf 4630814725) (lf 900818891184865332) (lf 4630814725) (lf 4630814725)) (node (lf 7084274890716363292816) (lf 120955809267726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194036617376) (lf 1007733)) (node (node (lf 9961593105864873598986) (lf 9371729701549977747484) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920724719606218145828) (lf 9445723845626832846880) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 22549364814) (lf 1139548161054703836)) (node (node (lf 10671562903) (lf 7084387492795500675124) (lf 10671562903) (lf 10671562903)) (lf 16040583343) (lf 12765696388745191374874) (lf 3227925)) (node (node (lf 51129505521677) (lf 8781316788803793485836) (lf 51129505521677) (lf 51129505521677)) (lf 16711688377) (lf 1099008066820014244) (lf 3514795))) (node (node (node (lf 2617368583) (lf 131955623592020) (lf 2617368583) (lf 2617368583)) (node (lf 55528357437477) (lf 7231862348601457147924) (lf 55528357437477) (lf 55528357437477)) (lf 1026937276696404100) (lf 7852564565)) (node (node (lf 97317584773261) (lf 9298059818845317169180) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745468579) (lf 1343524) (lf 11745468579) (lf 11745468579)) (lf 64327135043605) (lf 70927023841345)) (node (node (lf 88520954929301) (lf 1080980472223924296) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 12839366271999406669852) (lf 3326245)) (node (node (lf 720662262378037388) (lf 90169349013516) (lf 720662262378037388) (lf 720662262378037388)) (lf 3959857197) (lf 16846282987) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 1135039057694261272) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229469349) (lf 130851816718356) (lf 125906229469349) (lf 125906229469349)) (lf 13490495625) (lf 16712114361)) (node (node (lf 10403111059) (lf 9371972895929856196636) (lf 10403111059) (lf 10403111059)) (node (lf 3020201997) (lf 140749300564016) (lf 3020201997) (lf 3020201997)) (lf 9003002017000365523092) (lf 141304224555201)) (node (node (lf 6789122479188201341064) (lf 84671522357256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497287824) (lf 6510321697) (lf 3277117)) (node (node (lf 87421577519247) (lf 1146892) (lf 87421577519247) (lf 87421577519247)) (lf 11658630516849915559964) (lf 139104396091597) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 1008898685172187176) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 8707583856803861233678) (lf 88521357598865) (lf 88521357598865)) (lf 1581121) (lf 9372026984762366017742)) (node (node (lf 9887652997285959254020) (lf 8412490002516081475612) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 8117306070738196004896) (lf 11745419427) (lf 11745419427)) (lf 1062970472097415308) (lf 8658067549)) (node (node (lf 117110136348821) (lf 7084360466799689891884) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567662002214) (lf 8781713149551467921500) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16711852185) (lf 3195149)) (node (node (lf 2214830107) (lf 5903597691702104670220) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 13134604257418382426148) (lf 3391829))) (node (node (node (lf 13221568645) (lf 1008908580776837178) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 130851414065166) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1153027619828400288) (lf 2007267)) (node (node (lf 927828394321764486) (lf 9297969746852769595420) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92919941079177) (lf 140748226822176) (lf 92919941079177) (lf 92919941079177)) (lf 14430150867) (lf 1720445434923532350)) (node (node (lf 10671546503) (lf 8265006135112823734324) (lf 10671546503) (lf 10671546503)) (lf 8781505959783715618958) (lf 14698569883) (lf 3473689)) (node (node (lf 6241361941) (lf 7231817308207136849932) (lf 6241361941) (lf 6241361941)) (lf 9150449853405299277976) (lf 16040911075) (lf 3178861))) (node (node (node (lf 1122439) (lf 1117015862554853472) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 8781388850795878055956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15503908999) (lf 16980549861)) (node (node (lf 792713258540826760) (lf 9150539909450900865052) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102266259734690) (lf 130852890460196) (lf 102266259734690) (lf 102266259734690)) (lf 14295916741) (lf 70926889590881)) (node (node (lf 10805780631) (lf 1135039062526099552) (lf 10805780631) (lf 10805780631)) (lf 106114751766697) (lf 139103053766869) (lf 3506479)) (node (node (lf 990879889489035404) (lf 96766418878476) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389091373) (lf 1941613) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 9297870667660967264284) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905692565637) (lf 140747421515796) (lf 125905692565637) (lf 125905692565637)) (lf 647179) (lf 8389615707)) (node (node (lf 15944596496403) (lf 9298275991627431346204) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879686309) (lf 9445723865418042146884) (lf 11879686309) (lf 11879686309)) (lf 14430134423) (lf 9482770506747171700960)) (node (node (lf 85232590957988797898440714) (lf 96766150443016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11363716797751741415444) (lf 15101304993) (lf 3547567)) (node (node (lf 855771900802187414) (lf 129751768203276) (lf 855771900802187414) (lf 855771900802187414)) (lf 4362592287) (lf 139104127590573) (lf 783712106733486108))))) (node (node (node (node (node (lf 90119) (lf 954848892573876252) (lf 90119) (lf 90119)) (node (lf 18144022470681) (lf 6051198666989325418510) (lf 18144022470681) (lf 18144022470681)) (lf 12953575611) (lf 9298240007368015970476)) (node (node (lf 7379454313395251101828) (lf 8264898035527627112476) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526037914533249156) (lf 90170288537626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925325) (lf 16980599019)) (node (node (lf 83417800140907063963435012) (lf 1080973872335487006) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218125) (lf 129755526299716) (lf 15906218125) (lf 15906218125)) (lf 15101255881) (lf 9482761497348356702400)) (node (node (lf 102815008776339) (lf 120955406614536) (lf 102815008776339) (lf 102815008776339)) (lf 134152768102548) (lf 6913040483) (lf 3293509))) (node (node (node (lf 2483101701) (lf 810742500590780460) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 8781388847497343172622) (lf 106113677893785) (lf 106113677893785)) (lf 106115691323553) (lf 132507192107185)) (node (node (lf 918820095555379332) (lf 6862972507520915324956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486285992611741450374) (lf 8117450185926272122912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1958095) (lf 139105067180253)) (node (node (lf 7822230220957683957892) (lf 9297996777246626889772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524477583) (lf 130857722298476) (lf 97318524477583) (lf 97318524477583)) (lf 1008923978503880856) (lf 3162383)) (node (node (lf 1946378253) (lf 8781289767206029213708) (lf 1946378253) (lf 1946378253)) (lf 8120639513) (lf 134706081079461) (lf 3244381))) (node (node (node (lf 13221666949) (lf 131954281414720) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7231817312605183361044) (lf 1351843) (lf 1351843)) (lf 11953868501719538221060) (lf 137455329886418)) (node (node (lf 88520417992845) (lf 8412553052910864777244) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716705222793) (lf 96768029491236) (lf 101716705222793) (lf 101716705222793)) (lf 14698569875) (lf 1153061709118554302)) (node (node (lf 18143619768341) (lf 9298167921729048674362) (lf 18143619768341) (lf 18143619768341)) (lf 1369129474381430828) (lf 68725718605909) (lf 3178785)) (node (node (lf 86322065875085) (lf 6051252709085342334988) (lf 86322065875085) (lf 86322065875085)) (lf 16845889723) (lf 7449960547) (lf 3342701))) (node (node (node (lf 1368199) (lf 138554572406908) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 107762072190996) (lf 125905424130211) (lf 125905424130211)) (lf 126458200178822) (lf 16443416757)) (node (node (lf 1812111379) (lf 1080987066340999196) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 120958090969136) (lf 1417261) (lf 1417261)) (lf 14832804037) (lf 141304359002337)) (node (node (lf 101715094446217) (lf 1144052859924365436) (lf 101715094446217) (lf 101715094446217)) (lf 106114751733905) (lf 8265136760400524181660) (lf 3391797)) (node (node (lf 17044242358287) (lf 8707745985290935238668) (lf 17044242358287) (lf 17044242358287)) (lf 4362444829) (lf 13429788191944845590572) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 1116978479159509020) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 84671925010446) (lf 53330676293657) (lf 53330676293657)) (lf 12819325103) (lf 13503584176538450182222)) (node (node (lf 106507) (lf 6420241642551826022428) (lf 106507) (lf 106507)) (node (lf 2751782947) (lf 120956614574106) (lf 2751782947) (lf 2751782947)) (lf 128657491869900) (lf 17114816731)) (node (node (lf 83418980840616371656237060) (lf 8265006128515753967656) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130303739076749) (lf 1802332) (lf 130303739076749) (lf 130303739076749)) (lf 14430052505) (lf 3326211)) (node (node (lf 981871590655615122) (lf 130851011411976) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564857) (lf 15369789603) (lf 3195211))) (node (node (node (lf 4630618117) (lf 131952939237420) (lf 4630618117) (lf 4630618117)) (node (lf 106113677861009) (lf 107761669537806) (lf 106113677861009) (lf 106113677861009)) (lf 141300197695665) (lf 132507124990128)) (node (node (lf 1171471) (lf 8412499009715336232988) (lf 1171471) (lf 1171471)) (node (lf 31339370061861) (lf 120957017227296) (lf 31339370061861) (lf 31339370061861)) (lf 184724396556360) (lf 139104664527069)) (node (node (lf 1677910023) (lf 1080987067414741036) (lf 1677910023) (lf 1677910023)) (lf 11745419407) (lf 1117015867118911640) (lf 3326223)) (node (node (lf 2214830101) (lf 81373255860236) (lf 2214830101) (lf 2214830101)) (lf 16711622837) (lf 1099008066820260004) (lf 3318163))) (node (node (node (lf 1006706695) (lf 131954818285640) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 87970862596116) (lf 1351717) (lf 1351717)) (lf 1026937276964864197) (lf 8121131061)) (node (node (lf 97317584773263) (lf 9371783744745506291740) (lf 97317584773263) (lf 97317584773263)) (node (lf 828755251310133384) (lf 120957285662756) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734814781461) (lf 2105473)) (node (node (lf 31338296188937) (lf 1117024661869101120) (lf 31338296188937) (lf 31338296188937)) (lf 106114751783085) (lf 68725987057693) (lf 3195173)) (node (node (lf 121506840682645) (lf 7231862344203410636812) (lf 121506840682645) (lf 121506840682645)) (lf 4362559533) (lf 16846266603) (lf 3482023))) (node (node (node (lf 9740061028098481635332) (lf 1144052853481914492) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119098552453) (lf 9445723839029763080212) (lf 95119098552453) (lf 95119098552453)) (lf 1646789) (lf 206716307144760)) (node (node (lf 10134659219) (lf 1080989265364287516) (lf 10134659219) (lf 10134659219)) (node (lf 3288702989) (lf 130853695766576) (lf 3288702989) (lf 3288702989)) (lf 14295802005) (lf 141304224751857)) (node (node (lf 10805780617) (lf 78074452492296) (lf 10805780617) (lf 10805780617)) (lf 8855301943827497320616) (lf 9298167940976408625308) (lf 3473719)) (node (node (lf 105014166282395) (lf 8707854071681992327180) (lf 105014166282395) (lf 105014166282395)) (lf 8389042221) (lf 139104396091621) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1026907586123563038) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516209176) (lf 8117288046444081840142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 17114325167) (lf 132507192058031)) (node (node (lf 1206980094170578948) (lf 7379472334386467536924) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 129752707727386) (lf 11745435815) (lf 11745435815)) (lf 15906611405) (lf 2072701)) (node (node (lf 99516339658901) (lf 9371954888128416448552) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123601455) (lf 129757136912476) (lf 61027123601455) (lf 61027123601455)) (lf 15101239449) (lf 3227913)) (node (node (lf 1286173) (lf 140746616209416) (lf 1286173) (lf 1286173)) (lf 1564823) (lf 59930162520133) (lf 3260753))) (node (node (node (lf 9463472261) (lf 131953476108340) (lf 9463472261) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 8781641049076476379150) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1153027620231119024) (lf 958547)) (node (node (lf 96216999387271) (lf 6862999529118679597084) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724715757726105608) (lf 1310752) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 22549364808) (lf 1153060609204256988)) (node (node (lf 10268893319) (lf 8264979113515059462196) (lf 10268893319) (lf 10268893319)) (lf 16040452239) (lf 14832853203) (lf 3277077)) (node (node (lf 6241394717) (lf 9445399575458545303564) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 1892455) (lf 3391845))) (node (node (node (lf 9597689991) (lf 1135023663994601556) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 8117306064141126238228) (lf 55528894308389) (lf 55528894308389)) (lf 1026937276964839556) (lf 16980582645)) (node (node (lf 97317584773257) (lf 8265096193911231774748) (lf 97317584773257) (lf 97317584773257)) (node (lf 12550791341) (lf 130852890460196) (lf 12550791341) (lf 12550791341)) (lf 12544200348022960848916) (lf 70927023808609)) (node (node (lf 84122774184073) (lf 1135039060915486792) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783057) (lf 12839492374438441861148) (lf 3375401)) (node (node (lf 990879889489084564) (lf 8707601870102859120652) (lf 990879889489084564) (lf 990879889489084564)) (lf 3959857181) (lf 1958123) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 6420178592157042720796) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125905424130181) (lf 140747421515796) (lf 125905424130181) (lf 125905424130181)) (lf 647235) (lf 17249018041)) (node (node (lf 14161240211) (lf 1117024659453181980) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 120959433146436) (lf 7315234853) (lf 7315234853)) (lf 188022327492630) (lf 141303956250817)) (node (node (lf 1269787) (lf 87970057289736) (lf 1269787) (lf 1269787)) (lf 8855301943827363070096) (lf 8657838113) (lf 3309885)) (node (node (lf 105014032031887) (lf 129751768203276) (lf 105014032031887) (lf 105014032031887)) (lf 11658900736126495326236) (lf 139104396091565) (lf 131951597060120)))) (node (node (node (node (lf 89070240841860) (lf 1035920282936459304) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677910169) (lf 8781370833098833657870) (lf 106113677910169) (lf 106113677910169)) (lf 4362477601) (lf 8855513644349823500462)) (node (node (lf 95117487743109) (lf 1080958479038251036) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 90170691190816) (lf 15503515811) (lf 15503515811)) (lf 1695823) (lf 8389501021)) (node (node (lf 6641530511650192507012) (lf 1080962878158569516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 1933420) (lf 11879702695) (lf 11879702695)) (lf 16711950537) (lf 3244301)) (node (node (lf 51129505521691) (lf 6051171644292049518604) (lf 51129505521691) (lf 51129505521691)) (lf 8120639541) (lf 130307497681093) (lf 3359063))) (node (node (node (lf 10000375941) (lf 131953878761530) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 140747018862606) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 565315) (lf 2007251)) (node (node (lf 927837190414786694) (lf 7084387479601361141788) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318121824393) (lf 129753110380576) (lf 97318121824393) (lf 97318121824393)) (lf 14698586323) (lf 141304358985967)) (node (node (lf 14429708439) (lf 9298023803242437673012) (lf 14429708439) (lf 14429708439)) (lf 1450033) (lf 16846119067) (lf 3162395)) (node (node (lf 6241361933) (lf 8117261023746805940236) (lf 6241361933) (lf 6241361933)) (lf 1531963) (lf 16040911015) (lf 3195245))) (node (node (node (lf 10134610055) (lf 1135030261064368224) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 96766955749396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 126458200178888) (lf 16980549845)) (node (node (lf 792721505079378060) (lf 9298113862040845713436) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128654538801314) (lf 140748495257636) (lf 128654538801314) (lf 128654538801314)) (lf 14295916693) (lf 70926889590849)) (node (node (lf 10268893321) (lf 1144046261780856928) (lf 10268893321) (lf 10268893321)) (lf 97318390276241) (lf 121510733455517) (lf 3178801)) (node (node (lf 1302559) (lf 96766418878476) (lf 1302559) (lf 1302559)) (lf 8389091357) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 9371657643955939688476) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229436549) (lf 8117288053041151606810) (lf 125906229436549) (lf 125906229436549)) (lf 876635) (lf 8389615675)) (node (node (lf 46730922074131) (lf 9372062967922403770396) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686285) (lf 1605700) (lf 11879686285) (lf 11879686285)) (lf 15101255893) (lf 9482770506747171700928)) (node (node (lf 102815008792731) (lf 96766150443016) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 141302345474209) (lf 3178821)) (node (node (lf 855771900802187406) (lf 130851279847436) (lf 855771900802187406) (lf 855771900802187406)) (lf 8523358271) (lf 139104127393965) (lf 810733704497758236))))))
set_option maxRecDepth 524288 in
private def p23300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e0e18bc7014d30de1d98434986b0ec421b4c33980608f25e3c485031d11f623e8479178d30c60b08084985f12341724c2d89961562611c24718451dd63e587748e4b1dec3924c2b89ce159a614c30301591d2e3e5874a9817175c1728c0b05c11e963f387a4984f175c31047c38f862d742ab4c258bae123a611c3030501308606080c3183f015c0714c1d866e175c5c64c1b80ae031405e4c1981e21ada609c057019602f2608c5d705c9303e24c80c717f307440534bf3804602625f7c46b05622e1e25b834b16031d8c3cc495588f62552532c487065e092c16f47c5848e007a39fc2c5011112b62568491181e2c3a256c4ad17de1284251847d08f611e42b88483182215dc5f98a2f16062aa40318bf9160212644f18b8709062fd40f68a8b03be12644f18485019608644c0802301321c8c38d87af0fca1f1439f85e50d2e15a42758c1314c9305e0678c15865a02fa5c3c48705ce0bcc17c8ae1170e2b32609c1a1178d30462568b04981f12b42b98b22981b008c03947438f961d0a605c247062130263148620980f091c1724c0580c611825fdc03d01112f8e02e847108c5293e123828492ab300404c44ad97de12b425084a308fa11ec23c8aff12aa293c0318a3895031a7c5404b87865a2e32540c2fb037e179459c809a949f124424a8571090611bc230846309f213ec52784cb0a0613bc2768a810b7a16fc32386bf18061c04382869717c618a45c38a3b146628ac17885590bca1eae5f087aa97c7120c5fd80cb019e2f8a601c42b08620e6a5f1c69717c62b94576897d13ba297c01181bb05f6025c600cb390bc92f8e5878b1f13ea0bcc2f287c30f8a1f2c3d787a90e46156404c81bb004625c2540c9f916262c946018a74949f15c4590848308de118427d84f908c616f42df84870906293c54086770ce60e6c3238be317ff0cd43104be3890e121437783c70d292a062978171073610ac3828617147207c45994a4f8d7e1b04323839b0ce605c429749558922125425684a1094611f423d84790ae2120c600857515762ae450c846f00c6118423184f909f616f42df8bfb180a2ffc2978a4f0c2a1b044aa839b0a9a05ac0ee88d2949f1254527839b02e60ecc07186290e09293e24a89cb090e120c19d8b330c4207dc3148a811546038c0d482f317b605a42ca8be3149d2ffe24384830cee0e6c360833b16662ffc3104c05892a272c26584ef149e300e01581bb012e1c943bd87ad0d3e1562600c491161d2ffe24384850dde19dc339839b0c8e2ff6208869497f702fc30b884e97f30cdc0614bf78e0e18643804bf5866e02fa5f9cb0517e315cc57b47638f5e1d8a5f7c49315fd2fb63cd87ad096211e42aa4bc3805e2f0a5f5c49b01592fa6023849109e611425acc49716b12f9e047802b035a025a0f8c1f103e60e6a5f2c575096d2f8e015809d1672178a5f0c7af0f892f7e24a80ac97bb012422a476988261da25edc03d08ea11525ecc3b905a12f5e08b8bd5875a0e1a393c0710e4e1f943894bd387260e3c1014bd18f021e4a5e7c09909622eae392877b0f351c5e3eb87168fdb2eac3f64bcd8fce1efa3f7c7ef0fd92f2e1dc8678979308a421d4bc781ce05ea5e2cbc101311e063f387809787025c2238bc18e4a1dec3c44bbf82d202123b9c7ef0ee52ef61d582d0977705bc0424bb982de08e25dbc4db0c8d2ed620b861e8f3f193425c866f17561e7a5a3c2b5071a2d1c3ab4bb3837a26fa5d8c6850d891e763f5879c975f0ea45d6c661070d2eae3f787d88eb71f3c3ad4ba9875210da3eec7df0fb92e9e56482ef13a92e9632e86b08fc31d6c3e787e0872f0ea41c341ff8ece1f6a0fdc1fb072e07fa5d1c2130e3a1f9c3a44ba18cc21ac25cbc661172d1eee3e787ba973f196c1d786788ecf1fac3b347698d221b22388c7110ed20e3239ec38d168e1cea15cc3a30572054c3ad87cf0e792e7634286469737105c365832907352e660b78088972f1a143584b9582d202225c9c25505692e462e88b8c971f073c11f4b8d848e0b7a153c245054d1cde3e587368d6f14ec0c746b38d6e18ec3594b8b8cba1ad42dac6410b5d16c632f86b48b230a7c2c885c0887b16c431e85b4887710f41c7843a9713253c4b186d512c92e1e4d181bf14652e16078818e970707445c0c043014d2dfe1db82d096fb07345bdc03f014d10be217842907352de6187849b008202a23e0c7c10f071f5c3c14b7787620b445bac395086d2dce24c803f03a6029a597c043165d2dc6021849501512dbe1d883b704790b4e18480a8859b0b341c882d296db0a8c5b5c58b0b812da601682eb01322d9e1a28b658e3a1f9c3b04b63817a02fc0438085027e10541db8b3696c30c9430f470d81321c7c386878308912d7e3908b5d8f961ea25adc43f0b3600d42244b598ba2123a5abc5cb091d2d56126864696a70c1c30247538f5e1d4a5a8c31901652d3e1838606969b0a5416547b3805a1ecc04cc08f013102ce04880b296970c8c05f4b49876e0b2a5a3c7ef0ed12d161618086968705241094b418e362cfe3f28726967b056c1cd4b3b8fca1cfa59cc7c50f5e1c8a3d9c25d0ea31c7c3eb875089ef1ed43d944b9897213da59bc29b07352cd6209869107952cce25580c29663099c13b801e965f12542294b2d85361702137c06508cd098e131826f003d) (q (ReplayFast.packedGroup 6 0xc340554d67978232da6b2c2eb0131358e12685929ac30ec41654d5f863e0b7a6aec0f1023e099400f4d5b8d1626fa0a9c7110e76054a6acc0cb1aaf015c5fac4ab17e935562758122982f12ac60b4d53978211226a8c5cf0b9a191a6a1c4971a85353e332838a9a9b0a0414285a7070d352e31586ad0c0d35262e785cd1679351e3be86470b9e123a6a2c493091d350e30286090d5a18c26a0c4f9099134fe15480729a7b0c043024d3b803a0a12094c5cb192d048e0948015024534e618282849a6f14e429d83ca8f970bac1588bf30f96303269ac5d106020b7a3d9c00b0f6534ce0b8823e9a4b125c2d385a11a4934c635386469a5f07b40614d2d8a7a191a695c337172134a63578d278efa123a663c1ed198d34963be856b0ace1a9c5db4d238376134c3db4d21893600dc0688d1f860e02a268ec3371a1d33c601e8cf09a371aa43234d198d5a180268bc49308e216a46544d1581ae00f40b78cf09a27134c2234d118e0e1c1434286cc9a1f02fc10c80c29a1b104c34886cc8f5f16743d7876c9a171b8c3584d098906122c302438d8f760e32683c0bd00be0e6a665c4a5199534162378b2e967b1374276864682db05b459e4d038e4a025a680c4fb028533fe12a844899fb00f4238805d19e2114c22880870b3e2cb4282846499f7103c1e54b55830a14f429f8b5505c533e624985a50c12197c22b4cf78cbe1ac267ac46908c533ce0208309014933c6238805d010933be34989be99db0e6c675c139027a007a674cb3f0161339e33184f499cb1a642f44ce385fe0a2a670c4ef08a1337e2ca845299bb114466dc6630b5d336634c85e499af14142304c9d993a112266ac16f011533460208cd0999b03546664cd3990a020a668c3030149333e17f80a4970312545c04ccd85fe2dc2665c04f16a1332621980d70479331e0e08b84998b12a403183130185330e122801e998306ec015809c997f011c22b4cbd8bca32ee23f85568fcb07043f24cb9802e0b7a2d1c5a30b56191a65bc4d3089532d632c858b0b5d32ce0ad87d2993f011464f4cb1807a01742388086995f14cc073817c995b00ec16180829957008c04b4c4d809e02c25e1c2f317e5058e0aa816307352d8e2538460968f033c19684ab018129fe02780b28fd7122c16f47e98952018c5fa47e78952018c06147e581e204823efc00901611f562e283190c251f4e15f82c707351f46254806301791f3e02e8c928f93008c5a347b980ae2d8a3dbc08f17851c3621f870c8f6b12ac53f4447887e111a225c43f0895111621f8444889310fc2244179812605e20bec09302f905ee049817a816b024405a40b1812202c204bc08f012d026e047809a813b023c04e477b89563132398c7df0e611c3e3bd870e8ef31dec3bc47558ef61d5239cc77b0e711cbe3bd872e89031f9c24040118fce00423a7c7e70e9d14d63da85348f171ed43c547af8f9e1ee2076c7eb01d91e8e3f587e88f1f1fac3db47778f5e1dda3b5c7e50ed51c263f287088f1b1f943e446398faa18e23b7c7d30c711db63e886388a6b1e8c29a44818f1e12023b5c78d09010e363b7838c8e631db41c6470b8ed60e32076c73101d9004638580108e1f1c3c00847098e120042654c03d08a531fe2558c7e97230c145c84ca7819e018c2548b4a994b0bf45c64ca380ba058401c8ca188e6021264fc39b02c60dfc08f4c9d8f021c5264dc2fd050932661408665072d13c6024849109e216ac22b4c2b8afa30aa64bc4a7091d1df629c877c992b11bc5f44c9380761f12648c2c7057e07bc0f5839a985712446154327864e0e6a3e6c7af0f99323e17e8282982b12ac60a4c8d832e05bc11f4c8b807a12442738c8988ea1142386c02f05f2166c3864c878d160b8a642c0591909320e0688c82990b016c1cd4bf989322fe25a3cc0d00e20e8c5a347c18f82178a641c49903a22e0e01b80a68e331dec38c46b789222e0a046c1c50d6d022e04580130119320624884e700921142145c5d7064a0b7a141c28b002e0a0a63fc061067202fa0fac1f507351df629b86468ee30e343be87708e831f9c3a04c7d8606307263dc01d024931062ec8c408f971c5438ec7e70e3911de019847908ee134c2ac84470f531ea43e5878498f30ec411f4a8f951e27ac0d589c0951f069c0df8a8e98ef1a3c3644c758d3e1792639cb65068d31c6199839a94ff1b0419d8620937f10441e549b9937206cc0ce81b7137d272619b8b32937327240df81ab137127264e481a714fd1f0e23d84790d3e1f0a422c84d108a1b5c4244c6f883e0d1a636c30316e131ae1818c69848e0b8a633c5d705c11d963bd876498cb08ec11b83b3086d318e25e86468f871f0c2f24c618cee1c0262fc311066e31762eb8c0698b700fc0e380f1024d316600d828498930cdc2eb8c488e8b1ed43a24c578f4a1e4a62ac1d7014d1efe3df87e70f25138624884e08e671c5403bc7e70e6501d603b800100e9138627085648faf1c843a5821689c313c42708c4a8e6b1f5c39a4c538fba1ec23d0c7df0f4131461dd839a989f015c06280be989b0cdc613474d8ef61d32625c48f0bab17542e98646842b107c10a4c4985ca006c0614c47807a11d42294c45868e085418981df0185310e0a28120988309341724c29808230a261fc5d7187b0c0c5c64c3b848e0b7261cc2470501) (ReplayFast.packedGroup 6 0xb8c1268e7a8abb14ec5d3848d002e157467782e28abb1adc2ae8ba70a76005c2468cef1822186c6b18e7b8efa39de35584e908f91ade5d3853b002e39e41018de70efa122409f826e8abb1234244855d04fa379c3be858b0c3a1894314843d0d6e010c01e80dc8d6f08fc21986b70621379e355866308f915765d3853b002e39e4101813f0026123424284891cee18846f383251cf6157404f823f0de214a273dc48908fa1bf428c84609cf310542088c109cef18a43128017174e14ec2468cef013e304411f86170de6358c73ac47d09d21df204fc09f062200ec06e4e5d882a3982137c5bd04dd2e9e72e847d09d22e9a739c4a3096539c65e884b29cdf12cc0198e329cdb25cc2358a669cd7123424286250c012e9e72e8239086608dc2428ba70c4a383418383051cd51b1e32786c69cd711f427380dd0c4a12142468601091201742d9858b1cd311cc2314e67805e2f142234ba79cba11f411c8433091a12247318e670dda188c18984eb08fa08e429d85391c3610745d382369baf009c6b7c04f00e533d60d3809a974f12342428489163e39a46b78cf505ce0b8c12382f7174d33d667a834715d533d63b0875f0ec61c7459f87991bae128c05984b3009a33d26ebc9a51bae282a734c48d090a03746148e691ac61df2733c2391cc61234244861f0662399c11c848904de300a734c4e70879399e24684890c3e0cc4732c4fb1805398e2de877c9cc331043be4e5f8c36185c37e4e5d84721234244855d0de21ba4379861d08b214a26e7c0451b9e048222cc4590a5d2d1e29c853b090a122419b8b47189233bc6058c11002e303a624c2391c36312272dc4cb1cb11dae2e284a10ed5396625b85e308d2165422a4e5785e6179272ac7df02f5394e0d4853302f5394601b80d10109393e0dd8e351c9b2d7c2aa456f8f261e0468945698a06118223ec569090a15ba0ccc19908f9392e246818905c938de38e8b3f1c6e025a724c02f1bdd391e0428087052e057a6d8c0371b6139161db82ce9803300404e4e43807a11c43dc4caf995e04341ec85589c8312ac60947a98f5215623bcc7790f5938fe22387a90aa938f624d8b7a9c772eac25a4e398046013c53f80b1181a01c4201812d06820a443e4472d8e461cb404c8e37800202c271ac02b0376025a719cbd1088d1db601780968eb71d6c3b64db1893636c2718c47301121444230460b8c9619aa301c603090e182a717c6171c5b0a8c2e04e2b852e0b2a714c01f053a0e6a713c6870d12123a712c5b30b5e3386023846f19c1388e248848e9c4312640e885669c3f175c6524e1d8c9e19ba70dc4070795386603184a9017d385e02e84610a16021270ac6610d160f2c1c7840f17220e12709c17f137d384623d87950965383e25184b30e5e02ca706c5cb0c0d382e34286c89c1303540554e07805a0be404c4b478646175c2558c17168e123c00d81ed19de3042702c57d038a159459a84890c45380e18480ac9c0310643664dff8ae612ba6fec76b0f7a1792169c04105a536ce38b8c428eb336cc5c2459d856a1d642ce4dfb891a18123c7c53b0acd1d663c787589bf312342b3405f80be10ba6fbc03f03a602b26b9c0251ae537d626d84e91aa137ce6f88bab1bc537c60118def836a025a6f6c70b096137ae0e88d6899d305c40ae839a8e2733a43894de983da08da6f3c6ad0afe15ac24686008e5f1cbc3cd4de58f222cfc6264de38aea12c23aac7550f8d1c2e38c879a81db03b43854de19756025a6efc0231bbb178c59ccb390131376e5d580989bb314cc2404dd78056026239fcb3f0ebd059e0b3873e9bab00640444dd381a633ca6e8c5cb0c4136ee3328dba84c70b1415e82631b9f03bc1cd416b82d6048212ec4490f0e1e243a9871904ba002c0394dcd8d2e18226e5c68b0795372624d8d1e9b8f007c08982889b8703246e14dc585520dc26e1c2ff064602a405f848700360b7a6e0c0350b36112a6dfc4fb08c1310e014844700e2132c6214dbd8ae214ba6ddc27b0709368e2778da29b73306c20a8c4e9897129c6254db7863202d26dac4730f7312a402e84630f7211825a8c4a516a11b1e1cf866c8d230424004807088271a4420986c69b6710440c94d138066344a6d8c0d3061a02a26d7c1df042536b62e0845e9b5714fc29e8da98b3e1694323447d804a013c6b987150e261d0459f847c9b4f078c6264da589ce368e23784509b430bfc0564d9f8086125406982ff015136762cd8d7a9a93125c30240cd80ae03325a5c03d092632a4228859f1a922d2c59e415f82e6057c1cd4d9b8cba16ba193c0bd064e02fa6ccc33906760e6a69cc2471a7131c61978c70864f10541934b4b8a7e123a066c0cd1695365e0e48d9581e2064a6c9c7150e3a32aa6c8c26b003d363e2558c249b1b15ec2b24d8b8b22119a6c4c33b184107de02484850a7e14f42d1845683eb07dc0fa4d8789522d626c2c04719c3124c670428780360a1a0acc16b02b20e6a5cac0391729360e01d808501120b0c06f4d8182ae0e6a6bfc067073511f60f1847d016135f6078803909d605a40904b4181622d0404b4d7b8b8a178a64dc247193535e61e481949aef013c0384d759aa6025a6b9c14900e135c616f82e3052e103c19e4d6b893635aa6b7c03701a2029a6b6c49b061e01040564d6b860e02b26b4c49b01aa))) (q (ReplayFast.packedGroup 6 0x121c1714c5798ae155a3f5c2ff0fd531660098c589d1b006c2c884629d1700ec64d4e8980ba118a399c733020d3a1e0ef81450ae208f2742c4a3009e12cc38580729d070c64740cb6701352e0e24c81cb170507ae07a81eb031d39fe1d583829cef06dc10a43778586035c1bb4e6b8b4e16843234e659c7638d2731c0c3044602fa256c4b3095a12da730c4a1160537ee2428dfa9cbf00f422a4e5d8d3e17146004e4d8942344c5e88dfe8b770a4c2c385ba83cb07946264e478956018c2de84629b87128425a4c69860a31a22e4c5c50b921eba65cc7f30d791fae0648323197202a400980170fd602fa65cc3230906121c65c8dc29c43107c1a54e1d8a66067c0bd4e05805211ac2234ded989e36e47234d03809e38e412a8c0c977b0bcc04c495588f60be42f147ad85e6255231bc5571a061eb214dc28505120a6c5de44d99c9a026a26bc4d90c6e135a25cc13109711aee33d86ba9bcf39e41004d7f80ca35fa64ec49508a11e3e0e5878e99270e641684c7b80f60edc0ba4c3586ce30d222bc04308ad312602784a31bda01c2620c1690a5d302600e801702492fde0228c7b05112e9e15a87e18fc219ba3b3c24705110df61be87670fb638723cbc74b0f2e12c24f0c06309521182493c46b1325248e1d98438923711bc227489588d612c2143c013050d20fe25084b283ff07fc1be480b8afa3882402c36308751d0e01e84568dcb128c25846b78372025a2b0c2f50139157e248844e8abb20144038443101514a624c81d10155146e326866c89e32894518859b148110ae122803b00b6007a1e8c837108e0f3441f43bb8092115a19ac3e707da0f6c49a415d82ba0b6444883cd11290b660ae83d107ae247216ac30b1c1905f6073802b0e8605f20aec89312360f8c491415b8a520b6209ec55d13c104de09b892b12420f344934137826e248c1ec891c826f0f4c1f2891a809704f402586ab02ba0cd41dd82d50ac2056c09b415d8a7633bc72e8e61066e10aa09bc1370475056e025813d091a122421886e90de618840ae8cd2826f14dc29d815b01ba0cdc3be85bd026d056e0b0815b00f203e4649433580961aac1dd82d50d5a14e429d848d0622379c19a43bb8a76123424483250c52398459a8620866b0cd416f42d580961aac29c853b091a12245d3804b0d560eec09e8e6106620b5430d861718121c1216ac04b0d5615842428c290d5a0b54246877d087a358a215c13504050f2e0148c9d1881012e1dd813d0a7214ec24284890796157c282804b1cee10ac11780a70026005c6088e5f08cd10ae1dd83cb0a7614e473b8bf709d23982099c11b0d6d012e37283cb0776398c16a813d0a7214ec2428e771c0a10ac28d826f060a31243318e611bce0cc42788cd30266058c0254c0982ba300a28dc3bb0a7614e473b8e631816397c09e84890796141428d845e8dcb05c409e42d589ce0b541e5c47d03a2399216ac13d090a1ab42b086ab05aa30a402184570b5e09342c58133079604de29d848d0912398459a8622826704dc099801e879705c466942d58d561ab429b85390a76123424284890796115c2d182d487971aac35685390a761234244801700920cd473082df166a30241884335864a0cd418883cb05c50b562d7824d0b161b9430e861f166a0b52372c6290dca0c4431182e3066a0f2a732c3bb027a14e429d847d1cc639dc1138e058e0e2fdc3128c0a9aeb321400f4c4188d600a40384727805e0262377c4a301651476027872701650eee339813d077614ec246848902ba14743be8cd318822cd431086ef18821234242847d0b7a3812669c331066a0e6a624c6ad1cd514a6179855c89e30cc419a816c85ab0b8c1928310827b13c46ba813d0a7614e416a81d10ac2157c19f86730a5239dc60583311cca2fda278c13d0ce613c25a3c71d0f2612ca278cc491aea04f4244848d0a7614e416a81cf03a22d1c2b0855f032e19a47318e7718160c4c19a8bf713ba08a42188383048e13c41718ae104da09e43b68cd30e362cfc51584a314fe25f2624c48905aa073c0e88b470ac204f432c8e6313ba157c0cb8a610056025c38e87931456128c62484b29cef2cd470d87009cc710cc31487069aeb04f429c82d50ac214dc7358da90b2a19640e8855f032e27d457f827d189311a4297426f8c4a383209ec489091a0b545a38c491cc2379c09e82e3060a0b9c2b081cf03a2065c4fa8e6b04de165429b85391b5228c413e846908d625bc02e84891cc6118a137ca71005639ac5388595013a1c8c38d8753167e0c4c25180b300162b541bd825e827b3124730832505aa07442468de705c60c4424481cf168e04f413780dc84fb00bc6ba413d8912123416a81d1168e31246f382e31cc20c941888e7704fa04f411e83311cfe12146d24e7f891216b42c58c0300ca119c73ec13b003d39de246877d0b7a358a6f3c24d0ef909be29b853b09121f3c07c813b04de1df2624c489091a14ec29c8ba7966a0f2c19a877d0b7a188a5a3c33700c6343a16ac5390a76122416a8337168e31243568e6b19de379c7304acb8b7a119a4ebc67707351d0e3a1872101391ade33383888abb0bbc17a8aca85b30bc417489d685ab2e9c29d855d0d6e0b5420882d919d6080a16ac6b70aba2e9c73b813d8a763974101813d0272398416a801e8d6f2e9c29d848d19de) (q (ReplayFast.packedGroup 6 0x1d27a1cf431ced36e61738346931b26344bb4c1b81263d6a4c6c98d132638444bc492f8af624ba4c6c98d18fa306c41f89949b2b0bc434f8c6f8b8a179260dc7990ec61e4c5e682f11c4231bc15483131836178c65ec595149d313e3c98781089216543cc876305e23884611c2a9149f01041818a4e9837170c61e470985e21a7c0db8cbc81ff03fc3844a65838e36524efc9df139a3cb453289fd18360c4c4ff883f0f321d8c6374c1b866e29966f680e31c3104e601b80c500ae0c0c12380a914ca120c6dc8c1b189e007c09c803707363d5461180829eb714cc3b54f598b8a3d4a3c3c7871eaf2f842f44f55852e0b141cd4c23875a308a07ac0f5003d3d4e01a859b05da1f02564c59b15913d462ba8ae49e9f15d45874f4d89662c041a24f4b80ae27227a4c2c5057a0e6a15bc7110eae0ada637c2f118dd3d1e00f80ef18e1055e0ab80ef02853ca609c8f2897a32f445ad4e1196b600d42cd82ed0f0638443e04f458b8a1f020b9c4a900ae11cc23185bf08c213ec01d817301120b1459b81f51e7d3cde01d82c51e6d3d0e1a38cc583be33127a0c01d050108560ce82149e7f0cec3f3418789521f3c19b82470fce04e40c34ded88e612a46f64417882e1f9c20584190e01105e20b84090e0131d61788c749e7714cc79d4f3d88d6262a796c4a91e5937f62e28dfc9e6b3cd42f441d38932074c6144f3b833e1552753c4991d4d3ce63b587909b1314ec2b6417382e6057c0fa8d889e6f0dfc1404f3586962f343b04f3381e2071c0904f318a760642797c57b1ce93c9e2cd82ed0bc530867938cb285370c0c0208247183a0a6c2c58ee50b5a19941404187866e304461081871cf207f2796c46908d637b44c54f2b9e561f9a6f6cded13e93cae16e8f298822061c0fe4ded80ae031401b8dec925b24bc27f892c9ddf12647774f278c221e343de4e759cea15aa6cbc53b1b2d364613f8d909a77005469d4d3f809a34fc62c4f258a6606a42ab4f23890a1234303432780c20c9a790c1bf15653c7e29989749e3b128458949918ae6264276cced91a253c6e0178ddb9bb612ca69ec5d11a792af62b98abc9e332abc0dd8a509a8f125c6a34f17892e1804246856490df120c4374f15829235cc00481069e27174419182e09e23155c2ad8479088612c2787c4a114f53c362bb8b149e1717443004775899613621fac09d0eea0fd2784c24719f53c1e16280829e0b0c4c1a44d2d8a7e34b2781c057019630c2780c2ef013133ee1718cfb05bd3bfe1448e150c113bf65e884b69df7121424686089df338ec04b4ef780c202fa77ac6650709341e31d86410b6507c60f88d069de704fc1cd4e5d86e20dcc167c3b1059d033625480cc82db035c0b64b5585f6397219ac48d16a90b6619a82d8879711ac1e54e3180ba38c20bec1a102f9385e2398e169bff12846ff4a81811e2a0235bc0330d6d19be325866e99eb0bec67a404b8afe012a691c43f1a4532de0198cb69d7b102c75e4bbf818e2efa565c4a71595368e0238da28f831f042244df7893237da634c5d118d132760218c9c88af125422b4d638bb2358a099c3ad02653bc63308bd690df122c303484d90da213436f886e9ddb3bb42594eef8a76325a776cbd1089135f60e48d7c9dd714ec0e2856a9dd3102419e4d5d8ba2181a08fc05d08e62e5401c80f1003e0a5408f428b85ce0a2a08fc03901e230c40b081c101ae022408f83ab1aba0b2a5dacbb50c393ace01d8eb29dcf03c4746801e9dcb162c5964e3588e62e526b3c02f1ace38d2771c57309693b862ba855497bf010c5ef4c198392306276fc0491b493b762828bfa8adf15bc6f14cb385da36720b6c16d010a32cc043416d80b601640b687d3011530c601c8c30995b05846564b4580762d1276dc31916d13b665e08cc09daf057c0444ed585e63b4e74b8bab1d552eee02b80cb17753b4602e8ca09d9f063c24480bc9d9b01c42018291025a1f22765c111003d3b2639887b10af135262e88d48988707246214ec7838e03c46214dcd8aae170c6e64bed861e182239cc0c918291a462ba846b0052134c0a481b117da1c6439c86909b8b0c4c6e2444f8b2a113a615c53b038a30aa762c5d105bd322601e8c889b4b12446d24de5894637946f1478f89321e3a677c18919dd3b0e1588e8482a3344c0a84ec18086139c64e4ebf8946378a75ec21f12453aee078818c9987019c6614e1f81aa2de2341c3251c3d046e333811b17a919b61d2866c8ce30e94338440188021a0a75cc3a91d6f19841c24eb5822e0752759c2c305091d4620b86ca8cf719ec35e425f8ea2097a6c9c023009e364c03942d58c4e0b52758c59504f91a0e34186bc9d5f014c02a87309d5b102c21c412f875e0e1a075c12f01d52f1e1d7865b07091dd63ba872081d704b4075847901612efe0f681c3178e029c00c848301792d9601c8bbe8e7f0d2c5b2809a816b02d439f83469d5706d404d4e6980ba39a21d0c34507420d1a4f3c2ef13cd3aa61748c6e9d4f072c0564e9585de06fc04d4d65805a3592355c6ab1d293a9615882eb06953a8e2b98e6481d703ac096817a9d4313ec2df839a9d3f071c5bd4e9d85d2388261fc313187d3a6e66583191d331cfc1a24e978aea12d25a1c1b116853a5635286469d27185c3174383875a0e0a0b3c03b02cd3a4606b8cd49d1f) (ReplayFast.packedGroup 6 0x11ac4bd8dc10b02129c26583250bae187c31085bf0d8233a4293852f09f6275a4bac02f12ab02644a4c71d0f2639ca438c2fb10e1241e2518e730f221e5459f87171c7121c63dc8683049e00bc19f8f3d0f811f261f288268f83026438f87170e362cfc2518317132a013c53f80b11d9a01ca3dcc7b90f821c3451247b98d060bec3dc47c188d625ba3dcc02f12de290c23583168f5734b40ca47339c6612ca307c161171d176e0df8b548b930bf41bb45c3825a100c18d87c88a6b13a45db44b78b8a377220bc4a11ce10c5e2508dda862b0aa41bc8282856f071479840ef81de2c72131c57d09d611f2107c1650afa073c23e82391d72048a0bec16509d617220b9c1bb0d32300207fc0ff00e1052e188893081d314ec0ca40e595d603940b9846b08d203a44c5802f0f82032c0b7808b055238641898b6915b60bcc0a3cb67177903a60b980e91e79042625087aa81d3039458f817308d203a455b84a900ae118c230802f177a1c743c9871f0f061c8c5f082f315aa166c7938cb31b8217a44aa85c31642132c34b84b51d2e391c2df83370ae215dc58787e716460424297841702bd04262df84f909f619dc339817d07361df4323861517f903a655b80e5005e2c7c5de871d0f2600ec127817308d212a402b84630b6e118427d87230f9a2f8438d82f308d6023c21f89750c5e3a34590801f0942171472b876b1af6370c308860f1d2e1a5c32884430b2e15c42bb83130d7203a459187e71e561bf453887031c62102c13140e98b8a2ef43918be11cae19f438f87350ec60bcc0d680e90212083c0a58147068e0d2c18b8315056d03a607480e70a6905ce0b98aea8753128478d417d89f213ec25480630a1a19dc33984630baa16fc3da839a82e7039458f802f177a1c743c984b705e6399c25987ad0a961a5c2b8849f08f220fc3918763099605cc1d48063162611f40e781c51a1e3c3c54c831302fa0f4c1a343a98d2e15c424f8063161e347423e417381ca2c7c0178bbd0e3a1e4c41f8173012a038c3f48b20834329e40d08a9a841b176c16f420787520e6a0c3c0e30fd105ce0b980cb08e6386419b862f109d05ce072817315da1c3456380e502e62bb40c384a908e6015c23084fb00761ee43178e8d154a081c3c9898d0965061e04a81870e1a2b1a0b9c0e5005e025458f82f30e1a2ef473387230e3a132c3b18793107e12cc25b87ad0a962c8434b857100ae2b5455b8b0f02e611f43998473172a0752103c03b005e1c743c08099012e11241738595050a3d2403d8871041a081c4a4840b120d25d60728095030d249e41f87930e3a3c02405c4a918251f0601d8bba8f0f30cc5df413997c235ea072c0e513ea04e4234846b0f0e1f0401b897e8f832eec4bf47879e5a11ac23480c70f0e004c01b80411eaa249c2548e1908c60c4c2db898f12f2171461047879e5a11ac234843f177e2eec6078f5512ea1e1a3d5c5c50c211e1e23584691776264a294c7ab0bd104e607289f5027200a40638f2d163e1e1c4058041186610fc5638aef15122d6c2cd85c50efe1f0460d82e70a522b92405cbbf0f0e2c7c79680c7087e202c57785c51512306c34f87bd0efe179468982e714be0734052480b981e2b923c3cb1f1e5a1e1c0208c331c2210fc56b8a870942171441f80930f261e442408781183614c47028acf0996202a3c3cb1f1e5a031c5df8c4f1d3a20fc25987871532334434f81ab039a11dc53d4e9d989e031c5df8793179a1e0474e8d1319a207346ca8a74989f303c5874c338026005406381ed03863b3a0d2c53309a606942aa4ac98b0230ca550c37f024504e607289f5154225f407289f515422bc462780c7088218bc09c8ac91aaf10f44314c4f9aae25f2550cf2d1ea6313c5508f558942263a7a9c993189f00dc6274f2d818e1fa2550caa1008225e47ac898e954310fc5df8c0f12eb263c4ba898705e2024c2998aa09e0b0bc434f85e89d3b1e1c74e85c51ea62a1a74ec43f0f0e171460d87bd18e91e1e56b8b5b0b360bb434f87869aaf031c6ab45c9839e04822e3c5c70b9137f608d83870cc211f26f6c409086d371e01d8c4f88e62eea61eceb702452bce3a9837b04c11bee37d843a95431a7c6fe49df881a1b2a072cded1e5a03944ef498d89422bca29ac5350edd03960728aea85371e4c5f241cb8b7e119a072c1cb131a38440728aa0839703940e5883f18fa2b020e5c0e5131a1e4c0e58c7d179a2b046ca8aae8397110424c84a900c6010414d8303048e30a42338df7003e072c611c4fb09f203e258ec0f103f926360728abe8ee3165461147098f4a2f3438446398ee212ec31c434985623a72072c0e5163e384456a40e5931a0d2463e80e5163a20fc5f28b128e670aa41788e2081cb31f41a4898d187a12cc23d80e503a63c3a072c14900c6126401480e50b2a0bc43e040e580820c0c1238a4f18520a2400f82a9032e0de4072873300e930f61a4898d163b00a46274349931a31f47ad8349107e2f9458e43499eaa00a43c98781089216543cd874d0f2a1c5c3cc876300823c1420f8303048e293c69f82a906920c4c61e84871b8e02b2782ca6d083e15d473b8a4f03be0aa478287e69eab1e4c3c087950e2e00a422485951ea93d6e7ad883f164d3d6e4c680290f261e0422485950f2a1c5c7aa83031bee29ca7aac1491846)))) (q (q (ReplayFast.packedGroup 6 0x25d408080fd02c60ea419f81a11a46023c4c48d2305ea06e46008ad0811f06e404741a183422d5413e82f50b2a1ecc56a41a1894625cc5aa8250820303f40b18a0b1a4628d207ec10101fa058c1208e7303421e4a120c02f12aa39cc3c987810892165417a87b314b504060b180fd094600bc4aa8e730f2604040d0c71d0d6d0406120897281fb058c50580fd092e1adc0dc859c81fb058c1d48a41075229e419f80fd132625d41d481b905ea09f42d68ada81fb29e46918b17094600bc4ba8241011e0b9c44a81a101fa15c429d81008a3b38a4271c2a10735023e017843f011d094601784e2848300bc579879283cb0c7c0af414d84a60792081c1bf14d9023e13e87b7012e1c7c38b871b0caa023c0278d931aee03fc12a814c8203040422340fd809e00bc21f808f0f121e0438c8a6f1aee35bc12880fd0e1d04060278197005e10fc04784cb020604042b38d770a3a121c38a83130022090416f414d829a07924a4c05d08e602245e5852e8fcb0c044174713990e33ea0b1ca3902c625d22e1c991130d167613e871d0b2a1e4c5e08d3c8b1b0c043034589863e0dc2258c5730d3a3c4224fc48d0ad90a3e2508a3c83cb0a3c2c4859c81db369c0f280ec86b7092c17241638b1a170c0b18c0105ce00bc0cb83f303660f9c0df80450f660d6c2ca85a70b4211243c187950962127c55744b180ba2d9a0b1c1630e2606cc0b185c30b1a0b9c017809507e60f9c0df87e51292036c4bb8aaf0946125c2588bfc9293065c0178b91062625242ca85a70b4211243bf8783167e1e540cb84a314fe127c59c494997220c8418f8c69048e01141448dfb0c0638543adc0f10eb51f96022835b97220d541ad8359193617bc425416392de170c3418a430b1a2e44123804505ce12840b18a1b036637cc13e8a350b2a125c14283551a79058e2c685c317220c8418f824718d20114173843f02c625243db827d099616545fb87e5050a38541aa86029293065c0d381bf142228d4078853b0eb707ac64f4713805e25222e1c2f515a9163617a83a9005e110419f8a4115b61a0c022858d164e264c252804f0b8629bc0d381bf0f022a6c58b8c190eb6077c3894c019d621eca5fec4490b2a34f24a4c949012d2e9e77e844889c709f404b8d930e3a095453744b18efe1e2459f8719174d127e2e884970efa181c353864709c62d642b3849f0ae212c25e0c627107e290a5d3cd6f1b8a29fa5b0cb3f14fd16b62ca87b28b1b0bf4161803b0f66091c1408f370cca16b4320858d19f60b7c07883211ae92b7e17e832106e10dd61cd832906ea2666206862086530ca44cc4add8bae2d824ccc32b07351d6e0788c428e1b1d6c15a431582920c521d4c2fb0e1a0ea43418b20932b313410486e492ff0c94613431580ea0c5478a490786461f9a09ac13502e9218e35c88450db21b6c42e476f894a14722e4c1c112fd12ee1d28ba682fb329c0be44b799822f0465b4361920e17a21a6c69918dd05f625b868305f600bc04c872317c21774220843d02fa11ac234834d15aa166c25d80d702de20b4045836110c512ee2e48996896f1dbc0be846908d612dc25d8994896f0bec01784b70b2a05f4235876f05f60d3401787b3132e02643918be112f71a6c637476f869a05f417d846b0bba00bc220876f15ba166c4bd80d70c5a355a4bdc99901321a6c7ab87228edf0bec017876f0b3612da3b7c5c502fa0d3417d802f15be25ec3b78a5a827304e43914bbf8036005c0424bb78cca2f525cacb5d0ab12e3e02e846492f711a4235897b00ba035c61847b385863a2a0bec2fb02fa1c341a6802f0d0625545228a0b0f66290a2e1c5c3012d05f617d897502f92d9e06b8cac82fb0bec386834d148a05f4257c683148505f6022802f0b8a176c2578a3502fa28422f0c5c50bc1098e0e7826296ab06fc5354b39837e2622386c70d15a92c7679c883e95e71e043c8879508922cfc38b8d0294df1c543948e38944b06e40df8a6e8aa711fc2a949d782ca073c2758c3d04c525fe0788c9e8f730bf417147b38b8a1dbe34d81b9180105f6078817c8c1f0dfc6bf45c98d3617a2257c69b034e30021a6c2fb095e1ee41a6846901ae10cc017858102de08fc664808b032e077c154809d0e362cfc2e482c315a917262cd84a30f6602c21a6c4af0f72035c21985dd08821724278834d0c5200bc5218d7b0f8e16040b78725047e065c04e434d8bba11043dc84af0b9213c421e860f08d2035c0b7808b069a20b2307c0d708660dd415485c901ae10cc0178a250b0205bc651823f1416065c04e8af30e45172623484bb81ae0b0c66a44af8c1e0bec2e48629005e290c2ed87b901ae10cc51a857f191a00bc7a285970b3212842e286cf040a023c21f809d18021c6c38f871d0ed61e0c3c9867d088e12bc25d876f09ee15e22e4c5c90c1f0bec4ba45c98b92183c17c8a248c1f172401785dd088213c422487890e4a02743dc80d7086606fc0dc8a35141615fc30745c98f7210cc2e4497999d214ba2e1c4a5009e1c6c38f8b3f0e2e02c405985c300e1241e0178b3890e3129c38387030cee1b043e0cd7f08c23a84231423b847e04d411d47b98f7221c43e082f912f611ac48347c190e200bc3dc833f01321c8c5f089790f8211ac4ca8d9d12f51f06017870d0f8125e601780990e3e1e0c314897508d2) (q (ReplayFast.packedGroup 6 0x33ea4a0cae7056226222dac63b0b6919164a083cd1299190632286410a81078e0f18a9484af095c56a4d1f872a0e3c1644c138946040475f4b93807e347a5c4c7811b652cce2498c88957b07b46094993973e14ba495c40b086d24864c98dc2923b0b9400e819487d7022c043805b02bd0cee19d8b3287cf0f9c1f583f307da24fa1f5c3e712560fc448e43e787ce0fac1f1892092770a441a08b92917b0eac1cd48b7916e0f541f783ed119922de45e88b707e624ea45ec3dd07b622f249ac3ef07ba24d21e7c3cf07d20f8449d4967957a2e244b389529d3b0174238803d19e2021c2828e999dca2e3a71ac49b1c6936f62498dbc9d1700f4238805d0111399e1588ad49c0b166c56a4d338b0234ca55ec6b91c09083e275820e940b15d455e47d5894a1f52124c5a104911ee61da8a048eb303c43ac41a18a7a068212fc02f04bd055e12387b880b301640ab4e598d1a123a72bc1ed019e1f4271fc0431b4938e62398b649c6f03540e6803f199d34ce2188d329baf1364391871d09962f843c98e5899af311c72f848319ad04063c981010f2121e60f188788ad3009c1588072849309242de85689aef07446144cff8562375a385c4b30e1635da63fc1cd19e5305601487170f0633fc6b7405f982a31fc02f4e35860e1744054848f002e33bc1714e338c8a16ba718c61d176a31da715c1970ab5180624586009c3b13742284db7894a36da70ac03d08ea0212708c1bf0ac1006600a8019010d38165c48e0512cf1b644b34e058da225424b3c6df12cd1e2e3c587e2986b3a640594be786aa38aa5d1c4071869072629d81c90acd06b60d68ba317cd380e2ca84569bff11bc64e4dfd860e383207fc02501fd176601e8ca908a2198c2ec45cf8b9e122c02e8c891b7a12f42304dfb807e35aa6fac03f039a35aa6f0c1e3042a1d243a381018e822cfc0804ddd8ba217662ec85ae9b8b02a400b8cfa8e1315d474b87090f2537066238cdb191132ee44580a11045179e04d87230e422f845ae8cbb0bcd2b161238f46940b1bdc33c48bf85de0bd456248b9834e06e450242d991f623dc36b88e682bb057416c88bf116e0f3c45c48bf87c20f5445f484b85d204da2e6c6d11095164e43188608ad317342c945198a3215a26decda9188d367605f84150179364e6c98f191399364e64289ed035a29aa642c1b1036a26c207ac03b050a0eac7a48c8501e935d624b86ad04dd35560e680e09a9706a404b4d1d8082380a688c02d12a9340e2658bdc99ab018c25484629993073c0b28d54998b128c53f4b7d8936031c5be472f88d620fc3978cca99670ac45b44cad819a039264fc2f5013124261bd89088eeb15d42998774983f12ac5998c1f018115be2ba80330ade134c23c8e3e993311ac7084c8d8152321e2438c6a989f03846364c4388fe156261ec4ef193930ce3c98e370f21309e25181e3189a2cfc3c88e96984311ac0474c1b8d2e155a602c49702512b461f2821694d312140ca476b80f2007a2afccef0fcd04e617c81391c0d014602889f50c1a157c066898b13aa2bfa006c007001a1daa4eac46b0751157e02380630952157a4c8c595099611522dbc1b715a1157e277846f08aa118c7468b6b16da007c1ca80ef0fcd1356254846f00c60c560238ee682130bec4bd4051821201440668971019a25a425080cd00562ff426a89868213042402889af019a008c26a83151b861e4c38e81b319551356254846f180a13ec03184630bba183424884e7190226442af814516d62db42c585af072a1f9c32c865d03fa14bc29d85710ada370c0cb8de0862b15d4534410980a20c540a480630952033423784630b6e264426a8109036227b24c8c063095211bc23185b7180a13ec2ee860d0922139c640855f16d62db42c585af07220e543f386590cba05d40fe852f0a7615c42b681970213370c3cc879b0e9a1f341098cc5021113562ba89ea862b052425085dd0c1a2f9c0d68bfd0e421d2c0668315161d0e762b584ff0ad90c5603184a91b4a139c23780490abe30142318b6d0b1616bc27d8b6b0fce19641c881df02ea36f410940718cca191a028c051019a262a028caff094217142ee833f087e11ac01483a9132212cc4d889d50f261e540a487810e2e01c47028449000e135426785950b2e12040d784a109661e5438b879300ee2f3402883150cfa0b9c63740519ae601440a48075073a3c520d0c4f9034130662178d10981305646044c0f98361e42600c5c51501068607b81a08e1b0eb46fe439d873a1c325fec5751cc92fde2bd86ad092e3c5c6fa8600978337fc3df834c96cf124c69e4b398ba23512579c17f03b12b6e34c85e0856b0e9415a4ad18d3e156a558c03d08ea2eea54dc3011e251586016856094df15dc25a4a5b807a11d452d4a6d8916120c6a54a5b82be021252ac2fb13c9294e01881af06f6041a524c25f135600c44e7425f805a00ac52a409d83720dec12f809c93271efc6bd499193fa105e20b8b5a92ef0c8c69a49759362134c4f6496f8aea272a44ac4a113f11f7e1c1808a8f6f06744e641038372040a3c4c1a7037e292238ccef51d6e180a387c5751e191ade71d80988b5b017471a459d809e35ca128c2c30076091c64c87b2848306e40d98a528343136c264416385820aec1cd410183c61f7c70e40fd836606fc558408f8202) (ReplayFast.packedGroup 6 0xe060de89ea86bb26b44d989b6864f023c4da42b586c6065c00c802102360eb415a8485064e064c0888383175e05d4679827b06162f6c290847d09390c9e19382ff13710c9e15a84990f6d0ad61b18197056a0c9c1b3835d13710d9e6798b7b07050d7615a81970032046c290847c864f065c08d8d89032e0c9c1c18cf31b250c9e0cb8021075a04445bd8ecb064e081a15ac19700420eb43308eb7175e0c2c08882b51b2e064c29f86b4856b065c1b183ad1d6e33cc3db4251841a10ba07dc521003103a614884ba80bf1fe440387fd101e0a4415a83a50c9a1f8200cc3ad00be008400c836506b230ec1c2405f8032198433280e904a204641b2836d022e029408d845502220d6401083ad00be3b2c10380fb064f3aec0c9821f064e07e207dc0190cc2199407482510042045c08d811908aa0db41b28359014a017c0b289b880bf225c07d87fb04b6017a128c35906ca008461d838281d3199400c836906ca0db401083ad04a20e0c074870d18b208c45a2817484a3046c330801906b20d94010811705c2121c24f40fb853e110c153405f94aa2c1a00cc02102360d7432486610cb6199400c838301f6045c02f85431b2e11f4118810304a223dc46988db11de23e422184d70f3a1f6c33586cf0da2248c20688fa863f1fec40083dd10210a9e44c88c307ba237a128c47d04621eda100c20110860f6c418420187e60f7c414410396e60d8c6fb405f86ba199400c8383022e0444010805f045e0d9c1b1835715aa040c4608193091a0b82081c8ef113e0954444405f80320e0c0b2825100320e0c08b811102320d74332865b0cc218ec010811b020610a437e82a711823aec100805f1c010a9e1ae866502360eb433080190706046408b825108aa0a9c1808718854f157457c82a7160d040e22a8923063e0bfc491840d083a051476582d91616040c548431f88aa180c0528ecb0aba1dba128c0190706045c08c8ccf00322b54118857106ba199408d83830232115420e814504a22be44f28aab037e1f5c2b0425180320d74332838304a21024103829d0f3d0946118811b0042044408b855d1d9626e410381930402122477b4103819a07e475d87b70ab900661ae8665075a0e041f5835d0cc2196c332838104a20eb401080e919e62bf408d8bdd0c761494213843302c60c7c69d801906161b24586810316522be44f281bb14cd040e08189fc965305f44f68efd13612c3646982d91cda2c34585431f875a0d74332838104a21494213820702c60c7c1b88279198509461d68250961b2ca477e8b1a95fb0eb457e8251845e0d8c128817495fb00841d680e90e1a0fae118852481d3089c0ba82c300760fac00c8b450816316418480e886bb0eb41ae8afb82ca0e1a56fc02115070bf461d49e9971e118425385908f6f27a43db89c293d3069c0d98a828edf1acc3b788f911ab1a7434d8afa8edf1acc57e8b0d0ede27a21aec8d506b923064608a8303562aba1aec3ad06ba248c2048021070a3c0456f4a9195862c6c4cb8a010aea3a821aec923081200841d6838506ba30ea46ac3ad070e04441c28119198610ba460c1b7033a2a42193c489064d225e46a88c107ba225a780c363187507e620581f89d67103410342459d7a087c21782451d653b9e36e8b1483f308040fc4ecb8816109c75d89b89ac7089c08b81749767045c0ee40e983ba03a40ea47898f122ecc4d481ab13592ece0d18bb28f1306e43c44cd1951e2206441888b07ba2202638c8a107ba232a5e0c3870c7e03e24dac1bf0372298a4d9c1bd136a2f044d948f3918a232c36b88ce840308040c6489d93720a7e47988c707ba2272106c29f0419008620380210706081c4f3c24b0f3f0eb46bf8298841b0a9414c4021875a101c01084350f3e083476582068f3f0eb45eb81170cca14963d98174841b1e7c1d68407004210d412382fd063e3acc10685251c351e7e20382068edf0bec34f88a280430594010452587022e14349853d0a4a0a64323827b054a358a292c48d05320a845c642bb8d16386a153c69f1022215c2a6885e80430eb41c3840700420bf416b830504da081c32d8baf080e08c4117821f044e319415d82a6826304c41d2879e857716fc686862f0df90a9e03382a6804308bc1138407075a0e1c31d8cd1040e386c332821f0576008469d8297171a2e442eb8ee70c5e20ba215c2f113cd008610f8227075a0e1c3328407040e18ec70d82bb045e334432d8baf04621c34123811b028a063c2448485091a10ac3048b8d06260a5c1518c7106620a8414280211d9e14942348ee70edd3bf634f81bd09a6237a773cee705de0bec5764ee793ba0bc44fb476f8ede3b9c0df81bd135d3b9e44d88a30a9622623b7cb13130e1dbc5194ecf8a1e118a15dc2bb063e34ec5c6848d031d3ace1d6838702ea19947594ecb880e091c10f82011e5210d403080cd003e01140ba429982323b2a14ac2990529390e0628e429d9b01740b78ca09ca305bc02e84731ca12e4e24d8b929d6317441828c69048e181430385a70b421c4c34586470a7a123a6a9c0291aa62fca750cdf1036a1f5a671c01719c537e601b80c50151319e1928c66852b0a5400f4c8d860632326d9c68d0d8931062778c4096af0a5c19e4ae789562d5a130c4871bf1096e2e882e080df009c037400584c2001412d494d8d26))) (q (ReplayFast.packedGroup 6 0x16540fa80a703a6180c47c889f0bbe30ec09e40a782360a9c32a847d014e087c2a58245114a224c0888255114109162ef825b15d1087e46689010222095447e41f58042017c03080e900f203ec00c821f02360a9c0fa82f105de0d0412281d308fa029c134854b1116204403d8b7e82231b5c088426984b627ba122c8f907ba23220fac2510236008403080e900f203ec00c8eb3054e195410383fb04d2091445188a50da207d2146c165087509a644f87fb0dee08bc21d425598762f1a128c0e900f203ec030805f00420eb41f5829e843f229c45983dd111d0836326865311f907d645188a5114219ec3f6866a81f7089c75a407980f21264106822717ae045c0fa8665070600ec07d420d80f20834118822f16e61c32106c0790032046c21d820d0de6074c23e420d80f2018400c843b041a15ec473420d80f2081c205805f003215c43868b73045e08320abc3a50a3501e603c8ef1075a3adc6b686b30de6081c6018baf00c2102c02f801902ae08360b4820c832b233c46586bd0fe61f743058671118e09d444141579de2203203cc0611d66006403c843b044e08bc08d88070876089c1178231075a05941c3865b101220442a58b15014b1b7436988fe80f301e40b480a4826319b43ec81198fde19ea052c3ad00be006401080a5059202b6132826d05b902961038c0300f20464074819500c2102c02f8019014a0eb408d819502ae087c0568a4f178d02b6056850f161e2c7c34f88fd10fa222c471813111bd087e71e820d8fce0382056caff01ca03842ae40a5875a046c0ab8ef51b7635b405280e101ca2bfa053c8c504aa23aa03cc0e91806065408180210706321c1d681750706010405680a704d201e410f4195822e075a074c20708160064010811b01d2121c2468191032a089c7788bd7022e005421d8665070636345d980fb841a293a074c05f004203ec08b80e8841b09b463d80a883ef14ec2b241d384621bea0c6c78b08d9044633587ed080103ee02f8021040e102c75d80e9980e0e0a030c2070816017c010819700c23aec0c88383091a301a030c01900c208c421d857b118101860cb82070816017c010811b075a03a407d8ebb022226e423e826100c1055e22b8dbb17bd04460cb811b022211f40108207081603ec75d80e91181044607d83ad1d6e074c0cb83ad1d6e35b433080210d6a1a1c63540fb803203a4103840b00be008407d8c7b0fce037c1d683870cca293c1c140fb87060eb40ba803b032e03ec05380a5090a09a40c8810300ba087a07dc19701f60eea074c197040e102c02f8021045e059407480fb831a064400e8c2e81d3065c38683830f12010464640c99222154448a4061980e3ada02fc409040d00660748409040e07dc0748357069e0ad41ac840900be006407d80c90206055c088852300c211a41d6829d1c52087c226843317360b6412840e980be00642878483022203a456f8383041a119a074c05f0042121c074828c843f0eb414c801f070600ec0ba415780be0444243848300420c8c05f836305c1044602f84870042055c1d68385043e18ec1c181651d72006429180fb00be121c241811106ca0a841ca82a51246187c36686fc854304441b2828d8032148c07d81f700c23acc217828c843f102415082068223008400d8e8f00bd040e1d68111178103a61b282e080bf006429082d306d20d641b283ad043e0e14324805f02363bd475c8bc7022204640fb81030192018419f802101d210a42178d7f061103a623e8165113a0a9c66880e906ba231412ac3dd113503a647e88a311660954074435d98e2152c77343278da223b2184c24b003d072e03384a703950b4e02f82d30852279c21742d380be087c5e381f700c20064290816512461034146c2d9164509464fd808f1609087e10f805f048e0a6210fc3ad15be102427141f98de623da02fc1f700c20cfc010811b075a0e0c1c38baf049e192432d81f902ea109c1178ce902c60a3402f821f048b31c447e421f897622020fcc3ad070e19943d9838283ef032400c8227022e075c0fa81d50706126403e82d28193006401080c903ee01f404081f917ae045c332838306120b4c1228d3b14d107e60818dd3090a29941c141f7819200841d681f5020612145328191043e05d20fac3ad1ac5040e1b38d1d06c60e0c08c80ac8193006401080c90222045c75d81931d7a087c0fc84890a1e018c1288466819300641d680c908e605d202fc24f067e0d3c02f40c9875a0e1c332865b0c760e0c030801908d2008408d8231084e087c1138433056e058c0c886c9064e07dc173836505b2030658a89fb14ee3b645824061803200841d681970182040c064806107060e1c122835d1b2619942138163064d01860818197003200841d681111d76064c10f81f9091207d4287820d00c2119a064c1030182065c00c8021075a0ad4117807d019205d408881f91d75040e060819700320eb424f82b5045e01f4460810302e9127e3db823102ca0eea1f5cc3b1de90eee0cb870d0f110d76290870c864f3aec0c68d3b07050ad667980a502320e0a060c19706c60ad4118832701820594386432799e605941c140c1804200642348363069e0d9415a8427043e10cc06081650f110306173819702360adc0c88ebb091212142468c77070603041b3862104f60c2c1dd832706ba) (q (ReplayFast.packedGroup 6 0x6e413e4525929e252c36b8952832b0e5436085c0828f327459784cb0b2a14a42ac400185e6065418c8001028d14865e687a50ae61a642a98cd88a3708bc61b44f78d161ad227ac5630b6113962c08b9e89c7089c61b437d82920df226bc6590f7111f6273847c89772d1c04d43a79afe119a0aac3a70cdd00660aa8018897318741518620893f124c2d4860488db00b464f444f89261142080c4a3020212d21ddc6990ae60eea226c2711719112e20f81b30e7d10a6702882c88030f6444841118ae6044467243ff853e2e421fdc5390ad90fae25186b687771eb41dd43df92b6257436f894a87bb11cc2de8e88879738ec6b243c38c2a1c021ddce3b17790ed63138e0c874b17b42fd848e84bb11ac014825c8497092c1978ec485c30c1c2e884ab066e3b14170801b018633bc1504385860e126c2e88609008235b45c88c69048e293c1998dcb0512071c1d58bac8707039c29984d31a261dfc3c28b3b0e6e2d746574369893600fc0e38e9f06b203821b3c395071e0b421b2cb8d169a0b7a1b1c42105d20d1a1aec7830f2a39ca1acc30d17d50d3e06a8c7e864f132c227430985e635ec3de87c7167e1c945a8800117790a6e38e829a85b30c045368b5885a70ac474d406f9d0e01ba164c4a308d639c215ac0f1038e00fc5c442a78e26181a152c1c71bf50a862e8849b091d0a7e14b825505a10a765b68cd480b3050402c4291852223fc36d88e885231b6437088ec851b11ac0278c150e561bba13cc5d1092631a412385a900923bfa134cd9d03f909561c7833c80cf019c2df846284a3126c1838df882af0c643de87c717c2055c3c687650f321f541a386db1b85091602e8473168908c62498dbd09ca322210fc045158908361da8678840f1054676412f8cb604ba0a0c1411cf907e62508ee283c3132c70141d3894612844d3419f85da2b520cac319094a30d20b4c46b1d09055e3de878d0f8e1d9459f83190faa2d441a383a107fe00347578681197104f627a84588237128c61a41198046376a088c7bf096901862358029009e128c2598e0f00c23a143c8829107462cfc49d80b10eae040e201812d0e2103ee235806081d3013c1e540d990ba217c3688860819300bc5e2844a815b377417040a7881a1b22052c19f10f101e60718cad01bd0186251870a80bf018402f854f0a962212030c913122a1534445405f8192221a010c46b1e3500660108019075a017c1ca843500c20a5c0b280ad070501861d6801900be0e5421a806102ca2eba030c3ad0032017c1ca843500c20eb400c805f072a10d41178021014a029c42183ad0032017c1ca8435045e00844208079075a006402f8395086a08bc010881b075a006402f8395086a08bc1188021107a00641d6805f072a10dc21a82050aa21b3c06c8156814f01e41ef83ad0032017c1ca8435045e08c442f8079014a00641d6805f072a10d40b28019075a017c1ca8435045e081421b83870c92153436780e910d502961d6801900be0e5421a822f0236215c03c83ad0032017c1ca84350042046c11783df107501e61d6801900be0e5421a8227045e046c40383ad0032017c1ca8435044e08c40528079086e08bc01080a70dda2032074c66b01b3314c2bc40a79012203c34b820d01b1029603c801900be00841d68395086a08bc21b82270462046c40886e91012040c14e4079875a006402f8395086a018632d8afa80bf03a403c80fb00c2081c1fd8eb3003200841d680a51d6e2ebc053805f02221b3c37988f7023618d40ca81190c9a238446c840104ea1fcc44287dd0ce1044600c80a5175e029c02f80e900f203ec030811b087608bc081c8070c9a203a053c6f10519017e00c80a5014e2ebc074807901f60184759802100be0444601810302d2038a098c0570175044600c80a5014e017c074807901f601847598021087608bc081c80901b3095440040a784621bd421d405f80c203a403c80fb11d20184074807901f63acc010805f014a232c1d68eb7187609a411781f91009029608d80211d660184074807901f60eb40538dbb027a036405288c711ea236447888e5041a0442052c0d9027a03a403c80fb00c23acc010811b0232040c479821f014a0c9c474410382360184074807901f6036408181198c96195446e41038236008400c8eb3040e0fec205806101d201e407d80a7027a017c1d68dbb03a603641228103053e094408d81e10236046409888de8233046446588fd0cfe10042a587f10f461a842ee8311101e091c13c876b01c5046633581110fb2046446641e191fe2384467890110fe223433583a50a9619fc14887d90fc61dcc38884f70af207841e1429f8236008400c8eb3040e0fec03080e900f203ec053813d01b20914117829d900209a640782558222204a122c3ad11ae23ac32a824504a309b4165413191ba04c4442424591d2221c09888ec843f2404475811111f907d62498cbe81b30eb40538dbb01d201e407d8061040e102c02f80190236196c5e38387051a300c0b4852317ba2bfc2ae87e701b1074e4548877114e22d445988af115a1954369867b02221fcc45887a109721444455413d814e03a403c80fb00c2081c75980190462074c21d86cf0df20eb46dd88ef07f623e432888f711f604c4444826d1a3e01ec40640a781d201e407d806100be3acc00c802104a2) (ReplayFast.packedGroup 6 0x2bfc12f8a9486e70ca42ba84a700ba025c2398b6313ca124c6448da30c6a13fc0ee81fb014a2702194c097156d097e2498829188d025e6908096841f128c50341538456048a04bca39012e157425387fd040a01a41b98329041e27d412f87a915aa0bd439387230e361c7c3b18b3f16761cd45918aeb152a054c538432980962d6204bc9f5012e28e402e832908e60f745b184fb09f20fd45878ad516461fbc5754329894e01742e5862701ae05bc2398ca301162d8c0ed82c709f61f4c19484270c42106411a409793ea15ac51c805d08e60f7408f8b6309f613e41fa86f7161e00bc56a854b05ea025c390871d16ba1e4c3c584b709622c8a3c5ca7d0fde29823a1c1bf1df11bde02e847316c613ec08f816f005e189c06b8e9105521f4c213874303de08d417381970e4e1c8c38f87530e6a2b54587878b14e115ae4fa84a700ba1ff423983dd023e2d8c27d84f907ea28bc12f83c10ad62be41f5857316090fd603386250b02300c37b887086e7035c02e83728783189c1808c670ed225fa1b9cecd08e6005c7488b63058e13ec1948d34855f189c192830106e5054e210837b0372039c1a583f5020e0abc15583c101d6054a007c37b0372003a3fecc8b1a2a124c644847100ba2d8c623859f0b4a129c03385cb0a0a3a2c1658393071e0ec427f8829040638943fe486188e233c465880671691137601e847509ba113a3a1c32b084e0dca333c4930716199c2d287428d5f071429d86af1175217e7138ba090bb125c29d8ae68f17134c1bd800f801e0432153c49b060e0a9c0e180aa854f126c15347798ef21e2a357c4970716199c357856c8f0b074424b83070f0a35aa42bc57d04c633240b284eb0d5a264a378c1ed0de1210e3128820908306d475587230e421d8c3a58425884a311241ecd070b6719042a0863f0b651b9e07980f10a811a1634286e70d6120ee078801e905b1b9c70546fb9c4e1bec35848299b56123a263c01f098e03e2167c2cf06e1206e5af87f090270bbc5f944bb85e612ea404c0cd00ae00ec1238f4b183a007c7948c5e8f7b125c31287bc900f14fc663405980760c1402c460b8926311a18ec1ed1c8107a618e860b03d1072624b84eb0392083a402c0d702de38523fec1db047102ee18080ba878f077440440bb819e2a6c4bb8323003602fc05d886f03da356a056c301078e02b23fcc2a90e191fce2ba81b51df11fc634f8c4315010cce19981f302611fbe175802d0fdb15cc1f54521805a0bac1f5410f8ae612d43c981110a42165408747e385e6376a3f0cce31b411f7e1238b9118d206041e287dd803e016c19e47db83ae35aa3ecc0c718d91f5e12380fe8f0b005c07f45cf941200cc507420f841e2f4c4eb42a7860e17442e782a6839b35ac0e687848f8f2a846e744e589ca14aa2a9c69f0aa631d230dc61b0dfd1efe61f8e0e8f7b172c68c4423883e108c57a47b98aee2c8a3d4c98b0f4f322c57f47a38aee2b62001c7930f361e9403b874d0ab62b44001479d828a1e723d0c0151ba91e7e2ca878c8f3b132c325478d893617445a9478b85d20dec34e83f88f0b03846e447738c96316c1d68eb68edf171c049c0931bb11dae1808d748ecb15cc77c475d83ba20321a6c34d0f7e07e23abca0515691d1673f87de888b1ea4222473f8c522b7239dcc0f107d1cde26987328acf3cbc73d86a50a6a159a2aac4d30aa9081e086800916a1051e178869f028d01665c882471e6e0cc4669820700b11cae0fc869d0ae6315a05cc94d05c502de0208b9118d2091c1c280b9016e0a8400f86930e4b131c73547198f4e1cd400140ff8ba20a9a039c0270f261e443ca87810e2e1124223807304a603fa388c73b02a11c36210834a8e1731f462746fb8c7e150237cc2e912111bde3518d1a8deb14bc35e852c8de73a1425182a9197a3bb2378c1c11d750b962e882e48263032c09843898cce0eac1c446dd991628ba364ccdd19511b1e29f8c4a8d7b198c631410f8996397a085c6d50db221aa001c10f0006042a1f8c3f107da20c235bc3ab04ea3bd235acc771cb21b2232cc65909da397a1e1c3c30e0d1a9e02e84a70d4311cc23046879cce2baa33fce6715c519ee360862082af17140ab85e281f700a407d4671852e187a337c1af033a292a1b6c36d179119b634286571a150e7e1c98c9283ff0e7c0ff86c68cd7103c634409d852e3ba2018c0310139196e24d8bec8ca701744f4465188ea3102326c3e912690f7625383dc84f30c1413c464b807e3cca033c4a700cd173e00b8dc882e7121c2e7409d85ea0272015c02b02e518d623a8b4a8adf06c42b74051840a014230cc0e501c1101e2038ba88c171d143ae41a38c1606e40d189bc8c17291c0d389aa886f101c3058436881310244cc460b86ae32922f6cc690bbf1a2c5d040c3817e088406145d987222dd22d8c619172115ae45f89db05d2273a1c1c5750201003e00782588067068c019838285ef0bdc56a4563890e17622b0c49109ce246a2aec53b180915661e48c688aa3159408e856a81ef03dc735454f84fa2be22a5c54b037229aa2a5c1bb16a914a62a58045007601042d485950a9e154457c89ed14d611ac294455193ea2bfc6b38a708a9f26244b589831ace25ca2a6c2ef15e9152e2a584890b4200543538e6b0a6a35022a5c65d0bf617b42d08d268a53))))) (q (q (q (ReplayFast.packedGroup 6 0x1504261846f16c5088e0708c548433017c052849b0252129c10c86250df620f41838efa8433017c052849b025220f43c641e98c0a2e9479141af96e22f7c0e180e080bf029402f849b094e172c4148d0480bf017c31280a5093604a40cd8097015606bc0f482a504bd07a6013846b03d20b9c10a821912823a1412e41e988d6009c0f4846b004e2bac1588e85148a15cc2108b86835f2bfc013846b035e08540f4846b004e085c2ca8efb0d2e29c426984771cdd085e5d38eed0ae6128c51f4215807e071c5f541af88d60b3401385f7035e07a64a08222835f11ac0138aeb056232ec742869d148902ae17080a480bf02942e5849b04d2017c32e8b4e80bf017c052849b0252129c2e58269033607a40cb80971a5a162c5da861d0d6a06bc2fe86e90d0a2fac0558013007e038456584630716143c11c818902b906be24d8dfc80bf066c052849b0b9609a42ca821503d2017c32e86650cc6181c62d82e7042e097a02fc0a50f0e018c04b819b093604a425385cb04d20b342ca821503d2065c696858b1c8e2b2c5da861f0c3a1404287850709f61ad4286864b1b320e2c1de86e90c0e0b9c10b867f00be2a9c0d78a6284d31e34052425f95f206f453342239d0a28d210cc1bd14e1085625385cb093620a43c641e9894e172c052849b025214fc0cd8531012e08643028f230b2a19745d282cd1a5a162c5da861f0c3a0c4c33686e9044608540f48217051a09761748a288447018c72383391596140428784fb0ee60e6c1c583bc84330c1c05242178d0e09720cdc0a5042e129c2e5862709360c340948f231c4e181410c819b0b65086624d8f230c0a197419a421789361f8210ac5cb10522bfa0f4c46b0d2e111426584d30ee629c20d4cd2d0251069648a86d5122d04060318e191a5e038a052c0a515a902fe1778ac6816314e429b80be814b025c052898a815b1df460240a593ea02b405280b1094e125c2e5848f0a7214dc08040b18d0e02c2080caff017f36a42b040b188d62bac6b282eb0e46354c3b185950f7a1c3459140ad95aa2c3c0568097131502b605f8097016203740568573059a1a1c4218b22815b02fc04b80b101ba27d405682cd14721a1c575881d0fde160459140ad956e27d405f81b513ea00b40568a38816302fc4fa80b10ae215d42b98ab71842189c57f8325094e172c6e8861f0b7e16f4591846f0d821afc1088ce9167a149a058c0bf13ea0694058846b094e040457f40b1840a0cfc3068a39005a128c0278c490dca1e4c3c887950e3a2cfc38b8d4b016202cc6b7812d08060ab40f441a5864a27d405f809701b6069423480670c4e0c0416782ae834b00b41928627094e025c2e5861f0b7e06945e782e71cb906962518a38817f025c4c589f5017e069419b8573012e38643f380e3043207b4166868716462a5431281a9111106964fa80bf066e0692108c4f909f60fd20d2c0971c321f9c0718223043207b41668687152a06a444340bf80c6305c05f8575156d02fe19687e703be018c60b802d156e37bc390874b168629c46708aff08d602fa0cdc4a70203124c2e5862712fe0c046338d3d10522cd204bc09715a902fe14d8e48812f025c128809700ae0334255810113ea02fc102821508e60f745b1806709f213ec5758d6505d61c8c39087630e962d7454a819b034a2c3c6a38211164615dc212421189d2172c31287b50af607f410b41a580ae11cc5b184fb00ce12ac7448205019a172c2ba8f2502f6069434b8b2314e218943da85ad073607f41dc83b1042108564fa80bf040a025c08084ab00d2172c10a82eb0f522bfc12f89b9161e124c3ba8c88842b025c4fa80bf019a12ac2e5847315c2124c6448d4519163614265853115ca297c2ba8e4e817f27d404b8215017e2ada10bc057019a307c19d8d9902be19d429740bd84d202f205fc05708e612ac065816f017e022c18982a916d1085604b80cd1ab22a92108c61b183d05ee2ba88408203040404b885d02ee2c3c2ba89f51aca1c843a58f4b03be39da0bbc0cd15d5040604b831d156d0296253876b0781025e51c85cb014a126c64b85311b62129c04b84a30202157429c81fb0652078c5758a95083e06740bb84691d1216f429a877d02f6085410885710aee051459186730a5d05ee3a487470e822cfc72a41778aba2a5424d81770ae215dc5918d750d5a11cc1ee8e75014220520bbc797042904061948177161e15d40808a9482ef2c3c0528db10b96126c64b853102ee0ca457584a30aea107c0db83dd02f61e4c3cd87a50e9a155477082170f3a29c20bdc49b0a7a14fc3238ee309622c8a0bbc0a5012e05dc36e817b146105de3d384a3014a36c404b817b0c6a2be4571857502ee37845464177894e172c0bb825e8c6b2aac0bdc5cb0936325c0bd803708e230f43ed44b18d520c1c137417b9b56311a052ca3913ea12c40528097065215740f1802f0946129c3db876d16821c6c0048b3b152a05ec2988b588ad715ec43844b18f4e02960528a3886e7017471c40ad89463be2052cb0f014a0ca4251857513ea06d40178ef8814b029457c805d08e62d8c27d83dd012e124c6448c47167a198c2828cf11d16037c1a980ad0fa5029619484a700ba025c2ba837308e62d8c56684931912368c31a84ff03ba07ec0528a8686e70ca42ba84a306e606d40168ef884bf) (q (ReplayFast.packedGroup 6 0x7fe3ff87fb07de204200ac0151e8103d621282d100b2017c07a8425151e20320e5c36707620caa0c8c5fb1d61063e25f83a481eb01142d382491a5a063c078875919861d6c695824719d6379a060c6d112bd0166060805d00be00ec11d840d00b202ac13981cb07c203d40ed819104ca007c0c08c688323017c29380c081eb01740ff83870c76172c293826519f6099402e81ff175a3bec09780f50b620a44203840b03210f8602f805d007609b423980868523042c25c42738182017402f840d00b2072c0ff8bad08ed07fe01d82c5075a020a0e5c5010183017c139805903fe17d409480c10b66076a060c059081a08ec05580c116ee09cc0ff85f7094e17d47138ba107c20d9c094805f18ee10542588291046a31945bf850b03950a466c985830522200a258ccef18d10f860de839f90061ffc1f087fa83ff03042e584a70156017c02c8367065609cc11d841516ee103425881dd03b60e7c5b7882d03fe0a5614a884683ff02ac060836704e6172c253805f00b20cac20684b10476076c1d58c6907921ac43248cf7076e105412781fe8a470f8441b41ff90ca1fdc41b81ff10a912c602c840d05a30e04406429590ca1b644344273896202ac11d80c1082a2ddc02c840d00be172c29181db043206142d88181192e042c2fc854d075609cc14a82d08a9b08fc29fc82b0f9220c2291c4b1015608ec060841516ee0164206805f097216c408544b9837a0f4c401881104da0f943ff441597b2072c286806687a706f41f4421998d2017a0c9c86710ca1b7c42340c1815608ec253805f0972064c2aa80c1076637b45c840c180be016411d8193043202ac20684b90b960c7430484930b62042c060823f8a9a280210cc12f0a22148c1438b628327064c02f80ab047614fc30e419380be129c0558059081a08ec25c855d0326086411e831d00be316425c84a70829086602f8059073e076a0c9c05f094e08ec25c85550156017c2538059081a08ec25c855d046a086409783d31df634ec1f4878903261da411f43e9900620441f487fa87a702ac02f84a700b2103411d84b90aba17e41e9878903de04a463b823f821606f210cc05f094e02ac02c840d047612e42ae823f046a092414182870bf20f4c3c481ef0252086469685130a3e19a21e9c40d10060f4c408455d8876364c0ee88030846155440883e50ffe04bc40786df15850f4e2e583d307d220043fd8cef0bf2325a060c419018112e6258823b00be0c142f682828433129c20085bf16c6086428483bc847708ec25c8059081a18940b7855c847712e431280ab094e172c11d83b706ce0caa11dc05f00b208ec31a85fc8477017c02c84b90b96092411d81db0b921aa47788d2d050617fc64b45c98c4a11da11dc05f00b212e411d86a917aa187211dc059081a189425c855d0b021c1c11d85c90a22072a2aecd930eb912e6206805900be17f425c803b00ba157404144b98bfa129c2e58625081a0164055805f0c1e186c25c864d03b6160432244b98dd210c425c82d08c9b183c2068581047d186e30785fd00b2017c30d85810c6a01640ed840d00be19161cf823c8c37183c2fe840d00b2017c30d823f0c6b2ebc30ec3050505186e2c0860f881a01646c981dd0c4a20322fec6250961173603382188b931c0c38386c118a116ce0c28c688703152c1c089b08a7b234446483cd1175103629e840d00b2017c212803b0abb0b145d682888aab17dc2fa885f0505153e611801e8a7f101c634440d8962129c212805f0a7a01fe03f840d1d1114f6212805f0a4f00ec69c450180be00ec14444b180be11de1828602888b129c19d8f3e884b017c0558d2b01b91066585846b132d07fe08281fe882b1004206c6171721042e426810b0b9a212211bc237125608fa200c4670a0e118a19cc4a70c2a39a214bc04501e2330c2e4405980be016402f833906fe02ac20082d1052e2e42200c05f07eb011469c418f81e2063a1ecc05900bd0f3e1e78645128d0f3e1e783e507b2250a1e7c93707a624f21e0c33b078a1eaa04bc063012e33521cfc17f18d10a26123830505110cae1cf832b05a10ed602287c48677106420a86208673017c022831d0ecd0cae59b867085370cac14d89f2865706fc0d38a928653197c5ce431d860a017a0c7cd2d031d0b8626f8e6a859f22dc451840111250abe4af895b0db2252a14dc1ab1389097e313832b1ba21b045cb41bd944a26dc0de89f2826f097c09b864d127e0f544a2427d93f609f4582428d9402265c6108b0a84d309a42a789ea84d315cc53b89fb1ace2c1212ec6270656097212fc41d079e04da12ecdd1081a0dba111c60f1b2108667798d7f16c502ae341805e814b1c3c3ab40978a02119a02fc5cb014a017c10c80ab012e126c0948eef0a72126c18380b91b8a005c07081d11ad5086624d8129094e172c313830d076a35d469485bd1c61017e02f8ad4839b132c6ff41a58c4a1bea02fc09700be262a0cdc03f09362fac6aa80a880bf029424d812900be1904055819b094e025c10c804304ba189437d81cd044611bc64e81a50d262cf20d2c2cd08de327459784ed167a17cc1c5868f16e22f7c114822b0d0e097c0d2857310962b920d2c1a5121d097e4258af4839b029410c80430156066c04b81cc84bb029410c805f093604a42e583070172129c00d8f231c4e) (ReplayFast.packedGroup 6 0x19e20dec4830c01064e0de827c815b016443786030b4202b41088b2d1cd102b6111805907fe180c11180dd0b4e16844378059045a064c0568413040508b6301822301ba16a42ca805915ea1064053866b045a0cf41f483d307320a5c14d42038cf2080c1c882548447180c2d0886f00b2088c13386b7045e058a09bcd0d026d08be09b840f1a69088e02c86030b420dbc716875106ee169c2d4886f0446259c146422d832e09f2111c679075e30e4009821988ce1434231407d845208b403e42118076050a101c0dd014e2bd44b380ab0cf2216c1c885090a3e36b20b1c26705822cb40b1827702820e9a100c85b10ca1b5c43441d9860a1f5a07fc49701fd053e327814e839706cc79040c58d9e0312032c0651a0102e624680b8835306cc78c41a588ea196204ec3510139053e0a7837c831f0bbc225418380b2350a0b9c47102e503ce07984df1b2204920c0c57d02de14d4297416998d2177c1444167805205a20aec0df10b505663478647098612fc29540ad973e083409b405f88e615aa02cc05f015a0c1402f80590b96125c12484a71a521822056c05f0b4e016412480ac828701742398b98825f0314052412980ba11cc0338ed68183256c060895c823b0e3c1c8847302be060207ac4a70f81036642288630b261b8443640c58aee281455640ab8ae62b92053c82f10420d0441940819ea22a8a03ec07d10b501fe4af895d0daa252a03ec8690da6219a03dcd7f1b7e0e6a02cc05900be2de403d80d11ada126c094807d03ae060c3e7407d80be2de406280d1093604a41878d6d094e172c10a811d03f601fc03e8e0d04de0ce41b68473094e0174744806702ce185c20d8d81030101f6253805d0252389c07a8e6b04d604bc261807d16c501fe187849b0b96196c0d2860480f7017c2e58059061e126c0948d6d00f6070c08e8c6a80f7017c03d85a700b2126c094830f1ada2de412485cb00fe038403181a903ae047404086250bde0db411d81368103126c02f80630252010418784a70b96181c2228e270dce0b84661801f1b22302203fc05f00f6169c02c8d6d0936092425382d51c4e06a43238ba503ae03cc03f837f1b22097c6bf407f80be01042d3849b094e0b5471382490c8e03cc6618129097e0c3c092807f166209740ac407f894e189c020830f16f2006c032828102c60d4c3608dd080f7016424d805f00820c3c25385cb0cb61814713862517420a2202cc05f094e02ac02c80a70076036403d81d90286017c0c8805f0492169c2f881a903b617bc2f98625094e10ec03f8bb702ba02047448615052101fe02e807e8287129c053807b0156172c0c7840900be01740c88142831f029c03d81cb031d076602e8ed10a221a820e5c05f032300ec766418f80f6036402f80a700b2364c0ee818f176e017401d8473010e09c41cf418f80ba017c03fc03b194101ee06c805f014e01642d480ab00f6063c31284d7087608bc119807e831f01ec02f80a700b202ac25385cb0812146c239818081eb017401d801f0e4a04a203fc05d08e614bc5b184bd19cd01ee06c80a700b201ec02f805d0b4e0e1c1c9827b04d6172c6c8807f00be156407b407f81f2190c67d407b814e017c01d805900f603d4253807e81eb17cc61c805e80f7029c02f803b01ea01ec1828c3882bb017c01d8c3881eb03d406c84a7014e017402f803b00b2169c2d482490b9611cc5b1808909f613e41388ce704223d2473589490d8608ac310840f02b9060602e803b01122d8c13381411e91050e01d8435186e3c1a097c03b01e6063c09240f580be02ac69580de81b30f64053c05f00b2169c12485cb014e17cc2f885ef01ea06a40ed878901b20e5c094811d059d036607a8059014e17bc2f885f300be169c055812f070e09ac13f8bb707260e3c0a180dd01b2080c11a414380c6131c573412f80b2029c2f785f10be6017c2e58129023a04da08bc201063d03d602f824900b2169c05385f1035217cc2e580f500be092402c85a7014e17c40d48116823b1a4c784411780b2029c2f885f30b9604a408b801b0171045e1da805e81eb007405c812881b326e41f440a780be01642d385a90b2a02ac12484a70b9603d418e81170812138c09781dd03b60e5c0e5821b1a5a00543d583a517220f2461c83311cd6004c0a18c03041a04740ee822d094e10242718197014e036423484f90a59036613e826901b1050e27e8142825f017c07a831d0b96129c0558117039604bc089c113002904be02f81170b96129c20480590446017c05585cb094e045c18e8045039630e208ec22901c5045e02f8059023a109408b85a7070e0e441c98bb7025e03d40ed81dd032e16a42ca821902fe2b243b48295083209f208ec059084a045c253805f0492172c2d380f503b634b41d281dd063a16a409b817f030214fc1e08b9107920cc47358ce909f208f426485810a2a144c3b48295083220d41f78850822f109407a8191023a044c08b805f06fe129c2e580590b4e09246c88d7f176a0cec1e0845b08ba0764272823c8323017c253805903220c74055805f008a109407a84a70b9604dc29f826503822cd45c88c39081e0cac1dc86ff052a08fa132c31d026e02ac02f804501ea129c2e580590b4e09240ec80f107820f2461c8e6b06560edc26f81248477044c6c841ff83fe0fc441c83f3104d))) (q (ReplayFast.packedGroup 6 0x27d40c38ab705e628e44c584a709462f0c769871b161e175c59f8e231b4e14ec54a4187830e047608e8c8b034b2c8455b89f503722c3a0aecf4f156d047601e8c8b00ba11d403384a716c613e408e80df10c233c452d8e170a2214140ae8c8917b604bc24385a30d7e1024382411d807a322c08e81a50355047602e847516c613ec27c811d09da14142ea8e8b088a3d2208ec475094e019c6448bdb090e0474222807a83572a7c4e98acf05e615d40d541a585da2adc4fa8b0f1aca15d40da81a48393008c4aa41bd9e0a1d54002415785da166c0ab41599c4e13fc37e868d02b2123a0dcc4a11da906ae0da8eab034b3b4c098c7230e3a11e423d8be10f26396c26c411585e6171418c84a5061200045a887d51b6e0e8430882930b76014c202838c8097129c0258c24818311c4438407f892633f2010c6cf00fe008435c80ff018102b62d48ef480ff1b3c05640218d9e008403f4107805211ac77640eb8d9e160c05f40d59b661b14347848e817f10ec211894a817706cc77c40ad92be277c5d8802184060f7a00ac015015a008429d8d86804302b4010878513e900860568497002a1b3c02c80bb08420bbc05f802f0e4e1c8c3b1834b068e0aa418980d509420c5c01084691316032c09888471d7a022a06aca99034e018c25480c31a1e234205fc2ef08421b3c7308a8b034e076403184a901aa026c5668723079607243bb86d3034a0c4c1fb83790186343c1df853c817706e407580bf02ee02ec4be40bf88d620fc3c981150e3a069c65540ad802a02b43c386cf00b202fc08389eb13f215cc05d89dd084206ac72689af198e201c2448485091a07a455e82e712d22fbc75889d2835707b43c3846b101625a2083c059002a02b405f81ed020e3c7405d8ae505de00844058986820f00bc2b9869d037e03ca05fc78713c62bdc72b8ae11d2a2eac08340ad802a016405681bd035602fc4f541ab815a06ac05f8a8f03fe27020d5c42113f22c4c54c80c716fa2de42b9869d035614cc53a8ad70ef2155a0ffc5330e5506f602c8015015a02fc05d89dc837302ec57040ad8d9e025454780ad08420bbc04d87230e3a1d8c3c983470626041c0178b21062e370c23585c301963862083ce611dc62bda056c0ad01d6041c05d8ae4822b02ec544410789420452056c095151e2b8457b80cd0d3a02b2075c0bb15dd035606a88fb12a6086c11487d081cf0c4c08040d58d961d440f987e6817f031c153403185de039a00ac0d50d9e016400a803101d6320c08380bf084206e45178a2312da0ba423582b106962c0441f41b983721cbc4c541b9959a260408bc2e905a502fe2508ae1158e02fc4be410796062bbc56b8a3d131e00d42358ec281d700c4367801501d628cc5178a23006a1b3c728896d08d61e7c10b40eb820e016406a86cf002a00c407581170842348425081bd06321e640dc87631b72066a0decee3107e11ac4c341b98f261e443c08b3f1996261c4b8879f196d045e18c84a115ee2b3477181bd0f31041e06a8aea81d72c0c5778ad7162628f42b984a3096a1e547288717131e11ac67f40bf806a11ac3cf8eec806327d406a86cf002a045c02c8b21006228e418c81c906322b3405f842101cf31cc3934031894208145708ac71456277417a80211a2205a452f81b906f600c43578a8880630dec0dc846d0e3e1cd438d8b3b167e1c8c3a9803501ce041c08680eb0886001401882430571069636d86d307f1045e367801501aa016408b8193094206940ff8a2b134608065198573079507fe57589f5063207266b28723037b1d8c1b141a58942274c08a8ace83272bbc56b89f916261fbc51e4115805e045208bc6cf002a035402c8bf11cc212d43c9871d15c2278c6b28acc81ab045c06a82a6822f045c4fa41698afa072208bc6cf002a05a406b811715a905a602c86cf002a2bfc56a82f516421284010898a82c70bd41f5411785ea1f9208ac5730e8503fe0d2820c802b005424d8d6d0386076207bc0f7113e247c1eb892481ef03dc1f683db127103de46483d51175029e15785250dc21b6c4b24015814e016400a824718d20c145c8868b081e2d5c19e8399072204546a480ff0a5203dc28e411598d21a2c08b8ba50229045e634868b060a2e945d68282822b01140b440ad8ae602b4079c63708f21d92056c023005e3c7c3958984814f029c24b81d9038a0c2c6a4857d1a49029e05385a916cd029e00a80a718d21a2c5d287b30519029e1858059002a2ec46348b910d16029c04e8ba1174a0a0a053cc690d162e445d086b1174a195c64783530529005600a84970ba20c14303407d972200663358b56802b005424d830f1ab90056182801500760164056886f0c063b3406b85d916d639a200ac3050c06168443780ad00b200545bb842702c5005602c80ad13be00542ec80dd1dd2029c57a807d022e101c0ff4015815a10b42138d7f0c06169c2d08f2300b2277c00a827f072e00646c8811501e6044c6a886470f8e1a5421b8588802b02b421684271afe180c2d085a90b2a21bc02c81bd13be005410883711c5a0e9c200846309f611a471480450402064a108c357172106f65cf820d0c7a169c30181bd061608442ec8b770b820a1c10c40ad860a02b2108c22d037a08445e584730c7a2cb4744422d8076088e138814284071b2c362838f0c76) (q (ReplayFast.packedGroup 6 0x1a4220816f10ea11d44ab810f12c200f41118932821f06340aa402b811a061c0468c8b011a2ac402a802b0156277456382f9005a0fac515402b80aa02345588475191600ac0a5899f13a2128c178810e829700ac0468c8b08ea2ac402a82ed021a043c4f6410d8946268a015c08d191611d45588055021a03d456782f30056083c087410d991600b407bc3bb161d00ae0158cc109961c8c72f8be10b2a3392046ce510119027e36788d5046902365758b1f021a2794046810d013e00ec2398bbb145d0236251810d085601543678421013e00ec2398ecd02860aa41a587610ec61c743cc872d19ea12d40ef8bf1011a2a2a04fc0550d361084086842b0d9e0c4407b8933013e1aca086c2f1021903de188823b126624a475c82bb179203da086c9f50e4e1c8c3b18055029600ec3fc814281a310844a8402b83761a64660802b0e4211fc5ca409f82de15f40e2809f019637a204fc57d08e605bc02a86cf038a027c11b8c790115027e29d81c503d611cc02a86cf011a07bc1108929013e08a418840c991f208ac4ae4033942600cc50640b388c23a342a740558002015406882a68113128c1474055800205bc02a8ab11a2e02cc57a89fb00b23a2c1548b2b01122b62059c05908ea05bc2c0803d089e182c2d2859f09ba2ac4745805d1dca119474484fb0a06122c32386a30e0e1bf404e8c031a1a0d6a044cedb147d015659189f515d60004239816f0b02016410280890a86125c356885717ee3bac12f85950166132c26d84e91aa2181c17380c90346026c391871b0e3a1d8c59f87931606370c36e8a8b0af20c645a88db703ce1ec41a383a100aa0ff439840b38d5a125c23985650a5e122429b86731d12162c6a3408988e609740008aff08e601740b78059005e098c59084a105de1c9c1c08a39161e29c438d871f06323a0c25b84d3167e1cd405982a900120224086803b04ad098e2d6811f055209865908a8f05de3a0c51c425d9e06097212fc4730196386466a8b6d1e150976239805d0952032c70c87d113c207b46ce832f1de6076c699407d80fa050a12ac641189509262bd8566847f00ec11f8142811b05bc2be81c5011a0adc5dc8ba30f41090e239816f04861e8211dc3110475090e15e857f038a14ec0f58f49180607bc5dc423f848e073c6be8cc904c613ac13682610e2508f6014810708d61dc4742423b85e220ba11ac6b310cd08be01d8db4829710f4702814a845b129c0338b6308c60b2c1d583b9024608ac22c42299e92050a10dc2b11c4107863c987a5179a078210ccad506f629aa0f0cf0503c2154a108c3910679080e241846083b332245ed8487089903d627780f483730b3441041af80ba130425e8653003d065624a8303048e30940d780b883170f8c79a411597861c845ae872317c211bc0df8114830f03440c341538c7e38ca07acbdb08ea00f4228848317c6162c766816f1c4a03d433281530ca10566254806313c2335428c84ff0a0a162c0ac86f4830f12546448c4716e232c474e827110c104ce794801e823704bc42d40f5807a322422a8483196a2f8a03cc13307120222000caeb163e01e400080f515fe262c0728c9908d628e456a872f009e1efc59040f580f200040dc4079963e000403c80f502361f6424a8303185206bc0cb81d1152a2c3c299846f028d046e07a8001023601e209dc18b003d046e166898b15aa1a1c17680271042031c51c804f1d363a1408d8b2108d20c4c25385d7165e3274101861e822b3c143f885951a0503d607a8049000201e459189f513162f0c391871b17c22cfc2378da5161e045451c8ccb198a2c8418984a70bae187c3108f050b7a1afc2ca8b3d17b904560248da5161e018c25481151b2a2c8208acc1d0ef60cdc4e48c5f0d7e34bc4df40f580020b344fa898b05e61a1c060c3111219000603c8e510001028e1788303105d000658f8079014600ec239814317760aa41628473164627d451c80011642129c2eb83dd01ea030474440a3814610f457f89f51c0a0bcc0a540a380f2394403c80a3163d03060ca8bfe814700f459189f5156201742388a3901461f3c060813b02860aa41628f4900022c8425385d719a619ea060cb6308c22c842418cdf0611028e5588a3908e2017401e8ad50a4235942b887230e361d8c3e68b3f022a2c84253806716c62f8c2de816f028613e427d82cb180619dc06087050652116203ccb1f00f2076455b80a315fe262c072861908d600a451c86f3030d028e03c803703b22c8c57f80e51472028c108815d05e20c0c753821783f6078c48242118606084458782f1125d0846251870881472bfc702843d15aa061c176815712622c8405180a107ba08442b8856702b9084625184b512b21e4c2bd8bcd1e0a2c3a106c46f165e327466a82038b16336a0ffc2db05ae157c24741e980ba14146118b311d15076603c8043092a2adc0ec898b08de36946d18c9d02ba29c40a481e913c2038442d85170fed07a627f850510e5076655b84711c8628e42518ec10e122c3a03cc079163d0476237884e80f3047403c81b995fe27d44c580e5005e0bcc2358955147101e64fa811d156e2bfc03c805d08e6061c01d81a5810e0aa40c741879c0a355a08ec11d01c6061c4fa81b9164228e40d2898b000211bc6408e66837306942378e1903570a742b04187823a) (ReplayFast.packedGroup 6 0x6842b0856d0b4a167c6984155836611b454e414b93fa0c042e889ed1b4a06842b0801705c60f246d4414398562c3a05ec4a900c611bc4f080bd01c6010c61e80b2824f010c6b583070ba20a8467c8334810718bc00086cf010503ce59c86410a8238b434982e48007000c57540cf80922e442d48305048e0a7c14240038006262a00dc4a90036241a056c5a30b561b1a023c5d10b19009602381f502d602b4093400395fe009400187eb15fe00940018543028601440678ca702aa364c0a58dc301e625ba0a5c7930e3a052a0aacca708de278427d8cd50c1a011c277845502aa07f41ca8b6a82ab11bc25480630c1a0c52067c7d1019e2ada0a5ccab1395050e653814b120e077c0aa89fd14f2050c55f41558952006a038c4930b4a01c20a5c46f13c213ec66a860d008e13bc22a858b120e13540fe83950b81050e2ba81490359006e54d8cef1671000e001801a827b078c6f24003999a010c24a8da1032e11bc61e8ab70aea327426584a114e2052400141379b26338407e401b803603cc4fa401b803627d208fc3010ba201242d48b91023e127a092c46f1c39006e00d8a38823f0d5464d401b88de2c7c6c283010926128430685430a9632ac38d871d167e1e4c53f81f9062634d412d801b002e16441268e8d089e114c23286bd0d1621bc3158b2281e7008c2ed40719aa220a2012cb2115fe009465380d100e2018c39c89f480e3008c19687e703be12ac23789e11c8e13e455b85751be206d439080f30e96084c5a1814514e22c8c0238da309de18a42438455088a188407786bf00e20492089c4951c4e13d45c58456804b2bfc51c8b2101a21a0c01281130046129c237806715aa0be409b86290866160408f41378fda2c8a012c02513e9047e438873f12fe16f436086bf0dc62cf44bc40f38ae61a64079411b80b227f2089c025147227d455b8023021f128c3f94025999a009207fc49508de2cbc64e81530cc6095466d4025804a28e46138ab6804b00940688b2081eb016455f40d180b22c7a065ca1d00b2287a012ca95004a010c24a80cb1b42071c53d40cb892a032a012c495004a2b04065c2ff0bae319c3f08185192d00960a48575004a2b541bd81cd03621c642db4025829206c42ba8025095e128c6248469193a132c001c0031d2d02f6254806309f602f2064c4a11d2e2aa204ec68315a90236180825a8117381421e808b10f6028440b408b887a3814481408380d2160c08d4057861e35b401d8b91048e1f7c00c866b03ae044c3ee40558bd217942ca847f185a115200ac015156200aa00ac02b191600ac238803d002a01a402a862f0926345c5998c470be6167c2f585ef19c2199c2c08143165a015a02ac01500d200ac02c808308e2019c02e84a716c613ec601803d028616040b78be30c2e18540c3808b00aa3d22045c2cb0cee14bc38084ed09ee302a041c1611d16129c5f1861709de076407a407d837e0bbc04d87230e422f845ae81bf1e0a26443f84057971e140c02b8431013a0d9202bc1370e01015660587cf078a308a029c03b1e92020a015caeb0056371c029402b80a600ac02b80150076091c034862f0afe015202bc05300560054034857f0f9e090c3e7823f18461a9a02ac4970ba20c145c886ad030635c4335833d0b4e168461c83910efa15446a640538056005402980cb00ae2fd41998e1909520cbc034862f16b207c42bf86ad0a7210c43668c6080a700540158c8300aa01f4034862f0d9e27945188c830a8605a4524805315a901f6015807d190627d203ec02b00aa00540348ad50d9e00bc2a18a3900a7359438d8b3f0e461d8c175820507d62c8418c8edb16a236dc1a383a10556014c1fe8ec880ab0164015801500d2320c188857f094e175c353847307ba13ec0338e891806185430b82df002e050c16583b903021a94380402b9ca200ac06580151c3201f402c805480fb18bc30b847319a900ae57f8b0f13ea00ac01d808b00b201f2045cb1f05de0232015c08b0056016451c8ad5005e35942a5871b0e3e2c845388b3f0e6a0dec26982068057056c393872317c200ac58f408b8116016401c811f02860aa413089f481570c4421e84288117022c651408d837e1a7c74a80ab1035022e00a862f093a023404540ab805e0d843d68443097502362eb8039192e050c35387cf058a13ec3738cd30d263172045c0150c5e175c034849d023e325c253805d02c200e42c0814308e61a9c11684bf00ce3a2428185411ac2389c1e140698c6601643184055819605bc00a8473045e38644f08cd506e6022c5f38e2f09f218c433b863d0b0204f2015ce051e09005600a8c8b002a00ac2498c470b3e169468b8ab1030e01a402a80591c4a022405589dd15ca399452f4069802a322c00a802b0926311c2cf85a500b2015468b8ab1030e00f40a18e250112064c15489f500d20c641008a2280d32da452c8ea3159d0056015801500a900ae034802b15e101a60468c8b00aa0234015818713ee2ac451d803d02860aa403484a3096a1e643b182ef0e1901a62b98b1080570234645808d007a3b3402a808d00d200ac055869b0d9e00f40a1805d0d6603244ae823301a209c413a83e680d3015434d806881a311d401e8455195213fc101406980aa023436786b300d203fc06840698056015404686cf0d66258c17886cf0d66)))) (q (q (ReplayFast.packedGroup 6 0x171c24086130c221a042c387ae80cb003402c8065164101ce02c8b2080cb00a4235892680c31a7c78885e680a318bc000403f818e12a471a87d0804b01145c8828906fe087a006c00d15d500460f6858102ca1bc4078823905ae01941258c02801b00443f58011001a00940288002802328e401f800d000600441868df700e601845384073894608f41868df71bd629446f5804f09460244235843f096601cc54f4011807e0034001809305fe11ac6fb801100823a9c5388199152900462358029013a05242ce819918921c542b88781088e132c3c78a9700222a1a04eca7300222962049c03f05fe003401f8ab7093207447044061829203ea01fc00308d6023c4fa401780b227fa006c0170fd628e400680d10006003406d809c8023128c235859b16b603a43bf8783167e1e544ca400d961e005c00180111486003401f809308d635a40e185ce801b02240778061020628ec014846b087e1cec3998a0f08d620fc3cd874d0f2a1c5c3c9878109961e440e380fd0c9634740068145090a15142a48b851b5e2862081c02908d611040818de30f261e0427884488127282c3488a1a807f0c3424d80ef007e0da41ac8197094200a4235843f143615d46f187930f0211242ca8a110f4a14cc6e680928207287420b8a1481df38dc030c4a1005211ac39b8a0a80232c3c00b80030022018455d804f08d615bc6098ebf15321e4c3ca82b514e90186001846b00c22adc2b78a7106d204f2030c061009e11ac0778c131d7e2a5c3c987950f021c5c07e856f14e503f601f8ec681df018455c401181de11ac0088e1f069e0d746898a7880232b5410284a3002103be235806101b62b541a7835d01db344c53d40db88d60d745ad406189460244014846b087e20fc58e8733020e1e4c2a38bcd00c231ba06cc23d1c09025e25184a1146d005e001801700b201464fa89d5163d005e06c8051000611ac4fa80db1a4603b407e8ca714f612a40318907153625dc20880ef002e1644746809708ce143c579812081fb11ac2508df3194e2ada076cb2701b611ac2508df3194e2afa06dcb171632329c01484a900c612844838a9b12ee0c0412584111e52005c2c88e8d012e119c27d8ecf0a1a141c0fe811f02fe04bc0908d931df10366001846b011e036c4ff4011809e0244014846b087e12cc776816701f61e4c3c882b3055a094c3c08b3f00223134377812b01b1036e001846b011e2694001805113da036c02784a1005211ac21f84b31dda1ccc0b380fb0f261e4426884d3099a0e8c59f8c4d0dde04b418d804f012227340a680ed0021036e4d28205009e128423584b302ce03ec3c9879107461e0459f8c4d0dde100c096831b0e7a054206cc1030e21014600180d900a227544ff405193aa014465389cc81b3000c4ea89ff000627540e980d908d610fc41f87950e2e036c39d846b00521ccc2698eed0b2a091c17e8d3f138626c4022883a81b71714235883f0f222cfc3c98bcd00523bb42cb85990e6610fc4d08091009e059c07d8061189a1bbc58e83a30bca100c096831b0cfa18e206cc00301b2275423589ff087e105c02889d1138e1cec72b89ba81b3000c4ea81d313fe00a4235843f082e171441f89d1133e3bb43998793012201845e684810a8e179205bc0b716f101c603880b2815b177410640a5860a060a009c2f9158d000e575801300061ea44c4401b808612542378125015a2cba009c01300062bfc0218da5161d004e57f801b0026000c19687e7161e1244052401395fe27d400d8003161e124406c80db00b2129c2378561192a369464085b50026005c23185bd196a16bc6cd866501fa0c946128c110a76075470d88b910061ffc1f2881081fb036c14584a717e61c6c59f8cc506263094608853b03aa2cd470d824902162c8a06ccb0f0afa0164253846f0ac236940338c810b6a004c2318b630b7a32d427d8d9b0dea138423e81711c8a089c246822506ea0f0c30a80d9164502966d28017065a363c6088e791a6d00962548907153633bc5ac401d8d5a18ac023401b95fe007400180a5004a03f400d8023026e329c64a8da508de158427381330092335465a87e716d60e4409a852f0ae2090477c413789422c9207ec01b13f90096052802501fa329c2ee84910646241c64a8da508de1584273801719aa27842ca85b50b1632d46cd8b6b027e38041c8839502ea07f4297853b0ae215ec1ce8e13087218b416e896705ce2484501413388de06aa052c0a500362c5a08fc62b1831029658c8051014903f602480630646241c653824702662a0a052cca7155d0076001801d161e27d4012cb210ac216542e282fb1bbd0076052801d163e124c18085d1161e139c64a8da503aa005c07e401d814a009458f84930602174400e8571161e139c6d28561002e16942cf877d0e26159200ec301023e008c0448ef9096a1e4c3c8871d167e04dc00e88b9009e1bbc1898d35002e369209bc1a708da2a12012c9fd09260c042e889ed09ce36942be80170e2602e42b2401d8ba2124c27981cf004a007407eccfb0e260fea052c14301b6052c07e8b1f0ae2124c08f8301014a14ec16c813705ea20bc27385610bde07da09bc7a3153d029606280a519c204dc315875c81fb008c0448ef902aa090464a80fc82ab022425a87930e3a008c77c81970926047c0aa853b09ce) (q (ReplayFast.packedGroup 6 0x1a2027c005000e000c1768b2f0b2a1a7c0a3818b009d01c60708aaf0d3e208a032c033000e000c19f82050e160192037c4b317ca128c51a4065800e000c19f8045040a03845c08033094e00142ee82cd1cce003c0898069104611bc102860d165e327466d85850b16207c2dc87bb0fea1b3c30686bb104a1bac0ae881c808b0114012404b8aea0bc40254045806631f40568004806700142ee800700060cfc317803309320114032806f00e2028c6bb80e080e300140038003067e17741668e67087a2464278819f1d3501be03880659c7e00ca022c025000e000c002833f0bba01ba019c025006600142ee800700060cfc317800101122c3c2b98044806700142ee800700060cfc317806f00ca01c457c8007000a1774001833f006603243c98bcd000a001c6ca8002806700cc0004071800e2c22032c0050bba001c001833f00de18bc00780c700c901be25480630c5e010c24a846f08a2114c6d1800113c2335428c84ed09fe05645b68b6b016603543f383910f0e3ab40534065800e3984001800515ee1c24554404f85da06f2025c709036e1f0a022c005000e000c0f084b480830ac4752841d004e128c0278c4d00de0faa002c005131500fe23789e109f233842498063095201c422940338082031c5fc809e805318bc0258068800b001458f4017895207fa002c005000e000c19f8059060e005c0cd8029008200c61238b91003219ac1088d4c8053001c001833f060e066c2e880590052010c0188ad5022e2c82018c00700060cfc1668e67144633e41c586f9141100a6003800300b22b3451881171611005e002803f095201640038003067e009409380bc801f0cfc73381b8800b2c7c0038003067e016401480af0062033c00280591cce27fc00b8ad4800b399c249804f00b2008c56a8d6505d61f2c391871b0e3e11a43a98b3f0e6a332c6708a7b06f6003c19380048063001c4f28007000601640278b0916a21ca438e8812805300944fa8a390ba212a46a280b100c617442548d450062016401484a1164100c66348247009204ec13c40298ba212a46a28059000e000c19f802908d23a3466a89e115aa130c65980e701e500a6003800305de0462012c00715fd005e1748e9a801b129c24c85d7184a091c1818eef0171001e4c58007002e0034251846b00520b2422480d9163d0036006801713ea128c014846b0126376a00bc007001a0cfc0728a388023107c01840079316001c039400b98d22e445ac840f1a6d001e005800d0022001a005c00b001a0194068400b801a001c0058011867e128408385950ba20c1c0c1400b801a12840838595000e0cfc00585d10149002e00684a1020e1654003833f00160b9c04e400b88d620fc3ca87170f321d8c3c9874f0e8200a4250873300ca274c006833f05623d341898e190016038a003c0070022005c06d8059001a0ba41738065067e11ac4fa819b004a2de46b680e1038603b4019402588d6289c52e82c91a25005e1738065001a0cfc014846b00b2128439781070e66165400b84d313420ba40128a20802f0b9c19f8059002e066c1748a07004b091c52785d11ae1005e173833f13360ba42e8899f171a011400c8d38800f001c008800d002e02dc02c82e915ad001e25081070b2a032c1c2800d0022025c065803f08d620fc3ca87170f321f343c9802909421ccc08382e700ea085432a833f0bba10fc1748a9d14ae35cc2678025000e0c4c04840758942041c2ca82e700e9032e04b806513d9025e25081070b2a025c1c2800d002211ac41f8097007e00a4250873309a61e4c3d281070b2a12a4065849b05ce0ba45268575036e174415086090a62306a065c011012e1284083859505ce085403ac49b095201642e882a100ea182204bc06513e900460088065001a016407480cb146e025c4f8805902ce0ac411e8ad281970194006833f08d6016407780e113fe032c2518b9301f5032e006833f01de038402c806513fe2de4014846b09661ccc3cc879509a61d8c38b80cb19fe2e4c52e40cb80b21774065821b144d03ee02c85dd019615bc50640ef802e11ac02c8df5147a03b616480ec802f019400b40e9802200343978a35001a1284083846b00521ccc41f87990ec61654397801100ca0cfc26980e901de0c1c0cd8a0a81df26744cd83491c42267c15483f481d311ac006802909421ccc269872f002201940688df51415034639789a48023004406880db80b22c62068c00d01a20044235805915822f942ba87990f361d8c3a6841f1e8503460088065007e005a012c4a91c321f9c0718307054233bc12d401188d6003441f87990ec61284083859500ca004425480590ba2009424d8385060e0a84304807501a20c4c733834481a31f9c0c4825a80eb1a2403184a9017215042618d8a804b0cfc0718e1906260d1c20f89cc802311ac014800d00ca1284399883f0f261d043a787990ec61e5438b800b020e1654254833f007e01d40808313068e10844ba803f00c60704012801113b101d623584a1020e1654014873300c601d4012897480eb11ac41f87930942041c01487330caa10fc4e889bb099a1dba005c4cb00c612a4158856900ea0d2c7a6800b0012051418982591a1e38643f38d2f06f204141f183cd018e077c0918179135102762e88182812711ac2518e7302ce1e441a08b608123) (ReplayFast.packedGroup 6 0xc2538be30b7a11c4003801500b200f443086c9092a037a003c00100b22c7c0108003000211c4013803d0d060bdc00381bf0d3e1c8c3908be116ba0152010c0210006033451a80270946000400184a717c616f404a80590d06175c1928c8b15aa370470384850e3a1e4c0128aaf14de00cc58d402588e2017401e80d702da30c4658838104321d1401281db0ffd00ce0018001064a175c238805d16c6129c01e86290c421b04014c4fb0fa604a2013c0031b3e27d2012cc91078a2472010cc8b000500060018c8b0001003e1798004800f384456a4001961e00040078ab68003000c01e8001007e000c2388493195216942cf800f00ba00f4599807f000e037c0d786470042122404480250996345c0b98575096a1e4c3d28f3b1ad6065c2ad80270d2e18c46708079152a0f241e786ed0d29009e2ad88e70d2e02844374025800611c42498ca91666017428b84ff1d322fea000c00f0aea001c31780eb000100862388c9d165e01745f184611dca3b72003c003004a00840078007162d00860018021004b11c42498ca90b4a167c03f8b3300ba05cc01e8301035e008c3238b8f0a0a2fec1a9836b011a1a2c02340218042003c0038abe8043008400180cd0112009451c800308e2124c65485a50b3e345c0da8e9717fa1fcc1c18c33005a2a1c0ef8a591a5a03c46bc8230804b008400180cd001e001c5208003019a00a402e8471004a2b54016810e8043000c01489f4801f000c02e88050029001e0078089000e17740108081096a1e4c5e6808301be2b9457785dd000611c4597862f0b2a2b6c00040259b06007c17e802680432c3c010802515820bec0024025800600a44ff40219802000c238805d001e00a40128d83003e25bc01082e7004f0b0c02e803d048e30e414c8bb6804b000c2ee84710ac6057401082e7004a009a014c47101a62cbc74e8c9c804f11c402e8d5f05be0c8452d815f06a62fea012c471049a3a342418dc0804716446af8b6a8043000c02e8471124216546548e5f003e120c2658bfb19e211841af836b1259007e02e847119ad0016755871d0f2615d425a847908f60012007c0070bba000c0668e43131a18bc4ee8aef0006033404084b50f2617740008bcd0211001e2ee833f000e007c19f8007001e02242ee800308e22cbc317859500021b3c0628583096a1e4c5e685e10d2e0082007c007067e1774007801f81be020a007c00701120cfc2ee800308e22cbc64e8595099618bc00086cf018a160c00780bf1565003e08886991dc60b9c3c98bdf0f4a38aa003c33f0bba000c02e84a91c8618bc00080070942225478e8abb05e605ea003c5dd067e18bc00080c5096a1e4c38e8bcd000e0bcc04d897b0395001e0018e4313d60bc419f85dd000e0d3402840078006390c4fc4005800600f475581b51bad000e4c5800715fe00940038003000a0cfc2ee8027003e037401184911dbe0cfc014800e80472c3c01180070006001408a803280470014003800300662f0c38f87170e362cfc391876305e6009419f801f01ba009c56a80411471007e011801f004a001c001833f000a17742378c8105ee0c441668e671215008e00f80070006001401982f300462f0c6ed87230e3a11ec5f087930bc612b42ca8043009211bc2294043800a001c0018bc30e3e1c5c38d8b3b0952009419f8e6715aa2da4606831300121f9c08081df161e394c54a401f88d2007c6408063003e010c2348cd513c212a40138005000e000c2ee8e6715aa2da41898e190fce398c10e84e70ac232d422c404388d22fa4012800700060cfc00285dd136215846408d4f059a399c56a82f70622242200fc46913c212a40318027004a001c001833f00860124123801f0282131402287e9066e019c4e481011a1e07cc10e80f909de1f1a022c0330046001c001833f000a177431780f70001010e2348cd50952018c0138025000e000c002833f0bba0b347338ad505da00cc5b483131c321f9c0618e6303e60874021862f00d2173433b83bd0786302c33084f6808700140038003067e17740604033804a27d2013c027009236940128005000e000c0198043008a273450d82f30391011601280070006001403787930e3a2f0c4f680451349010e0198025000e000c19f80e3000a177470c83370c5e0472019c0270092093c0128007000600142ee846900660134021804f004a001c0018045031e27b2021c025134a008c021404d804e01240038003000a0094234804d009f273403e8aae809b009c0248007000600142ee8025049e00cc0358043161e0116251800700061c240024043804a001c0018005146a269450d82f3013206d43f98575026100ce234833f01c6018c25487d11c32278466a8d9d054604fc7798e9306260cfc0198821117a2dfc5ec83b1106e1fdc4328847029e0f8c2918e81139900ce03687f707660eb44238343105e0b5c1e84027804a001c001833f01c600142ee82cd1cce2b5417683111031009601280431b4a011401984a7000e000c19f8195009a011400380031cce2b540138e85147101360228033094e001c001833f032a11a464e8b2f0cc600cc2538065092a01140038003000a0cfc2ee82cd1cce2b545c5815319b60bb42c585d30b1e312c231845f0a620134038804f146a128c61a80ff09fe141418981c31c96187c31182390dda))) (q (ReplayFast.packedGroup 5 0xb400e8163000215dc58240158002000c0028db113c5003e0008acc801b2adc00080030056035c0b784731d222efc00182bf058e11cc00280590ba20c0469a8355064201ec3e98d0909f6008c5c74005963e000c0038cad1472001404a8003015e128c006833f002a037c007803b003e00bc3f18469003601740d2401b80060cfc00d401f8006003c01d80af000a0254006833f002a037c000805d08e6021c154818f1551004e18c8db704160d1a007c005000e00341798003067e0054057809501be0004055400d95d6000c00682c300760bf43d987cf187211cc2d68bb70f4100365758005000e128c0be8e0515aa04e417c8e070e421c745ae8793156e29bc00183a908d22c8c5908629094e1a9c033897f09f61b042178029001a003c01c8b0f0a960182007c6a709f20f74355805e801b11a42b888710d2e0d82002c00713ea003c0028003195a007c57580130006005451c8aeb006e0bc4181800d1d4e18bc10b401f8006006e00a8ab6801f00140018015195a00045758ad5156e28e417681571642003c009c04b161d003e2eb8a39156e3bbc0fd8a9503c606740454005800a000c0698244800b2b547028001087a003c00180d3006e32b455b8a39094601740098b0f02ba001442c8469010a2d9428b8a7109a6214a009c00f156e000c6568a3901a600dc000849917062dcc05481fb03c619bc173808a801f000c01b80d31d9a000a003c00115fd00165e88de28003000402c8b1f003e000c0038015000a004c0078ab68027000c6458b0e800b000402c80070006006c72180151012001c00f800319162b9401080130009008600180151545007e001801b1c8627d200dc0030002001c00a8021004a037c65882a9003e009c0c7801f004e000c2388007002a322c00d803d00fa285a013c01f0006001c00a802100020094645801b133a26840868708803f001c516801b8006001c00a80af0002008401280df004e32c4154801b031e007a012c4a717c616f402e847116c600f4012401b8002006c08d4027800e000c00a8001003603d200fc001000e006c02c8aec8037000c0038015015e006c04a80df0042000c003801519e20bec00f401b8002000c2538be30b7a02bc010805d08e22d8c01e801b004b12545978c9d0b5606bc35e86c70049006e00084a7003602bc0018007002a00f406f80270a8615d41b98e17190a0f1a013c003191627aa00dc0af0006001c00a802100ba11c400d809505f6037c6c1801f9962025402e847119162d9400f81a903ba09c43fd401b815e000c003802100ba11c40008b630036000c00a89ca8037006c5978c9d004b30f40f440218002) (q (ReplayFast.packedGroup 4 0x40048005092e00040058007005e000c250805915aa359417587231bb61d8c23484a91d1a00345ac853b0172003c7544003800605dc000400f8626005c172400b800a000c000825113e900060008a38801312a40058004800300440008205001202bc002800f012a037c009400f93ea003c0028009002a27d2009c3050032004a00ac30f002900660018009007602bc00280591722091c00c866b05020cf41cc805b0532014a007c005001200440008205000602bc00740159bee0044009c003001200ec057800500b200c2008c007015e006c0478469000a00240018db10002081402e8d83000a000c5c8832103c9000655b8001000600ac06b81910011003e02c80568013007400a800d0012003c0098aea801f00240078015001a2b1c18c8010801f002400a800d0002003c0098ae0801300342518005003e0c6456a89f5083e0ba475480b50ec21d7c3b18077167e1e645a884b5001208245298a71054a078a00fc01515d5004e2908d6505d61c8c38d8763167e004a00ec073000900560068015003a007c00d84a3006a00863f98b0e803f007400a800d0946007c01787f3159d007e00180051b62274a00ec01b002a003401784a30176001424b801d0f71006e00280031b6227d200ac00d0946000400a800f005a1fcc57b8005092e) (ReplayFast.packedGroup 0 0x3a12840058007005e0004010800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23300 : (runProg 6 (evenMask 217) (s23300,get4 s23300 0) p23300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h47 h52 h56 h85 h94 h99 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6673 u47 47) u52 52) u111 111) u116 116)
  have u89 := (R (R (R (R Z6674 u47 47) u52 52) u111 111) u116 116)
  have u59 := (R (R (R (R Z6675 u47 47) u52 52) u111 111) u116 116)
  have u123 := (R (R (R (R Z6676 u47 47) u52 52) u111 111) u116 116)
  have u40 := (R (R (R (R (R Z7808 u47 47) u52 52) u104 104) u111 111) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s23300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4756 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z775 u111 111),(R (R Z7033 u52 52) u116 116),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u27 Z1566 27),Z2800⟩,⟨⟨Z187,Z5073,Z187,Z187⟩,⟨Z930,(R (R Z7302 u47 47) u111 111),Z930,Z930⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3117 57)⟩,⟨⟨Z466,Z5192,Z466,Z466⟩,⟨(R u85 Z1125 85),(R (R Z7760 u47 47) u111 111),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2251 108),Z3313⟩,⟨⟨Z650,(R (R Z6843 u47 47) u111 111),Z650,Z650⟩,Z1353,(R u108 Z2480 108),Z3633⟩⟩,⟨⟨⟨Z35,(R (R Z4795 u8 8) u56 56),Z35,Z35⟩,⟨Z811,Z7089,Z811,Z811⟩,(R u30 Z1621 30),Z2856⟩,⟨⟨Z287,Z5099,Z287,Z287⟩,⟨(R u91 Z979 91),(R (R Z7407 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u40 (R u37 Z1961 37) 40),Z3179⟩,⟨⟨Z507,Z5441,Z507,Z507⟩,⟨(R u85 Z1176 85),(R (R (R (R Z7844 u47 47) u52 52) u111 111) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2267 108),Z3376⟩,⟨⟨Z676,Z6895,Z676,Z676⟩,(R u27 Z1399 27),Z2574,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4846 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R (R Z7167 u52 52) u116 116),Z830,Z830⟩,Z1712,(R u121 Z2939 121)⟩,⟨⟨(R Z350 u69 69),Z5128,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1026,(R (R Z7484 u52 52) u116 116),Z1026,Z1026⟩,(R u121 Z2100 121),Z3246⟩,⟨⟨(R u91 Z558 91),Z5636,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1202,(R Z2325 u111 111),Z3443⟩,⟨⟨Z698,(R (R Z6927 u47 47) u111 111),Z698,Z698⟩,(R u30 Z1450 30),(R (R Z2642 u116 116) u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4888 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z909,(R (R Z7234 u52 52) u116 116),Z909,Z909⟩,(R u99 (R Z1813 u97 97) 99),(R u121 Z2979 121)⟩,⟨⟨(R Z404 u104 104),Z5164,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7647 u47 47) u111 111),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2148,Z3283⟩,⟨⟨Z602,(R Z5858 u56 56),Z602,Z602⟩,Z1240,Z2365,Z3546⟩,⟨⟨Z725,Z6979,Z725,Z725⟩,(R u30 Z1511 30),(R (R Z2774 u38 38) u56 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4761 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,(R (R Z7048 u47 47) u111 111),Z784,Z784⟩,(R u91 Z1584 91),Z2804⟩,⟨⟨Z191,(R Z5084 u56 56),Z191,Z191⟩,⟨Z934,(R (R Z7338 u47 47) u111 111),Z934,Z934⟩,(R u101 Z1895 101),(R u121 Z3137 121)⟩,⟨⟨Z481,Z5314,Z481,Z481⟩,⟨Z1133,(R (R Z7764 u52 52) u116 116),Z1133,Z1133⟩,(R u108 Z2255 108),Z3317⟩,⟨⟨Z660,(R (R Z6870 u52 52) u116 116),Z660,Z660⟩,(R Z1357 u89 89),(R u57 Z2497 57),Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4801 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z817,Z7112,Z817,Z817⟩,Z1641,Z2894⟩,⟨⟨(R Z296 u69 69),Z5106,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,(R (R Z7448 u47 47) u111 111),Z989,Z989⟩,(R u101 (R u99 Z1997 99) 101),Z3195⟩,⟨⟨Z511,(R Z5460 u56 56),Z511,Z511⟩,⟨Z1181,(R (R Z7850 u52 52) u116 116),Z1181,Z1181⟩,(R u108 Z2272 108),Z3384⟩,⟨⟨Z680,Z6901,Z680,Z680⟩,(R u91 Z1421 91),Z2586,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4856 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z866 65),Z7182,(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1735 u38 38),Z2946⟩,⟨⟨Z382,(R Z5134 u56 56),Z382,Z382⟩,⟨Z1036,(R (R Z7508 u52 52) u116 116),Z1036,Z1036⟩,(R Z2112 u97 97),(R (R Z3260 u111 111) u123 123)⟩,⟨⟨Z576,(R Z5713 u56 56),Z576,Z576⟩,(R (R Z1226 u8 8) u56 56),Z2336,Z3470⟩,⟨⟨Z704,Z6940,Z704,Z704⟩,(R u85 Z1493 85),(R u37 Z2714 37),Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4900 u8 8) u56 56),Z141,Z141⟩,⟨Z914,(R (R Z7278 u47 47) u111 111),Z914,Z914⟩,Z1818,Z2998⟩,⟨⟨(R u1 Z415 1),Z5175,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1106 30),Z7675,(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u108 Z2155 108),Z3294⟩,⟨⟨(R u108 Z606 108),(R (R Z6726 u47 47) u111 111),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1245,Z2378,Z3572⟩,⟨⟨(R Z747 u47 47),Z7000,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u30 Z1515 30),(R (R Z2779 u38 38) u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4766 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R (R Z7064 u52 52) u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u91 Z1591 91),(R Z2829 u56 56)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5089,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z941 27),(R (R Z7384 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1936 101),(R u121 Z3144 121)⟩,⟨⟨Z488,Z5383,Z488,Z488⟩,⟨(R Z1147 u94 94),(R (R Z7834 u47 47) u111 111),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u108 Z2259 108),Z3341⟩,⟨⟨(R Z668 u69 69),(R (R Z6877 u47 47) u111 111),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1380 91),(R u121 Z2529 121),Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4811 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z822,(R (R Z7133 u52 52) u116 116),Z822,Z822⟩,Z1651,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z322 u8 8),Z5112,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1001,Z7476,Z1001,Z1001⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R Z3207 u94 94)⟩,⟨⟨(R u27 Z531 27),(R Z5495 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1187 85),Z2276,Z3403⟩,⟨⟨Z684,(R (R Z6913 u52 52) u116 116),Z684,Z684⟩,(R u91 Z1425 91),(R Z2590 u116 116),Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4866 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z884,(R (R Z7198 u52 52) u116 116),Z884,Z884⟩,(R Z1760 u97 97),(R u57 Z2951 57)⟩,⟨⟨Z390,(R Z5144 u56 56),Z390,Z390⟩,⟨(R Z1040 u116 116),(R (R Z7553 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2134,Z3265⟩,⟨⟨(R Z588 u44 44),(R Z5748 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1232,Z2348,Z3491⟩,⟨⟨Z712,Z6953,Z712,Z712⟩,(R u30 Z1503 30),(R u101 (R u85 Z2736 85) 101),Z3839⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5017 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z922,(R (R (R (R Z7283 u47 47) u52 52) u111 111) u116 116),Z922,Z922⟩,(R u99 Z1848 99),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u65 Z437 65),Z5180,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1110 30),(R (R Z7682 u52 52) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2160,Z3303⟩,⟨⟨(R u108 Z610 108),(R (R Z6759 u47 47) u111 111),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1250,Z2435,Z3579⟩,⟨⟨Z755,Z7025,Z755,Z755⟩,(R u30 Z1519 30),Z2791,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4784 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,(R (R Z7077 u47 47) u111 111),Z805,Z805⟩,(R u91 Z1598 91),Z2841⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5093,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),(R (R Z7390 u47 47) u111 111),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1940 101),Z3172⟩,⟨⟨Z499,(R Z5404 u56 56),Z499,Z499⟩,⟨Z1158,(R (R Z7838 u52 52) u116 116),Z1158,Z1158⟩,(R u108 Z2263 108),Z3359⟩,⟨⟨Z672,Z6883,Z672,Z672⟩,(R u91 Z1390 91),Z2558,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4836 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z826,(R (R (R (R Z7163 u47 47) u52 52) u111 111) u116 116),Z826,Z826⟩,(R Z1655 u94 94),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z336,Z5116,Z336,Z336⟩,⟨(R Z1014 u52 52),(R (R Z7480 u47 47) u111 111),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u57 Z2067 57),Z3211⟩,⟨⟨(R u91 Z550 91),(R Z5594 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1193,(R u101 Z2310 101),Z3420⟩,⟨⟨(R u30 Z688 30),Z6917,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u91 Z1429 91),(R (R (R Z2615 u35 35) u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4883 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,(R (R Z7210 u47 47) u111 111),Z904,Z904⟩,(R u99 Z1799 99),(R u121 Z2974 121)⟩,⟨⟨Z400,Z5159,Z400,Z400⟩,⟨(R u85 Z1073 85),(R (R Z7560 u47 47) u111 111),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z2143 u44 44),Z3271⟩,⟨⟨(R u108 Z595 108),(R Z5839 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1236,(R Z2354 u38 38),Z3509⟩,⟨⟨(R Z721 u94 94),Z6958,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u30 Z1507 30),(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨Z172,Z5066,Z172,Z172⟩,⟨Z926,(R (R Z7287 u52 52) u116 116),Z926,Z926⟩,(R u37 Z1879 37),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z455 u89 89),(R Z5188 u56 56),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1114,(R (R Z7755 u52 52) u116 116),Z1114,Z1114⟩,(R u108 (R u99 Z2198 99) 108),Z3309⟩,⟨⟨Z639,(R (R Z6801 u47 47) u111 111),Z639,Z639⟩,Z1307,(R (R Z2458 u44 44) u47 47),Z3604⟩,⟨⟨Z771,(R (R Z7029 u47 47) u111 111),Z771,Z771⟩,(R u30 Z1526 30),Z2795,(R Z4752 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4757 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z776 u111 111),Z7036,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u27 Z1570 27),Z2801⟩,⟨⟨Z188,Z5076,Z188,Z188⟩,⟨Z931,(R (R Z7303 u52 52) u116 116),Z931,Z931⟩,(R u101 Z1889 101),(R u57 Z3118 57)⟩,⟨⟨Z472,Z5216,Z472,Z472⟩,⟨(R u85 Z1127 85),(R (R Z7761 u47 47) u111 111),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2252 108),Z3314⟩,⟨⟨Z651,(R (R Z6844 u52 52) u116 116),Z651,Z651⟩,(R (R Z1354 u89 89) u94 94),(R (R Z2485 u104 104) u111 111),Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4797 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z812,(R (R Z7090 u47 47) u111 111),Z812,Z812⟩,(R u30 Z1622 30),Z2858⟩,⟨⟨Z289,Z5100,Z289,Z289⟩,⟨(R u91 Z980 91),(R (R Z7429 u47 47) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u40 (R u37 Z1962 37) 40),Z3186⟩,⟨⟨Z508,Z5443,Z508,Z508⟩,⟨(R u85 Z1177 85),(R (R (R (R Z7845 u47 47) u52 52) u111 111) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2269 108),Z3378⟩,⟨⟨(R u30 Z677 30),(R (R Z6896 u47 47) u111 111),(R u30 Z677 30),(R u30 Z677 30)⟩,(R u27 Z1402 27),Z2577,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4847 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z833 1),(R (R Z7168 u52 52) u116 116),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1726,(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z5129,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1027,(R (R Z7485 u52 52) u116 116),Z1027,Z1027⟩,(R u121 Z2102 121),Z3252⟩,⟨⟨Z560,Z5656,Z560,Z560⟩,Z1212,Z2329,Z3446⟩,⟨⟨Z699,(R (R Z6928 u52 52) u116 116),Z699,Z699⟩,(R (R Z1473 u21 21) u25 25),Z2700,Z3814⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4890 u8 8) u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z910,Z7251,Z910,Z910⟩,(R u99 (R Z1814 u97 97) 99),(R u121 Z2980 121)⟩,⟨⟨(R Z405 u104 104),Z5170,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7648 u52 52) u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2150,Z3291⟩,⟨⟨Z603,(R Z5869 u56 56),Z603,Z603⟩,Z1241,Z2374,Z3550⟩,⟨⟨Z726,(R (R Z6996 u47 47) u111 111),Z726,Z726⟩,(R u30 Z1512 30),(R (R Z2776 u38 38) u56 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4762 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,(R (R Z7049 u52 52) u116 116),Z787,Z787⟩,(R u91 Z1585 91),Z2805⟩,⟨⟨Z192,Z5086,Z192,Z192⟩,⟨Z935,(R (R Z7357 u47 47) u111 111),Z935,Z935⟩,(R u101 Z1896 101),(R u121 Z3138 121)⟩,⟨⟨Z482,Z5317,Z482,Z482⟩,⟨Z1134,(R (R Z7765 u52 52) u116 116),Z1134,Z1134⟩,(R u108 Z2256 108),Z3319⟩,⟨⟨Z663,(R (R (R (R Z6874 u47 47) u52 52) u111 111) u116 116),Z663,Z663⟩,(R (R Z1358 u89 89) u94 94),(R u121 Z2516 121),Z3658⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4802 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z818,(R (R Z7113 u47 47) u111 111),Z818,Z818⟩,Z1642,Z2900⟩,⟨⟨(R Z297 u69 69),Z5107,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z990,(R (R Z7449 u52 52) u116 116),Z990,Z990⟩,(R u101 Z2000 101),Z3196⟩,⟨⟨(R u27 Z515 27),Z5462,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1183,(R (R Z7851 u52 52) u116 116),Z1183,Z1183⟩,(R u108 Z2273 108),Z3385⟩,⟨⟨(R u30 Z681 30),Z6907,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u91 Z1422 91),Z2587,Z3747⟩⟩,⟨⟨⟨Z87,(R Z4857 u8 8),Z87,Z87⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z7183 u47 47) u111 111),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1737 u38 38),(R u57 Z2948 57)⟩,⟨⟨Z384,Z5135,Z384,Z384⟩,⟨(R Z1037 u116 116),Z7509,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2117,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z577,(R Z5734 u56 56),Z577,Z577⟩,(R (R Z1227 u8 8) u56 56),Z2341,Z3472⟩,⟨⟨Z706,(R (R Z6941 u47 47) u111 111),Z706,Z706⟩,(R (R Z1496 u89 89) u94 94),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z157,(R Z4901 u8 8),Z157,Z157⟩,⟨Z918,(R (R Z7279 u52 52) u116 116),Z918,Z918⟩,(R u40 Z1831 40),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u1 Z417 1),Z5176,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1107,(R (R (R (R Z7678 u47 47) u52 52) u111 111) u116 116),Z1107,Z1107⟩,(R u108 Z2156 108),Z3298⟩,⟨⟨(R u108 Z607 108),(R (R Z6727 u52 52) u116 116),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1246,Z2379,Z3574⟩,⟨⟨Z751,(R (R Z7022 u47 47) u111 111),Z751,Z751⟩,(R u30 Z1516 30),Z2780,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4767 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),Z7066,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1592 91),(R Z2830 u56 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5090,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z945 27),Z7387,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨⟨Z491,Z5388,Z491,Z491⟩,⟨Z1148,(R (R Z7835 u47 47) u111 111),Z1148,Z1148⟩,(R u108 Z2260 108),Z3351⟩,⟨⟨(R Z669 u69 69),(R (R Z6878 u52 52) u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1381 91),(R Z2537 u97 97),Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4822 u8 8) u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z823,(R (R Z7158 u47 47) u111 111),Z823,Z823⟩,Z1652,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R Z323 u8 8),Z5113,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1003,Z7477,Z1003,Z1003⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R Z3208 u94 94)⟩,⟨⟨(R u91 Z541 91),(R Z5504 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1188 85),(R u37 Z2285 37),Z3413⟩,⟨⟨(R u30 Z685 30),Z6914,(R u30 Z685 30),(R u30 Z685 30)⟩,(R u91 Z1426 91),(R Z2591 u116 116),Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4870 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z887,Z7199,Z887,Z887⟩,(R Z1761 u97 97),(R u57 Z2952 57)⟩,⟨⟨Z391,(R Z5153 u56 56),Z391,Z391⟩,⟨(R Z1041 u116 116),Z7555,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2135,Z3267⟩,⟨⟨(R Z590 u44 44),(R Z5749 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1233,(R Z2350 u38 38),Z3495⟩,⟨⟨Z715,(R (R Z6954 u47 47) u111 111),Z715,Z715⟩,(R u30 Z1504 30),(R u101 Z2738 101),Z3840⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5038 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z923,(R (R Z7284 u47 47) u111 111),Z923,Z923⟩,(R u108 (R u99 Z1853 99) 108),(R u108 Z3090 108)⟩,⟨⟨(R u65 Z441 65),Z5181,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1111,(R (R Z7683 u52 52) u116 116),Z1111,Z1111⟩,Z2161,Z3305⟩,⟨⟨(R u108 Z611 108),(R (R Z6760 u52 52) u116 116),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1251,(R u40 Z2449 40),Z3589⟩,⟨⟨Z758,Z7026,Z758,Z758⟩,(R u30 Z1520 30),Z2792,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4787 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,(R (R Z7078 u52 52) u116 116),Z806,Z806⟩,Z1603,Z2850⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5095,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R (R Z7392 u52 52) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1941 101),(R u30 Z3173 30)⟩,⟨⟨Z501,Z5431,Z501,Z501⟩,⟨Z1167,(R (R Z7839 u52 52) u116 116),Z1167,Z1167⟩,(R u108 Z2264 108),Z3372⟩,⟨⟨Z673,Z6884,Z673,Z673⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2560,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4840 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z827,(R (R Z7164 u47 47) u111 111),Z827,Z827⟩,(R Z1656 u94 94),(R u121 Z2931 121)⟩,⟨⟨(R Z347 u69 69),(R Z5123 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1016,(R (R Z7481 u47 47) u111 111),Z1016,Z1016⟩,(R u57 Z2070 57),(R (R Z3232 u47 47) u59 59)⟩,⟨⟨(R u91 Z554 91),Z5596,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1194,(R u101 Z2311 101),Z3432⟩,⟨⟨Z689,Z6918,Z689,Z689⟩,(R u91 Z1430 91),(R (R (R Z2618 u35 35) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4885 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,(R (R Z7211 u52 52) u116 116),Z905,Z905⟩,(R u99 Z1801 99),(R u121 Z2976 121)⟩,⟨⟨(R Z401 u104 104),(R Z5161 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1077 85),(R (R Z7561 u52 52) u116 116),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u108 Z2144 108),Z3274⟩,⟨⟨Z596,(R Z5847 u56 56),Z596,Z596⟩,Z1237,(R Z2355 u38 38),Z3512⟩,⟨⟨(R Z722 u94 94),Z6972,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u30 Z1508 30),(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨Z184,Z5067,Z184,Z184⟩,⟨Z927,(R (R Z7288 u52 52) u116 116),Z927,Z927⟩,(R u37 Z1880 37),(R u57 Z3106 57)⟩,⟨⟨Z459,(R Z5189 u56 56),Z459,Z459⟩,⟨(R u30 Z1115 30),Z7756,(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u108 (R u99 Z2205 99) 108),Z3310⟩,⟨⟨Z640,(R (R Z6802 u52 52) u116 116),Z640,Z640⟩,(R u30 Z1324 30),(R u108 Z2473 108),Z3613⟩,⟨⟨(R Z772 u111 111),(R (R Z7030 u47 47) u111 111),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1553,Z2796,(R Z4753 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4758 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z7037,Z777,Z777⟩,(R u27 Z1572 27),Z2802⟩,⟨⟨Z189,Z5079,Z189,Z189⟩,⟨Z932,Z7314,Z932,Z932⟩,(R u101 Z1891 101),(R u121 Z3132 121)⟩,⟨⟨Z475,(R Z5218 u56 56),Z475,Z475⟩,⟨(R u85 Z1128 85),(R (R Z7762 u47 47) u111 111),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u108 Z2253 108),Z3315⟩,⟨⟨Z654,Z6846,Z654,Z654⟩,(R (R Z1355 u89 89) u94 94),Z2488,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4798 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z814,(R (R Z7091 u52 52) u116 116),Z814,Z814⟩,Z1626,Z2887⟩,⟨⟨(R Z294 u69 69),Z5101,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z982 91),(R (R Z7430 u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z1974 37),Z3187⟩,⟨⟨Z509,(R Z5450 u56 56),Z509,Z509⟩,⟨(R u85 Z1178 85),(R (R Z7846 u47 47) u111 111),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2270 108),Z3380⟩,⟨⟨Z678,(R (R Z6897 u52 52) u116 116),Z678,Z678⟩,(R u27 Z1403 27),Z2584,Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4852 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z859 65),(R (R Z7169 u52 52) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z1733 u38 38),(R u121 Z2942 121)⟩,⟨⟨Z380,Z5131,Z380,Z380⟩,⟨Z1029,Z7502,Z1029,Z1029⟩,(R u121 Z2106 121),(R (R Z3258 u111 111) u123 123)⟩,⟨⟨Z565,Z5661,Z565,Z565⟩,(R (R Z1224 u8 8) u56 56),Z2330,Z3465⟩,⟨⟨Z701,Z6931,Z701,Z701⟩,(R u85 Z1487 85),(R u37 Z2703 37),Z3816⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4898 u8 8) u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z911,(R (R Z7252 u47 47) u111 111),Z911,Z911⟩,(R u99 (R Z1815 u97 97) 99),(R u121 Z2981 121)⟩,⟨⟨Z406,Z5172,Z406,Z406⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7673 u47 47) u111 111),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2152,Z3292⟩,⟨⟨(R u108 Z604 108),(R Z5870 u56 56),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1242,Z2376,Z3551⟩,⟨⟨Z732,(R (R Z6997 u52 52) u116 116),Z732,Z732⟩,(R u30 Z1513 30),(R (R Z2777 u38 38) u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4764 u8 8) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z789,Z7051,Z789,Z789⟩,(R u91 Z1586 91),Z2806⟩,⟨⟨Z193,Z5087,Z193,Z193⟩,⟨Z936,(R (R Z7358 u52 52) u116 116),Z936,Z936⟩,(R u101 Z1901 101),(R u121 Z3142 121)⟩,⟨⟨Z484,(R Z5323 u56 56),Z484,Z484⟩,⟨Z1137,Z7767,Z1137,Z1137⟩,(R u108 Z2257 108),Z3322⟩,⟨⟨(R Z665 u69 69),(R (R Z6875 u47 47) u111 111),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u121 Z2519 121),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4807 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z819,(R (R Z7114 u52 52) u116 116),Z819,Z819⟩,Z1649,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z298 u69 69),Z5108,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z992,(R (R Z7474 u47 47) u111 111),Z992,Z992⟩,(R u40 Z2016 40),Z3198⟩,⟨⟨(R u27 Z518 27),(R Z5477 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1184,(R u108 Z2274 108),Z3388⟩,⟨⟨Z682,Z6911,Z682,Z682⟩,(R u91 Z1423 91),(R Z2588 u116 116),Z3749⟩⟩,⟨⟨⟨Z88,(R Z4858 u8 8),Z88,Z88⟩,⟨(R u85 (R u65 Z875 65) 85),Z7188,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1751,(R u57 Z2949 57)⟩,⟨⟨Z385,Z5136,Z385,Z385⟩,⟨(R Z1038 u116 116),(R (R Z7526 u47 47) u111 111),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2122,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z579,Z5736,Z579,Z579⟩,Z1228,Z2342,Z3475⟩,⟨⟨Z708,(R (R Z6942 u52 52) u116 116),Z708,Z708⟩,(R u30 Z1501 30),(R u101 Z2732 101),Z3824⟩⟩,⟨⟨⟨Z161,(R Z4902 u8 8),Z161,Z161⟩,⟨Z920,Z7280,Z920,Z920⟩,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z429 u25 25),Z5177,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1108,(R (R Z7679 u47 47) u111 111),Z1108,Z1108⟩,(R u108 Z2157 108),Z3299⟩,⟨⟨Z608,(R (R Z6743 u47 47) u111 111),Z608,Z608⟩,Z1247,Z2380,Z3575⟩,⟨⟨Z752,(R (R Z7023 u52 52) u116 116),Z752,Z752⟩,(R u30 Z1517 30),Z2784,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z801 u8 8),Z7068,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1596 91),Z2837⟩,⟨⟨Z247,Z5091,Z247,Z247⟩,⟨(R u91 Z964 91),(R (R (R (R Z7388 u47 47) u52 52) u111 111) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1938 101),Z3155⟩,⟨⟨Z495,Z5401,Z495,Z495⟩,⟨Z1155,(R (R Z7836 u47 47) u111 111),Z1155,Z1155⟩,(R u108 Z2261 108),Z3352⟩,⟨⟨(R Z670 u69 69),(R (R Z6879 u52 52) u116 116),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1387 91),Z2541,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4828 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z824,(R (R Z7159 u52 52) u116 116),Z824,Z824⟩,(R Z1653 u94 94),(R u57 Z2915 57)⟩,⟨⟨(R Z324 u8 8),Z5114,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1011 u52 52),Z7478,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z3209 u94 94)⟩,⟨⟨(R u91 Z544 91),Z5587,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1189 85),(R Z2299 u47 47),Z3415⟩,⟨⟨Z686,Z6915,Z686,Z686⟩,(R u91 Z1427 91),(R Z2593 u116 116),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4872 u8 8) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z896,Z7205,Z896,Z896⟩,(R Z1762 u97 97),(R u57 Z2954 57)⟩,⟨⟨Z393,Z5155,Z393,Z393⟩,⟨(R u85 Z1069 85),(R (R (R (R Z7557 u47 47) u52 52) u111 111) u116 116),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2137,Z3268⟩,⟨⟨Z592,(R Z5757 u56 56),Z592,Z592⟩,Z1234,(R Z2351 u38 38),Z3496⟩,⟨⟨(R Z718 u94 94),(R (R Z6955 u52 52) u116 116),(R Z718 u94 94),(R Z718 u94 94)⟩,(R u30 Z1505 30),(R u101 Z2740 101),Z3841⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5052 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z924,(R (R Z7285 u47 47) u111 111),Z924,Z924⟩,(R u108 Z1859 108),(R u108 Z3094 108)⟩,⟨⟨(R u65 Z443 65),Z5182,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1112 30),(R (R Z7684 u52 52) u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2168,Z3306⟩,⟨⟨Z612,(R (R Z6774 u47 47) u111 111),Z612,Z612⟩,Z1252,(R u40 Z2450 40),Z3602⟩,⟨⟨Z761,(R (R (R (R Z7027 u47 47) u52 52) u111 111) u116 116),Z761,Z761⟩,(R u30 Z1521 30),Z2793,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4792 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z7079,Z808,Z808⟩,Z1606,Z2853⟩,⟨⟨(R Z272 u38 38),Z5096,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),Z7405,(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z1957 u104 104),(R u30 Z3174 30)⟩,⟨⟨Z504,Z5432,Z504,Z504⟩,⟨(R Z1170 u21 21),Z7840,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2265 108),Z3373⟩,⟨⟨(R u30 Z674 30),Z6886,(R u30 Z674 30),(R u30 Z674 30)⟩,(R u27 Z1396 27),(R Z2563 u52 52),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4842 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z828,(R (R Z7165 u47 47) u111 111),Z828,Z828⟩,(R Z1658 u94 94),(R u121 Z2932 121)⟩,⟨⟨(R Z348 u69 69),Z5125,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1018,(R (R Z7482 u47 47) u111 111),Z1018,Z1018⟩,(R u121 Z2093 121),(R (R Z3234 u47 47) u59 59)⟩,⟨⟨(R u91 Z555 91),Z5601,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1199,(R u101 Z2320 101),Z3436⟩,⟨⟨(R u30 Z690 30),Z6922,(R u30 Z690 30),(R u30 Z690 30)⟩,Z1446,(R u99 Z2632 99),Z3810⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4886 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z906,Z7213,Z906,Z906⟩,(R u99 Z1811 99),(R u121 Z2977 121)⟩,⟨⟨(R Z402 u104 104),Z5162,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7562 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z2145 108),Z3276⟩,⟨⟨(R u108 Z598 108),(R Z5848 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1238,Z2361,Z3542⟩,⟨⟨(R Z723 u94 94),(R (R Z6977 u47 47) u111 111),(R Z723 u94 94),(R Z723 u94 94)⟩,(R u30 Z1509 30),Z2753,Z3860⟩⟩,⟨⟨⟨Z185,Z5071,Z185,Z185⟩,⟨Z928,(R (R Z7289 u52 52) u116 116),Z928,Z928⟩,(R u37 Z1881 37),(R u57 Z3111 57)⟩,⟨⟨Z460,Z5190,Z460,Z460⟩,⟨(R u85 Z1122 85),Z7758,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u99 Z2211 99),Z3311⟩,⟨⟨Z643,(R (R Z6824 u47 47) u111 111),Z643,Z643⟩,(R Z1331 u25 25),(R u108 Z2474 108),Z3620⟩,⟨⟨(R Z773 u111 111),(R (R Z7031 u52 52) u116 116),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u27 Z1559 27),Z2797,(R Z4754 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4759 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z778,Z7039,Z778,Z778⟩,(R u91 Z1580 91),Z2803⟩,⟨⟨Z190,Z5081,Z190,Z190⟩,⟨Z933,(R (R Z7315 u47 47) u111 111),Z933,Z933⟩,(R u101 Z1892 101),(R u121 Z3136 121)⟩,⟨⟨Z480,(R Z5273 u56 56),Z480,Z480⟩,⟨(R u85 Z1131 85),(R (R Z7763 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2254 108),Z3316⟩,⟨⟨Z656,(R (R Z6869 u47 47) u111 111),Z656,Z656⟩,(R (R Z1356 u89 89) u94 94),(R u57 Z2490 57),Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4800 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z815,Z7093,Z815,Z815⟩,Z1640,Z2889⟩,⟨⟨(R Z295 u69 69),Z5103,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z985,Z7447,Z985,Z985⟩,(R u101 (R u99 Z1996 99) 101),Z3192⟩,⟨⟨Z510,Z5452,Z510,Z510⟩,⟨Z1180,(R (R Z7849 u52 52) u116 116),Z1180,Z1180⟩,(R u108 Z2271 108),Z3382⟩,⟨⟨(R u30 Z679 30),Z6899,(R u30 Z679 30),(R u30 Z679 30)⟩,(R u27 Z1404 27),Z2585,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4855 u8 8) u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z7178,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1734 u38 38),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z381,Z5132,Z381,Z381⟩,⟨Z1032,(R (R Z7507 u47 47) u111 111),Z1032,Z1032⟩,(R u121 Z2109 121),(R Z3259 u123 123)⟩,⟨⟨Z566,Z5691,Z566,Z566⟩,(R (R Z1225 u8 8) u56 56),Z2335,Z3469⟩,⟨⟨Z702,Z6932,Z702,Z702⟩,(R u85 Z1488 85),(R u37 Z2712 37),Z3817⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4899 u8 8) u56 56),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z913,(R (R Z7253 u52 52) u116 116),Z913,Z913⟩,(R u99 (R Z1817 u97 97) 99),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z411 1),(R Z5174 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1095,(R (R Z7674 u52 52) u116 116),Z1095,Z1095⟩,(R u108 Z2154 108),Z3293⟩,⟨⟨Z605,(R Z5871 u56 56),Z605,Z605⟩,Z1244,Z2377,Z3564⟩,⟨⟨Z735,Z6998,Z735,Z735⟩,(R u30 Z1514 30),(R Z2778 u38 38),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4765 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,(R (R Z7063 u47 47) u111 111),Z796,Z796⟩,(R u91 Z1590 91),(R Z2827 u56 56)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5088,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z938 27),(R (R Z7383 u47 47) u111 111),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z3143 121)⟩,⟨⟨Z485,Z5366,Z485,Z485⟩,⟨Z1140,(R (R (R (R Z7833 u47 47) u52 52) u111 111) u116 116),Z1140,Z1140⟩,(R u108 Z2258 108),Z3327⟩,⟨⟨(R Z666 u69 69),(R (R Z6876 u47 47) u111 111),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1379 91),(R u121 Z2523 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4809 u8 8) u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z820,(R (R Z7132 u47 47) u111 111),Z820,Z820⟩,Z1650,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z300,Z5109,Z300,Z300⟩,⟨Z1000,(R (R Z7475 u52 52) u116 116),Z1000,Z1000⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),Z3201⟩,⟨⟨(R u27 Z520 27),(R Z5490 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u85 Z1186 85),(R u108 Z2275 108),Z3390⟩,⟨⟨(R u30 Z683 30),(R (R Z6912 u47 47) u111 111),(R u30 Z683 30),(R u30 Z683 30)⟩,(R u91 Z1424 91),(R Z2589 u116 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4864 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R (R Z7197 u47 47) u111 111),Z883,Z883⟩,(R Z1759 u97 97),(R u57 Z2950 57)⟩,⟨⟨Z387,Z5137,Z387,Z387⟩,⟨(R Z1039 u116 116),(R (R Z7552 u47 47) u111 111),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2126,Z3264⟩,⟨⟨Z582,(R Z5747 u56 56),Z582,Z582⟩,Z1229,Z2345,Z3489⟩,⟨⟨Z710,Z6949,Z710,Z710⟩,(R u30 Z1502 30),(R u101 Z2734 101),Z3830⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4903 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z921,Z7282,Z921,Z921⟩,(R u108 (R u99 Z1846 99) 108),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u65 Z434 65),(R Z5179 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1109 30),(R (R Z7680 u47 47) u111 111),(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u108 Z2158 108),Z3301⟩,⟨⟨(R u108 Z609 108),(R (R Z6744 u52 52) u116 116),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1249,Z2381,Z3577⟩,⟨⟨Z753,Z7024,Z753,Z753⟩,(R u30 Z1518 30),Z2790,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4778 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z803 u8 8),Z7076,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1597 91),Z2839⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5092,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R (R Z7389 u47 47) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1939 101),Z3158⟩,⟨⟨Z497,Z5402,Z497,Z497⟩,⟨Z1157,(R (R Z7837 u52 52) u116 116),Z1157,Z1157⟩,(R u108 Z2262 108),Z3353⟩,⟨⟨Z671,(R (R Z6880 u52 52) u116 116),Z671,Z671⟩,(R u91 Z1388 91),Z2547,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4834 u8 8) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z825,Z7161,Z825,Z825⟩,(R Z1654 u94 94),(R u57 Z2917 57)⟩,⟨⟨Z332,Z5115,Z332,Z332⟩,⟨(R Z1013 u52 52),(R (R (R (R Z7479 u47 47) u52 52) u111 111) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R Z3210 u94 94)⟩,⟨⟨(R u91 Z546 91),Z5591,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1190 85),(R u101 Z2307 101),Z3417⟩,⟨⟨(R u30 Z687 30),Z6916,(R u30 Z687 30),(R u30 Z687 30)⟩,(R u91 Z1428 91),Z2594,Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4874 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z7209,Z898,Z898⟩,(R Z1763 u97 97),(R u121 Z2973 121)⟩,⟨⟨Z396,Z5158,Z396,Z396⟩,⟨(R u85 Z1070 85),(R (R Z7559 u47 47) u111 111),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2139 u44 44),Z3270⟩,⟨⟨Z593,(R Z5784 u56 56),Z593,Z593⟩,Z1235,(R Z2353 u38 38),Z3508⟩,⟨⟨(R Z720 u94 94),Z6956,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u30 Z1506 30),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5059,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z925,(R (R Z7286 u47 47) u111 111),Z925,Z925⟩,(R u37 Z1878 37),(R u108 Z3097 108)⟩,⟨⟨(R u65 Z450 65),(R Z5187 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1113 30),(R (R Z7754 u47 47) u111 111),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3308⟩,⟨⟨Z618,(R (R Z6789 u52 52) u116 116),Z618,Z618⟩,Z1253,(R u40 Z2455 40),Z3603⟩,⟨⟨Z764,(R (R Z7028 u47 47) u111 111),Z764,Z764⟩,(R u30 Z1524 30),Z2794,(R (R Z4747 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4794 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z809,Z7080,Z809,Z809⟩,(R u30 Z1620 30),Z2855⟩,⟨⟨Z285,(R Z5098 u56 56),Z285,Z285⟩,⟨(R u91 Z977 91),(R (R Z7406 u47 47) u111 111),(R u91 Z977 91),(R u91 Z977 91)⟩,Z1958,(R u30 Z3178 30)⟩,⟨⟨Z506,(R Z5439 u56 56),Z506,Z506⟩,⟨(R u85 Z1175 85),(R (R (R (R Z7843 u47 47) u52 52) u111 111) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2266 108),Z3375⟩,⟨⟨Z675,Z6887,Z675,Z675⟩,(R u27 Z1398 27),Z2573,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4845 u8 8) u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z829,(R (R Z7166 u47 47) u111 111),Z829,Z829⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2933 121)⟩,⟨⟨(R Z349 u69 69),Z5127,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1021,(R (R Z7483 u52 52) u116 116),Z1021,Z1021⟩,(R u121 Z2096 121),Z3239⟩,⟨⟨(R u91 Z557 91),Z5606,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1201,(R u101 Z2322 101),Z3441⟩,⟨⟨(R u30 Z691 30),Z6926,(R u30 Z691 30),(R u30 Z691 30)⟩,Z1447,(R u99 Z2639 99),Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4887 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R (R Z7233 u47 47) u111 111),Z908,Z908⟩,(R u99 (R Z1812 u97 97) 99),(R u121 Z2978 121)⟩,⟨⟨(R Z403 u104 104),Z5163,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7563 u52 52) u116 116),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u108 Z2147 108),Z3277⟩,⟨⟨(R u108 Z600 108),(R Z5849 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1239,Z2362,Z3545⟩,⟨⟨Z724,(R (R Z6978 u52 52) u116 116),Z724,Z724⟩,(R u30 Z1510 30),Z2771,Z3861⟩⟩,⟨⟨⟨Z186,Z5072,Z186,Z186⟩,⟨Z929,Z7301,Z929,Z929⟩,(R u37 Z1885 37),(R u57 Z3112 57)⟩,⟨⟨Z463,Z5191,Z463,Z463⟩,⟨(R u85 Z1124 85),(R (R (R (R Z7759 u47 47) u52 52) u111 111) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2250 108),Z3312⟩,⟨⟨Z647,(R (R Z6825 u52 52) u116 116),Z647,Z647⟩,Z1347,Z2477,Z3632⟩,⟨⟨(R Z774 u111 111),(R (R Z7032 u52 52) u116 116),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u27 Z1560 27),Z2799,(R Z4755 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23300 ok23300)
