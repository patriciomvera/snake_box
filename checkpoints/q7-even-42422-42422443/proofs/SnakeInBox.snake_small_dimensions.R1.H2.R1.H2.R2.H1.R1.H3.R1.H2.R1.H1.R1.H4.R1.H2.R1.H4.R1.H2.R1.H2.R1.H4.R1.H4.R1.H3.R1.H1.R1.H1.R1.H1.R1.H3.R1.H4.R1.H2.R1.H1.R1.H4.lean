import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556839325892) (lf 1117019164847833190) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020816129196200) (lf 130852622024736) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564660367504) (lf 837755302262030364) (lf 105564660367504) (lf 105564660367504)) (node (lf 14832804051) (lf 16577839214) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 1071941381092147226) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776339) (lf 878307490654584856) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610971) (lf 1117002668952191000) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218709) (lf 8781280757807751200776) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 9445624786226239815748) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342732825) (lf 109964250415148) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9150611973642008690728) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 9445426597056309575692) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590849))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 139651400097918) (lf 15637749897) (lf 15637749897)) (node (lf 1679499) (lf 1112497968739041288) (lf 1679499) (lf 1679499)) (node (lf 8389500973) (lf 129755526299716) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295441555) (lf 3219847) (lf 14295441555) (lf 14295441555)) (node (lf 2007221) (lf 864785696119324716) (lf 2007221) (lf 2007221)) (node (lf 1108003719927611542) (lf 1112510066856788028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 7305793446681575456800) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384602653) (lf 837755301926486044) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 6641602571436743295004) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 8707556831907562078216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 8781713136357328388164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123708011454623) (lf 954870335063883822) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705601568) (lf 9298023798844391161900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 7305793435686459179020) (lf 15906709733) (lf 15906709733)) (lf 141304224555201))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 1144031966183538774) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 12013748250) (lf 15906480269) (lf 15906480269)) (node (lf 7449960495) (lf 122060555403356) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268893331) (lf 107212988088350) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 1116994971833925690) (lf 2023591) (lf 2023591)) (node (lf 1549304248956272664) (lf 135802974240838) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443416757) (lf 8560280130087163756576) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506840682637) (lf 1144000076588236828) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187757) (lf 900825489059872796) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 8560181037701221892104) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 9445795924111591833670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1026927929504596020) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 128108608413863) (lf 1071933684510752780) (lf 128108608413863) (lf 128108608413863)) (lf 3326217))) (node (node (node (lf 900812294115631238) (lf 3162463) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16040583343) (lf 1144039659006836836) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 974928) (lf 5839167571) (lf 5839167571)) (node (lf 7449944145) (lf 7231844337501482516506) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893321) (lf 117660831580246) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1144037460319125600) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 1112516666208354398) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 8560172059089269456956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326807) (lf 109964250382376) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905906333) (lf 9150620974244193681436) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490653) (lf 103363488743436) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 8781713149551467921500) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125356406571170) (lf 1116994971498381370) (lf 125356406571170) (lf 125356406571170)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 108861986488346) (lf 7047258153) (lf 7047258153)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 1333122668064743432) (lf 116561655455828) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 127556839325832) (lf 9150548947436481200212) (lf 127556839325832) (lf 127556839325832)) (node (lf 893035) (lf 12617121852) (lf 893035) (lf 893035))) (node (node (lf 10805715081) (lf 3359091) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 1008892088102420508) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 882790197346467866) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 8707854079378573721626) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539944263818) (lf 963877532842246168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 8265105198911463276568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 103363220307976) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889361469) (lf 1071964470836330564) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625612834976808796184) (lf 1026915282369413164) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 7084360466799689891884) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 8117288045344570212364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 8658034785))) (node (node (node (lf 873787397950750854) (lf 3293509) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 128105521160329) (lf 1026937272601968724) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695883) (lf 806229005090111500) (lf 1695883) (lf 1695883)) (node (lf 139104127590605) (lf 120959567364166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147990681) (lf 3539325) (lf 12147990681) (lf 12147990681)) (node (lf 516135) (lf 1116987275252531244) (lf 516135) (lf 516135)) (node (lf 8120885333) (lf 107764152664132) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 8560172043696106668064) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521223397517) (lf 109964250284060) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 8264916049926136627228) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 8707583853505326350344) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 1044943972181082182) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 106113677893777) (lf 1035935128356700206) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575585) (lf 1135017068803883052) (lf 12953575585) (lf 12953575585)) (node (lf 134706081079493) (lf 8707745985290935238668) (lf 134706081079493) (lf 134706081079493)) (lf 1157564759124213952))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12684992653) (lf 1117015862219309152) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 10738393120) (lf 6376005711) (lf 6376005711)) (node (lf 7449731119) (lf 140752253354076) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671546515) (lf 107213927612460) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 1135012668878323776) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 1112519963132674118) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 8560289137286418513952) (lf 2040055) (lf 2040055))) (node (node (lf 14832607389) (lf 837756401438113822) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665309) (lf 1008916278163537948) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 8707854069482969071624) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634616894) (lf 1062971565098647632) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12148088995) (lf 1144021519816441908) (lf 12148088995) (lf 12148088995)) (node (lf 1728707) (lf 9150593965840568942644) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 8781641047976964751372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260685))) (node (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 11745468561) (lf 1144040762276560998) (lf 11745468561) (lf 11745468561)) (node (lf 14295916691) (lf 16577691740) (lf 14295916691) (lf 14295916691)) (node (lf 8657936465) (lf 8707583863400931000346) (lf 8657936465) (lf 8657936465))) (node (node (lf 12416393353) (lf 125357412974692) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1135033559599251558) (lf 12416524441) (lf 12416524441)) (node (lf 53332555816989) (lf 1112518865902731368) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 8117459208518689669180) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771900802187414) (lf 1026913083346157608) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298010295745849426076) (lf 9150449838557864919070) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668572) (lf 120955675049996) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841401) (lf 9445795942803289505896) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912548903) (lf 1144016569262653498) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504384708614) (lf 9371981922920320254016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659657) (lf 127553684439066) (lf 128108608659657) (lf 128108608659657)) (lf 3424553)))) (node (node (node (node (lf 548899) (lf 3277117) (lf 548899) (lf 548899)) (node (lf 11342766217) (lf 123158725681248) (lf 11342766217) (lf 11342766217)) (node (lf 745539) (lf 9372063005305799114848) (lf 745539) (lf 745539)) (node (lf 15906726115) (lf 129754989428796) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237139) (lf 3252619) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 109961767157790) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 1112497970349654048) (lf 5839151175) (lf 5839151175)) (node (lf 1859795) (lf 8707908122574102265882) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1035935126880305176) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026797) (lf 7895918118056491204636) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 120955406614536) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419772) (lf 8707854102468317904964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631633) (lf 1116999921515298860) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 8781370831999322030092) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002361))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 1342130966160048162) (lf 1135023663659057236) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794187) (lf 882803942651101196) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598572) (lf 130855172161606) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 98966516727954) (lf 3441023) (lf 98966516727954) (lf 98966516727954)) (node (lf 1515687) (lf 1116988374764159022) (lf 1515687) (lf 1515687)) (node (lf 8120885273) (lf 1112516664463523908) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 8560181050895361425440) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684861595) (lf 963877533110681628) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 9297933718055750565916) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 8117414143935113560072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 8707854103567829532742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863905425) (lf 1144009972192886830) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953559201) (lf 9372062976718496792620) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041039229124) (lf 8191246158425383026700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 3227993) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349229) (lf 1144037459983581280) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 13154803780) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 140752387571806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 107214867136570) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 126457260146790) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 129754385449040) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 8707908125872637149216) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454295) (lf 1116999920575774750) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021021) (lf 8265105201110486532124) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321697) (lf 9445732839631948070920) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887647) (lf 1153051255569743952) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369412771) (lf 109964250529850) (lf 15369412771) (lf 15369412771)) (node (lf 1459212463387459588) (lf 9298023806540972556346) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 147337511141389) (lf 3457381) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953428137) (lf 1144050657881211000) (lf 12953428137) (lf 12953428137)) (node (lf 8043744303020015894674) (lf 15570231400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 8707709964190497603610) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 138551552508028) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8264843990133075312664) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 76974940848136) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 8560280145480326545468) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9297969753449839362088) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 130851279847436) (lf 140752589652128) (lf 140752589652128)) (lf 8658083961)) (node (node (lf 15503532199) (lf 954870336271843392) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 1008922878186094676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 103364830920736) (lf 128108608430249) (lf 128108608430249)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 1384585) (lf 126457260564582) (lf 1384585) (lf 1384585)) (node (lf 1695949) (lf 12013600776) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 13153992772) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 12685090997) (lf 1035920282936459304) (lf 12685090997) (lf 12685090997)) (node (lf 118211661586583) (lf 1112496872717058108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8117414157129253093408) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 756690508633669660) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 8264898035527627112476) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 130851011411976) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768237) (lf 8781650085962545086532) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010401) (lf 9150422824656682041388) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676963) (lf 8117414146134136815628) (lf 15906676963) (lf 15906676963)) (lf 141304358969537))) (node (node (node (lf 4765048839) (lf 3195211) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 1026938375871692886) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 1112510063635562508) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 15570108496) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116560313417880) (lf 107212585435160) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564839) (lf 1008905282241953844) (lf 1564839) (lf 1564839)) (node (lf 8120967193) (lf 1112519962998456388) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 999887084515360800) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805813389) (lf 1116978478823964700) (lf 10805813389) (lf 10805813389)) (node (lf 95509714830349899919622172) (lf 7084387479601361141788) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338141) (lf 8560172030501967134728) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 9445732873716808532038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8265006124671624773784) (lf 109964250480692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17248559289) (lf 9150422829054728552500) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777123) (lf 990868890010124300) (lf 131407277777123) (lf 131407277777123)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3244381) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468967) (lf 1117018061242564708) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 13288529990) (lf 16040845519) (lf 16040845519)) (node (lf 7449976937) (lf 130857722298476) (lf 7449976937) (lf 7449976937))) (node (node (lf 31338296188937) (lf 13423370384) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639529) (lf 1008922874427998292) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 1112516666074136668) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 9445795903220870905888) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52231030431771) (lf 878300894658461736) (lf 52231030431771) (lf 52231030431771)) (node (lf 139101174472877) (lf 9298167905236374257692) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838161) (lf 9445795890026731372552) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824383) (lf 9445732885811436437596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369412781) (lf 1008913531397734458) (lf 15369412781) (lf 15369412781)) (node (lf 954875284611965122) (lf 1026930679088971840) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8121032807) (lf 9445804899425009385484) (lf 8121032807) (lf 8121032807)) (lf 3326235))) (node (node (node (lf 774704907479523466) (lf 3195245) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105564794618024) (lf 1008889889079164952) (lf 105564794618024) (lf 105564794618024)) (node (lf 6241820741) (lf 15838666860) (lf 6241820741) (lf 6241820741)) (node (lf 111830139851395718072385586) (lf 8707745992987516633114) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033204142098) (lf 878287699444989976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 94905178124558541550665754) (lf 8264952076524132401176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 8117197971152999383048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 8117459212916736180292) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793629) (lf 837764098019508268) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 1035937876733116456) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 693631313797922828) (lf 15772475619) (lf 15772475619)) (lf 8658083905)) (node (node (lf 15503581351) (lf 1026926277485690944) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 1117015866312949856) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 120957017227296) (lf 136904835670185) (lf 136904835670185)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 1333122668064743462) (lf 1135012668542779456) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 110514207752328) (lf 1135043458961997944) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117020815994978472) (lf 140748226822176) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520417976457) (lf 3375473) (lf 88520417976457) (lf 88520417976457)) (node (lf 434227) (lf 109961632940060) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 17181335680) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 1153006175592775706) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 109961364463640) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 7896161310237346398232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 9445363544462503018504) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 990899676335702084) (lf 2072701) (lf 2072701))) (node (node (lf 53328528777241) (lf 954857688331354156) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 64328745951333) (lf 6936696424625011425292) (lf 64328745951333) (lf 64328745951333)) (lf 8658067553))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 963886881576763476) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 9395658764) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 130855037943876) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147990675) (lf 3391869) (lf 12147990675) (lf 12147990675)) (node (lf 516153) (lf 109962706681900) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 1044938479656304700) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 882793493264105504) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569869) (lf 864776899690758172) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 6862963500321660567580) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 8781343808202534502408) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 9445795923012080205892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521223381137) (lf 963877534318641198) (lf 88521223381137) (lf 88521223381137)) (node (lf 11806492703664705568800) (lf 954873083708735532) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134705812644037) (lf 882782498147827724) (lf 134705812644037) (lf 134705812644037)) (lf 141303956119745))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 1548461) (lf 1026943869671735392) (lf 1548461) (lf 1548461)) (node (lf 1062970472097415308) (lf 16577151002) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735143) (lf 127558113624156) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671562903) (lf 107213659177000) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 109964048859200) (lf 2023575) (lf 2023575)) (node (lf 1549304248956256280) (lf 1112510067527876678) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 991351) (lf 8707854082677108604960) (lf 991351) (lf 991351))) (node (node (lf 121508719763613) (lf 1144021518205829148) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 8265006121918684200988) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 1152996279988125704) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 999920069864292432) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 811043) (lf 1035935128759353396) (lf 811043) (lf 811043)) (node (lf 581699) (lf 1035937877538422836) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 1152998479011381260) (lf 131407143526599) (lf 131407143526599)) (lf 3178765))) (node (node (node (lf 900812294652502150) (lf 3211615) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130854635823270) (lf 1144039662764933220) (lf 130854635823270) (lf 130854635823270)) (node (lf 6107603027) (lf 2023504) (lf 6107603027) (lf 6107603027)) (node (lf 8657952849) (lf 720660608143589402) (lf 8657952849) (lf 8657952849))) (node (node (lf 88520954929289) (lf 123154967126112) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 1035953268285292644) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1062971565098647603) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 8707746011679214305340) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365609119) (lf 954870334661230632) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 9298275991627431346204) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 107761535320076) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881518900173848766) (lf 8707908159957497610334) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125356406571176) (lf 1116999922454822970) (lf 125356406571176) (lf 125356406571176)) (node (lf 12027736550504854511682) (lf 9150593972437638709312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500738601) (lf 10335420442) (lf 66527500738601) (lf 66527500738601)) (lf 3326241)))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 1384615) (lf 116561655914580) (lf 1384615) (lf 1384615)) (node (lf 127556839309448) (lf 9150593983432754987092) (lf 127556839309448) (lf 127556839309448)) (node (lf 909419) (lf 120958896275516) (lf 909419) (lf 909419))) (node (node (lf 87970662154376) (lf 3391859) (lf 87970662154376) (lf 87970662154376)) (node (lf 1532083) (lf 1116978479159509020) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 1112516661644951578) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 8781641055673546145818) (lf 2056419) (lf 2056419))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 9150548914451132366872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265136760400524181660) (lf 107761266884616) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727329366077) (lf 1153029265336959044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10625756950164884652056) (lf 1026927928967725100) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 900818893063749676) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777378) (lf 8191075021639542636556) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 8658034753))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 3959808045) (lf 1026937276360065108) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 1112473779751305228) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 122059079008326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295474329) (lf 3359103) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123072213014) (lf 1135001673762045996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839167513) (lf 1112510067393658948) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 8707745996286051516448) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914654638235) (lf 954848892238331932) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 8412490002516081475612) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 8781370829800298774536) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 1071965570347958342) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863938193) (lf 1116988374428614702) (lf 123705863938193) (lf 123705863938193)) (node (lf 17248559295) (lf 9150593961442522431532) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 8781532961585907662860) (lf 16443613413) (lf 16443613413)) (lf 1157564758855778496))) (node (node (node (lf 1188972292462395396) (lf 3260753) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906349229) (lf 1117015865977405536) (lf 15906349229) (lf 15906349229)) (node (lf 7449747535) (lf 16577200160) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 127558247841886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642899) (lf 107214061830190) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 1144019868133081152) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 1153030368271532102) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 8707863089876363362336) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021045) (lf 1135017067730141212) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 8781641045777941495816) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711701987074490430) (lf 1071978764487606352) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15369314467) (lf 864793392365174842) (lf 15369314467) (lf 15369314467)) (node (lf 1859779) (lf 9298167918430513791028) (lf 1859779) (lf 1859779)) (node (lf 9076843046387410583718) (lf 9445723834631716569100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293453))) (node (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 12953444521) (lf 1135043454868357240) (lf 12953444521) (lf 12953444521)) (node (lf 14698602707) (lf 14899634270) (lf 14698602707) (lf 14698602707)) (node (lf 8657903697) (lf 7231970438291049119770) (lf 8657903697) (lf 8657903697))) (node (node (lf 101715631349897) (lf 126456924602470) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 1135043455203901560) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 1112519965414375528) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 8191246184813662093372) (lf 8523833403) (lf 8523833403))) (node (node (lf 999887088878043286) (lf 1026927928699289640) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9298023808193998979228) (lf 900814494748737576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095008) (lf 122055186694156) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658083965) (lf 9445804952201567518828) (lf 8658083965) (lf 8658083965))) (node (node (lf 6912598055) (lf 1144021520219095098) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 129752707727386) (lf 128108608659625) (lf 128108608659625)) (lf 3457321)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309885) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15637749927) (lf 125357748478052) (lf 15637749927) (lf 15637749927)) (node (lf 876611) (lf 9372081019704308629600) (lf 876611) (lf 876611)) (node (lf 16846266603) (lf 130854501072956) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 3375481) (lf 1269907) (lf 1269907)) (node (lf 11363716799950966136882) (lf 1008893187614048286) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054855) (lf 1112510064977739808) (lf 6376054855) (lf 6376054855)) (node (lf 1859763) (lf 9445777885523826507802) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 1116999920173121560) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 8264852999531353325596) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 122054918258696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 8781641078763290329156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677910173) (lf 1135001673426501676) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 7084387488397454164012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425541) (lf 9445453618654073847820) (lf 128108474425541) (lf 128108474425541)) (lf 141304359002337))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370924) (lf 1135023667417153620) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925259) (lf 1112496869495832588) (lf 1925259) (lf 1925259)) (node (lf 1067481769849749676) (lf 140750776959046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 116558702772370) (lf 3473791) (lf 116558702772370) (lf 116558702772370)) (node (lf 1515671) (lf 837768496401563700) (lf 1515671) (lf 1515671)) (node (lf 8120967253) (lf 1112518863486812228) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 8707755003485306273824) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832345243) (lf 1008892087766876188) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 900815593455075356) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 8191201120230085984264) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527037) (lf 9445723866517553774662) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454617) (lf 1144021519413788718) (lf 123708011454617) (lf 123708011454617)) (node (lf 17248559293) (lf 9371954891426951331886) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 3277145) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218125) (lf 1144037463741677664) (lf 15906218125) (lf 15906218125)) (node (lf 12322920488879407095878) (lf 16577495108) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1076488969238724782) (lf 129757942218856) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 105562781081664) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 136352864796792) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 135805658841168) (lf 8255135771) (lf 8255135771)) (node (lf 8658034793) (lf 8781695102167609573408) (lf 8658034793) (lf 8658034793))) (node (node (lf 34636831121435) (lf 1144001176099864606) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557138589) (lf 9150548916650155622428) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 8707908112678497615880) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 8560289170271767347292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12148121769) (lf 954865384912748602) (lf 12148121769) (lf 12148121769)) (node (lf 1459221259480481796) (lf 1035937877941076026) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274597) (lf 9445777877827245113356) (lf 7047274597) (lf 7047274597)) (lf 3195163))) (node (node (node (lf 1206988891270258692) (lf 3359079) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11611218065) (lf 1144052856904466556) (lf 11611218065) (lf 11611218065)) (node (lf 1744981) (lf 16577790056) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 8781496940485470027802) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 139647641542782) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228358203) (lf 8264898033328603856920) (lf 4228358203) (lf 4228358203)) (node (lf 12839492374438441861204) (lf 5682227753418909384712) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 8707854098070271393852) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 900825489865179176) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 140746884644876) (lf 6913040483) (lf 6913040483)) (lf 70927023808609)) (node (node (lf 11745419427) (lf 963877535526600768) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 1008923977697722454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 107762877497376) (lf 136904835899593) (lf 136904835899593)) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 1908905) (lf 136352864755832) (lf 1908905) (lf 1908905)) (node (lf 1679555) (lf 16577003528) (lf 1679555) (lf 1679555)) (node (lf 7315742821) (lf 120959433146436) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 1515701) (lf 1116985076229275688) (lf 1515701) (lf 1515701)) (node (lf 122609976533143) (lf 891816092325429308) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8560136014899087638560) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 878294296783290396) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 8412471988117571960860) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 140746616209416) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 8707908145663846449220) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954585) (lf 878300895061114926) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 9297996777246626889772) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789637) (lf 8191201122429109239820) (lf 15369789637) (lf 15369789637)) (lf 141304358772929))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 1035945575126450262) (lf 4094009357) (lf 4094009357)) (node (lf 13758931085) (lf 1112516660705427468) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 15838576720) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 85771571781660) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 864793392700719162) (lf 1564823) (lf 1564823)) (node (lf 1549304248956272724) (lf 1153029268759904324) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549813) (lf 1062937480238071840) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894365) (lf 1116999920441557020) (lf 12684894365) (lf 12684894365)) (node (lf 95509714816837451367415836) (lf 900822190524940316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051153) (lf 8707745983091911983112) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 8707908146763358076998) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8265006124671624741008) (lf 963877534721294388) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17248559265) (lf 9297996781644673400884) (lf 17248559265) (lf 17248559265)) (node (lf 128108608643271) (lf 999876089399083020) (lf 128108608643271) (lf 128108608643271)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600047) (lf 1117018065000661092) (lf 7449600047) (lf 7449600047)) (node (lf 130856783569094) (lf 16577511494) (lf 130856783569094) (lf 130856783569094)) (node (lf 8657952877) (lf 140753327095916) (lf 8657952877) (lf 8657952877))) (node (node (lf 2214797321) (lf 116557897359444) (lf 2214797321) (lf 2214797321)) (node (lf 8120639513) (lf 1035951069262037088) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1062970465587003443) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 9445804910420125663264) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357615255) (lf 878304193193394216) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 9371954881531346681884) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510223393) (lf 9445804897225986129928) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 8707908158857985982556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 98967590600866) (lf 1026922978950807610) (lf 98967590600866) (lf 98967590600866)) (node (lf 1026932878649893058) (lf 1117002671636545600) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274537) (lf 87971265249306) (lf 7047274537) (lf 7047274537)) (lf 3490077))) (node (node (node (lf 918820095555379338) (lf 3244397) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 95669055717520) (lf 711654512695427100) (lf 95669055717520) (lf 95669055717520)) (node (lf 7852499029) (lf 16577822828) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 8781532969282489057306) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501156891) (lf 878294296514854936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105016045559963) (lf 8265006119719660945432) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 8190984947447971807240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 8191246189211708604484) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 878304193461829676) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 1117002670025932840) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 8117261023746805940236) (lf 15504007331) (lf 15504007331)) (lf 70927023611969)) (node (node (lf 15503515783) (lf 1026927930309902400) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 1135030264822464608) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 122056528871456) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 1333122667058085896) (lf 1135014321366990912) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1044945627757707400) (lf 1144050658216755320) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 107764756545596) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 954848892573876252) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 17181892736) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056439) (lf 8191345245313766752282) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 109964250251288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 8265096191712208519192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 84671522357256) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 1044942872669454404) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293661) (lf 954870334929666092) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 9371981909726180720680) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971973) (lf 7231844329804901122060) (lf 59930430971973) (lf 59930430971973)) (lf 8658067521))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1008922874092453972) (lf 15637881001) (lf 15637881001)) (node (lf 1794255) (lf 12013633548) (lf 1794255) (lf 1794255)) (node (lf 13429788191944845590572) (lf 140750642741316) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295474323) (lf 3416479) (lf 14295474323) (lf 14295474323)) (node (lf 466983) (lf 1008900884195442732) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 1112516663926652988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 8117450185926272122912) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478164998020239958042) (lf 878307490923020316) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221977629) (lf 7084324429206577840156) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 6936696422425988169736) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 990900775847329862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677893785) (lf 1026916381881040942) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664571351072) (lf 963880282963492908) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16443580645) (lf 8117450174931155845132) (lf 16443580645) (lf 16443580645)) (lf 1157564759124410592))) (node (node (node (lf 891803995751907463) (lf 3178833) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1417357) (lf 1026943873429831776) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 10737836064) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 129757136912476) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893319) (lf 94567664803884) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 1035933477075992640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 1112511167039520838) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8781641058972081029152) (lf 1040503) (lf 1040503))) (node (node (lf 12684861581) (lf 878294296917508126) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472891) (lf 9298023790048298139676) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338081) (lf 8191345235418162102280) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 1071977664975962192) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1368227) (lf 1116999922052169780) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8265096207105371308084) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 8191345237617185357836) (lf 131407143297191) (lf 131407143297191)) (lf 3195149))) (node (node (node (lf 900812294652559497) (lf 3244383) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745468585) (lf 1117019164512288870) (lf 11745468585) (lf 11745468585)) (node (lf 14430150867) (lf 14765416540) (lf 14430150867) (lf 14430150867)) (node (lf 8657936489) (lf 8117288053041151606810) (lf 8657936489) (lf 8657936489))) (node (node (lf 10805780617) (lf 123158389719136) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 1117018061578109028) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 1062971569863491678) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8781532987974186729532) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 963877533915988008) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 9372062967922403770396) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490593) (lf 108861046964236) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 8781713150650979549278) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1135009370007896122) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 9298167925027583557696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032745) (lf 120956614574106) (lf 8121032745) (lf 8121032745)) (lf 3375401)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 11342766217) (lf 117661167542358) (lf 11342766217) (lf 11342766217)) (node (lf 745551) (lf 9150593984532266614870) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 122058407919676) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 1134992877669023772) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 1112492472791433248) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 9445723842328297963546) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 1026904287253135384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 8412724187497681911832) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 108860778528776) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 8191345268403510935620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225564) (lf 1035935128222482476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 13134568226422340206660) (lf 8560009903114404757516) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 70926620958785))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 7181131821) (lf 1035944475614822484) (lf 7181131821) (lf 7181131821)) (node (lf 1925315) (lf 1112477078286237708) (lf 1925315) (lf 1925315)) (node (lf 130307497500845) (lf 127556637229126) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295670937) (lf 3383707) (lf 14295670937) (lf 14295670937)) (node (lf 1515699) (lf 1144008873016803372) (lf 1515699) (lf 1515699)) (node (lf 8120967255) (lf 1112511166905303108) (lf 8120967255) (lf 8120967255)) (node (lf 7852433461) (lf 8781532972581023940640) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506840682651) (lf 954870333855924252) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311901) (lf 8486276978811053899804) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 7231970428395444469768) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653501) (lf 1153030364848586822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454621) (lf 1116999921649516590) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559225) (lf 9298167914032467279916) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 9445615748240659480588) (lf 15906676933) (lf 15906676933)) (lf 1157563659344150720))) (node (node (node (lf 1188972293469052934) (lf 3342673) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906218125) (lf 1135030260728823904) (lf 15906218125) (lf 15906218125)) (node (lf 6375989319) (lf 12617932860) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 129757271130206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 107214464483380) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 123158725263456) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 1153057307581481030) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8781650066171335786528) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939724) (lf 1026907585788018718) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 8265096193911231774748) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321745) (lf 9445723832432693313544) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 1153043558988234832) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12148121763) (lf 878307492936286266) (lf 12148121763) (lf 12148121763)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9445732841830971326476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221))) (node (node (node (lf 147336437276676) (lf 3391845) (lf 147336437276676) (lf 147336437276676)) (node (lf 11745435793) (lf 1135043458626453624) (lf 11745435793) (lf 11745435793)) (node (lf 14430134419) (lf 15570108467) (lf 14430134419) (lf 14430134419)) (node (lf 1657395038999380072) (lf 8117414153830718210074) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 828750302635278472) (lf 136349106659448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1144050654458658936) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 1153057309863182440) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 8560181066288524214332) (lf 8255135803) (lf 8255135803))) (node (node (lf 999903581619609754) (lf 1035935127954047016) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592315) (lf 8486276985408123666472) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 127552744914956) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841377)) (node (node (lf 11342766243) (lf 109964048818240) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 9372062987713613070400) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 130852219371546) (lf 136904835915977) (lf 136904835915977)) (lf 3522857)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 125357748936804) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 9150621013826612281444) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 140750105870396) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3408249) (lf 1728659) (lf 1728659)) (node (lf 1387172460663054386) (lf 109962438246440) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 5839052823) (lf 1112516662047604768) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 7231970441589584003104) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 1135014318682636312) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 9371657643955939688476) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 127552476479496) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 9445723865418042146884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123705863954589) (lf 1135014320024813612) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 900822191598682156) (lf 1581121) (lf 1581121)) (node (lf 15638241507) (lf 7231970430594467725324) (lf 15638241507) (lf 15638241507)) (lf 141304359002305))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965354530) (lf 1144030866671910996) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8634058124478226382986) (lf 1112497969007476748) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1135037413930401964) (lf 14764703824) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 116560313385106) (lf 3539327) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564851) (lf 864790094165835828) (lf 1564851) (lf 1564851)) (node (lf 6510256153) (lf 1071964470836232243) (lf 6510256153) (lf 6510256153)) (node (lf 16712114357) (lf 9445624766435030515744) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 1008913529384468508) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 6862999529118679597084) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 8707709954294892953608) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 8560289158177139441734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123708011454609) (lf 878304193998700596) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728417) (lf 7084387492795500675124) (lf 141300197728417) (lf 141300197728417)) (node (lf 61029942616135) (lf 8707754992490189996044) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3178845) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884109) (lf 1035953267949748324) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 13288128563) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696787118) (lf 130857453863016) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 107215269789760) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 138551888052348) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 140749501890640) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 9445777888822361391136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52229017165851) (lf 878296496611885096) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 9371909845535072895004) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 9445777875628221857800) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 8707863122861712195676) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15369347241) (lf 963877535123947578) (lf 15369347241) (lf 15369347241)) (node (lf 11953940565910645915652) (lf 9298167921729048674362) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500755045) (lf 8781713105571002810380) (lf 66527500755045) (lf 66527500755045)) (lf 3277083))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953428113) (lf 702645114417414168) (lf 12953428113) (lf 12953428113)) (node (lf 5704933445) (lf 15838576691) (lf 5704933445) (lf 5704933445)) (node (lf 1007715) (lf 8117450182627737239578) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 139651064135806) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124059) (lf 8264916047727113371672) (lf 4094124059) (lf 4094124059)) (node (lf 12839366271999406669852) (lf 5903588682303826657288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 8781641074365243818044) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022470681) (lf 878297596391964716) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 1008916278968844328) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 5903651734897633214476) (lf 7181475939) (lf 7181475939)) (lf 70927023808577)) (node (node (lf 15503515811) (lf 1008911878976176192) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1117010368754810966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 108862389141536) (lf 136904835899561) (lf 136904835899561)) (lf 3326251)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 12416524425) (lf 136352865214584) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 846775145363636232) (lf 1794253) (lf 1794253)) (node (lf 8389501029) (lf 122058944790596) (lf 8389501029) (lf 8389501029))) (node (node (lf 10537345171) (lf 3539321) (lf 10537345171) (lf 10537345171)) (node (lf 1548469) (lf 810742500590780460) (lf 1548469) (lf 1548469)) (node (lf 1108007568553951430) (lf 1112497972228702268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 8707709967489032486944) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 774704907143184412) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 8486258964412544385052) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 6936669400828223897608) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768189) (lf 8781695121958818873412) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 106113677910161) (lf 109962840858670) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806492703664705601592) (lf 900825490133614636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081112293) (lf 8560136003903971360780) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 1117010368419266646) (lf 7315365933) (lf 7315365933)) (node (lf 15906611405) (lf 1153019920293822476) (lf 15906611405) (lf 15906611405)) (node (lf 7449960551) (lf 15972810832) (lf 7449960551) (lf 7449960551))) (node (node (lf 2080579607) (lf 85771571191836) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 109963646206010) (lf 2023615) (lf 2023615)) (node (lf 1549291054145634328) (lf 1153057307447263300) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 1153009474127659040) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832378013) (lf 1134992877333479452) (lf 14832378013) (lf 14832378013)) (node (lf 95509714830349899516968988) (lf 8264979100320919928860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 8781532959386884407304) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 9445777909713082318918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8265006124671490523280) (lf 1008913530995081268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595545760) (lf 8265006135112823734324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 1044912086343876620) (lf 131407277777095) (lf 131407277777095)) (lf 3227913))) (node (node (node (lf 756688309946753158) (lf 3293533) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1360147564766552102) (lf 1135032459752079460) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6510223439) (lf 655411) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 140753461313646) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825410057) (lf 116561319952468) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 1117015862554853472) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1062970470351863900) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 7305793462074738245692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282395) (lf 878307491728326696) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 8486529180390187106332) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838113) (lf 84671790792716) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099734106334) (lf 8781695135152958406748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125355869667490) (lf 1026927929907249210) (lf 125355869667490) (lf 125355869667490)) (node (lf 1026937276696404162) (lf 1144024269400817728) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500754985) (lf 103364428267546) (lf 66527500754985) (lf 66527500754985)) (lf 3178785))) (node (node (node (lf 918828891648401546) (lf 3309933) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105564794618000) (lf 774704907478728732) (lf 105564794618000) (lf 105564794618000)) (node (lf 7852433477) (lf 15972810803) (lf 7852433477) (lf 7852433477)) (node (lf 2056437) (lf 8560181047596826542106) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426366930962) (lf 878296495538143256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001528627387) (lf 963880281621315608) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890978005) (lf 8559919828922833928200) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250171) (lf 8560181070686570725444) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 878307491996762156) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 1144024267790204968) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 8191048000041778364428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8658067577)) (node (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1035953272043389028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 127554087092256) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 548869) (lf 548869)) (node (lf 10920940896786378440712) (lf 1144021520621748288) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044945627757707400) (lf 8265105231896812109908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 108864268189756) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 417827) (lf 963856091828633628) (lf 417827) (lf 417827)) (node (lf 14832804037) (lf 846761396367941658) (lf 14832804037) (lf 14832804037)) (node (lf 2023651) (lf 8560280126788628873242) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 954870333587488792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 9150539907251877609496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 87970057289736) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492541) (lf 1062957271447371844) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293657) (lf 1008913530458210348) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 6862999537914772619308) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 720652911562194956) (lf 64328745918533) (lf 64328745918533)) (lf 70926889394241))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 15637749897) (lf 1008922877850550356) (lf 15637749897) (lf 15637749897)) (node (lf 1925327) (lf 16577036300) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 13288210502) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295670931) (lf 3441021) (lf 14295670931) (lf 14295670931)) (node (lf 417831) (lf 1035922481959714860) (lf 417831) (lf 417831)) (node (lf 6510272597) (lf 1112497972765573188) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 8191237162221244547104) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813403) (lf 109961632899100) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311925) (lf 900814493943431196) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 8117288043145546956808) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 999907975236288582) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863938201) (lf 1026927929101942830) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575613) (lf 1117002670294368300) (lf 12953575613) (lf 12953575613)) (node (lf 15638241477) (lf 8560172032700990390284) (lf 15638241477) (lf 15638241477)) (lf 1157564759124410560))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 1941677) (lf 1035951072684589152) (lf 1941677) (lf 1941677)) (node (lf 5436465223) (lf 12013797408) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 130856648556636) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429659287) (lf 94567664214060) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1116998270368809024) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 1112516664597741638) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 9445723845626832846880) (lf 974951) (lf 974951))) (node (node (lf 14832345229) (lf 878300893987373086) (lf 14832345229) (lf 14832345229)) (node (lf 103916399665325) (lf 954873082634993692) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 8560280116893024223240) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634747966) (lf 1153042459476590672) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1859747) (lf 1135014320561684532) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 8265105214304626065460) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394310) (lf 8560280119092047478796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244301))) (node (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 12953444525) (lf 1135033563021803622) (lf 12953444525) (lf 12953444525)) (node (lf 14698586323) (lf 14764925020) (lf 14698586323) (lf 14698586323)) (node (lf 7315726417) (lf 8560009910810986151962) (lf 7315726417) (lf 7315726417))) (node (node (lf 12416458905) (lf 125353990381668) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 1117019161089736806) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1112519964743286878) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 9445615774628938547260) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 1008913530189774888) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 9372080982320913285148) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 9395896332) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 8781713156148537688168) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 1135014320964337722) (lf 3154452519) (lf 3154452519)) (node (lf 12027736546106338197510) (lf 9371954901322555981888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 122056126218266) (lf 136904835916005) (lf 136904835916005)) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 123158724870211) (lf 15637749927) (lf 15637749927)) (node (lf 876623) (lf 9298276029010826690656) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 127555966140476) (lf 16040960235) (lf 16040960235))) (node (node (lf 10109185075051814371347) (lf 3539315) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466515) (lf 1144000076923781148) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 882803943993278496) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 9445732849527552720922) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 1026927927625547800) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9150593950447406153752) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 9127460872) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419804) (lf 8560280149878373056580) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756967207516209176) (lf 1116987274916986924) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 9150395803058917769260) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777348) (lf 8707583855704349605900) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 8657838145))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 1342104577880981538) (lf 1117009268907638868) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 1112492471449255948) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598604) (lf 129755660517446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295670941) (lf 3408255) (lf 14295670941) (lf 14295670941)) (node (lf 1564857) (lf 109962840899630) (lf 1564857) (lf 1564857)) (node (lf 6510272537) (lf 1044942877702815812) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 9445615759235775758368) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361549) (lf 963856091493089308) (lf 10537361549) (lf 10537361549)) (node (lf 33538661785629) (lf 9150359765465805717532) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 7305757404690416893960) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224522429) (lf 8560280150977884684358) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677861009) (lf 1135014320159031342) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557171361) (lf 9371954890327439704108) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 8117459182130410602508) (lf 16443547845) (lf 16443547845)) (lf 3195139))) (node (node (node (lf 1188972293469052932) (lf 3211609) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12684992653) (lf 1135030264486920288) (lf 12684992653) (lf 12684992653)) (node (lf 7449731143) (lf 16577429564) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983758) (lf 130856782774366) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429708439) (lf 102264246198330) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 125357748519012) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 135805256138832) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 9445732852826087604256) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 1026927928028200990) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 9150539909450900865052) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 8781650052977196253192) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 1153049056546455632) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15369347235) (lf 109963646165050) (lf 15369347235) (lf 15369347235)) (node (lf 1459221260487139394) (lf 9150449853951027707962) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870067985174806694) (lf 8707908114877520871436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3358995))) (node (node (node (lf 147337511018500) (lf 3424613) (lf 147337511018500) (lf 147337511018500)) (node (lf 12953444497) (lf 1144050654123114616) (lf 12953444497) (lf 12953444497)) (node (lf 14698569875) (lf 15570722920) (lf 14698569875) (lf 14698569875)) (node (lf 1657395038999347280) (lf 8560136011600552755226) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 1269787) (lf 136352529252472) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 7084252369413516525592) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 1153057310265835630) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833147) (lf 8707755018878469062716) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581619609750) (lf 1116999921246863400) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 900818892795314216) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668512) (lf 129751768203276) (lf 140752589668512) (lf 140752589668512)) (lf 70927023841345)) (node (node (lf 11342766215) (lf 109964250579008) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 9372081002112122585152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915945) (lf 140747824168986) (lf 136904835915945) (lf 136904835915945)) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 1515689) (lf 126457260105830) (lf 1515689) (lf 1515689)) (node (lf 1486246157188972610) (lf 9372081032898448162936) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 108864805060676) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 1026913083681701928) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631495) (lf 882808893070671932) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 7305757417884556427296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 1144021517937393688) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 6346436651858344083484) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 129751499767816) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792886373586534460) (lf 8707863109667572662340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521357598865) (lf 1144008872681259052) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356260897) (lf 8264979109117012951084) (lf 35738356260897) (lf 35738356260897)) (node (lf 130307497681093) (lf 7305757406889440149516) (lf 130307497681093) (lf 130307497681093)) (lf 141304358969569))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965370914) (lf 1008923977362178134) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832738501) (lf 98415686582284) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 14898937936) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313417874) (lf 83572548526104) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466519) (lf 109963243552820) (lf 1466519) (lf 1466519)) (node (lf 8120868889) (lf 1071964475467087940) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 990879885126402080) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 1026906486276390940) (lf 121508719730843) (lf 121508719730843)) (node (lf 95507501207548606221221916) (lf 7084360458003596869660) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 8781496930589865377800) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 8781650087062056714310) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7084274890716363292816) (lf 878307492533633076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953526433) (lf 8264979113515059462196) (lf 12953526433) (lf 12953526433)) (node (lf 108203214782563847118798886) (lf 9445624755439914237964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 3195229) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 1035953271707844708) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 13289021510) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 140753058660456) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143619768329) (lf 13422952587) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825541145) (lf 139651399680126) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 140754065293392) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283625) (lf 8781713116566119088160) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882915351) (lf 878297596123529256) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557073053) (lf 9150593952646429409308) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313249) (lf 8781713103371979554824) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 8781650099156684619868) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15369412777) (lf 1008908580441292858) (lf 15369412777) (lf 15369412777)) (node (lf 125908377215173) (lf 1008916280579457088) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 9445795892225754628108) (lf 57731273498665) (lf 57731273498665)) (lf 3293467))) (node (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953395345) (lf 109961364504600) (lf 12953395345) (lf 12953395345)) (node (lf 51132995625029) (lf 15839158380) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007667) (lf 8560172040397571784730) (lf 1007667) (lf 1007667))) (node (node (lf 10404224882845128286226) (lf 702645114081869848) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8254890043) (lf 8264925054926368129048) (lf 8254890043) (lf 8254890043)) (node (lf 12839492374438441861148) (lf 6936606350433440595976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 8707908141265799938108) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749213) (lf 878300894926897196) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 1026930677478359080) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 6936669403027247153164) (lf 15504023779) (lf 15504023779)) (lf 8658083937)) (node (node (lf 11745419399) (lf 1008913531800387648) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 1035951073020133472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474212521) (lf 10738073632) (lf 128108474212521) (lf 128108474212521)) (lf 3440943)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 138551888470140) (lf 15637881001) (lf 15637881001)) (node (lf 1925325) (lf 1112492471180820488) (lf 1925325) (lf 1925325)) (node (lf 7315693613) (lf 127556503011396) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957907) (lf 3187075) (lf 12147957907) (lf 12147957907)) (node (lf 16443220149) (lf 837764098355052588) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951382) (lf 990895284127760444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 8781496943784004911136) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 9150341751067296202780) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 8117261021547782684680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180253) (lf 9445777908613570691140) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863954577) (lf 109964250431534) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 8265006130714777223212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132933) (lf 8707709956493916209164) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751809))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 1135024766928781398) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 1153057303689166860) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 17180917840) (lf 8523735147) (lf 8523735147))) (node (node (lf 5838725143) (lf 107212853870620) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 1008908580776837178) (lf 1368215) (lf 1368215)) (node (lf 12691900407449786155032) (lf 108863664291910) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443547829) (lf 8191345248612301635616) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 9150422815860589019164) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 9445615746041636225032) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513899808129212) (lf 8781713137456840015942) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 1026919680415924276) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1062926485121794060) (lf 131407277777063) (lf 131407277777063)) (lf 3260681))) (node (node (node (lf 900803498022609030) (lf 3342685) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452263) (lf 1135032463510175844) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580942) (lf 1466448) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657952873) (lf 6936696432321592819738) (lf 8657952873) (lf 8657952873))) (node (node (lf 10805780631) (lf 117657408987222) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1135030261064368224) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 1112518865097424988) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8117450201319434911804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 109962438205480) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 9150611967044938924060) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010214945) (lf 87970325725196) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106302) (lf 9445777921807710224476) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125356406538402) (lf 1035935129162006586) (lf 125356406538402) (lf 125356406538402)) (node (lf 1026937276964839618) (lf 8265096213702441074752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032805) (lf 107762474844186) (lf 8121032805) (lf 8121032805)) (lf 3211553))) (node (node (node (lf 7527046286980976582794) (lf 3342701) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564794585232) (lf 810733704497758236) (lf 105564794585232) (lf 105564794585232)) (node (lf 121510330785989) (lf 15973376110) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 990876586591518746) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 1008916277895102488) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928845) (lf 8707493781512778776584) (lf 123709890928845) (lf 123709890928845)) (node (lf 16846119099) (lf 8707755023276515573828) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293663) (lf 109962706640940) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8559982881516640485388) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 1384489) (lf 1116998270033264704) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1117018065336205412) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 129753110380576) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p36012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43260028234a18f044c6bc50c5878a0ffc83150c3805e16143d850c18aa213d285fc0db009942f60aa85452177036c0c5404f90ae211a026c04f0002013285cc479206d20260338808a16f0f141ef50b5890e14227e2c0c31f8940d63679034860b0a2c18250b385da0b1282bc4d520ad42c642687e3902a1f8a819c6cf206542be7ee8700a15b185c30a86969e573cdc79584511e4d3cde22584491e6d42ae09e850aa153035405950a78eb614c2852c7510ca9428e3578740a143158c7e9c4371fa5427e37a8304a13b0f2c34b509b81b6063a84cc53d09ed425e07482c4a12b039402f509384ae08c2408c88110211f3640a87cca12306343f0c8810fc1215e450885689431b3c250508f881e095c17a8232a11713543a8908aa11b1354845c5610a61422635c873aa10f048427b508580d2024c7f35083805601ba840c6cf0d9614d283fc6cf0d9614aa83ec41f083241ee2de86528fa301b43e187c5113e22843e887bb01f2002402550798056012a3eac8810fa941de2ad8d848e3b1c743948696a0eb00fc1fd83f2a0e7107c20c85bd0c9d217643e885ca0e3106c210906f851e0a34014506d8a9a156c75f506b8b7a0fe41f9506985ea2a7a833c84d10be117c20684f4a0cb419483385410a9a3d62833d0651e8e14e47a650658a8615642a78f42a0c710dc24383d8a0c307a47b6487d90d221f282fc43b010114ce17480ec8a5f14cc212852ea0bb109c217852ca0b7032c24f4fff8d960e2c7ff47618d961d82181c28b068e0c0c0e69047812600a2535c6e70d8a1dac3238746940701a4145904693ff280c4ff878514d5416615982af02e1415e2b1850e9083210420b5055878200bc22f83d120a7208c4235051805e413e037904d88be412e3e688151099412617180b0a08f0e2418146df8d921b7a7dec6c91f79411603787c700961ef644887bc8eff23b43bf88e2a03b4074490831f12394076190833512f122ae80e88aa90f3228443c4a6f8ef229ba7cec6c91f3929be3c58a6ea0034004149504385da3e72820c0690706033c0b442f9850a0be24a9c2b3055e05a24a4c36d06e625244018952a07f22b4455503d8d920bac36e503ba05a01ba411c8a110453f661698fd8a0733e3c3e15037878240be017902f00d93ef62fc8fbca06b033c819c465094140c61e0806f205f0f44816c7cd102a20aa40ec81d103e22a23fec8990ff940ae0eb8362a05301a41a58fe291e71aec05b48d391a623b43ba88f2a04f07c42e5494192721dc44a050258b221a5a4d8c6c905d626c2811c6c90bea1b72810c6c913612926537877714914066346873c9feb0e3c32949f59fea1e2c3c489f494a31e245284f9984060aac7cc87e490070e2c80c47b58f6a200a149c2830525407e36586ef0eb94076456889294071df43c58a02a037404c10347eb910e1faa7f9c5271fe54066034828b0df60c2a80bc81b112f226444b50158d6e1cf2528c77114a1401e034828b200d404e3f58887113505b63fd889482d705ac15d816ca0231aec39e500f8d761bbc39e500d8f6a2072805ce871b8e044476050098aee16c2803c37f0605401636486b120060ac436e48898d921ad417186dc8f6f1edc4448678a00715dc2e5500190321fee45287fa9fff1bec3b048058f6e201415549e990361fa644c87e890e722b443949b18d5e1b72442c8871109265e4d88997045627a27fec68f05893fee37786969ff306bc0454ff784be0b127fac9ff0f1e29227f9c0d305893e1e1458f869fe30a2c36586fb0d2d3e1e37d8f869fdf21cc45687e49fdb1bbc3af4feb827a06f257acaf50c3e2c327f4c1c503f93f9e26d81069fcb05740ad810b0e870a2c182868505891cfe3a1867d0e7d3f8e14586f506113f8636780c708ca127a7efc6c90d622c1a7eec28b06053f6e35c87409fb30dbc7ebc3a305563e6440b4b098d922c227eac6cd03ea15ec2e44fd3827a121c285407b828201ea7e8c6bd0b613f3e5cf8775175d3f363cd83850ec13f2e09c8fc980ce01ea7e3c0ed02c60b127e2c2e5033203b27e1c3b907560b1243dc06704a6110403e484f90f620964488824901310fc0a3807a8dc70b9c37147f790462284427425d84ba0aac3fb889910110fce1e383f29f831b247de4fbf80ce10ec03e4fbd85d61b8a7ddc67d0d1a12327dcc24500f91fe6362837b0e96097445988870ff13ede1748fb5818e03b27d9c28f01923e22585c1f10b992c1e17586e0960b2c145838b0b094e2c3a7d8c2ed0dc52c2617686e0960b2c0c58484a916092c0e25684b316053ebe0fc85770b913eb635886da8fdf227c3f74fab87821f0c41083d108e601cc08785108f6301bc3e387b1104a0f4a7d4c2dd07793e9e3e487f39102216a3d9c7b30fe53e9607280b09f47137434b47f191421fc27d0c4e108693e7e01b804a9f3b1abc36f4f9b914a222a416c89f10593e6645688049f2f0e041314f95843201827c9c7ef113e1f0a7c8c0e305893e3e44f87d09f1b13ac3528712813b02740144f8b88b2195a7c4c6cd03e20b127c3c38b06153e161c586fb060d3e0e0e580289f0310ec1ed4f7f86e205fc1d14f7d85ca06bc0764f7b8d9619347bcc1f90b9d2e0e2e985e117053dde0f885c89eeb174c2b9858a9ee7031c24f4213844a084c1624f7180820fda7b7c2c9061e0e727b6c5730b6d) (ReplayFast.packedGroup 6 0x10e41fd91a78b5a3e128d2c2610ca9468e04480e522dd3cae1238f2aa343021c1268fbea33f1c0c317519d8f8601ca8cdc5ad216d1d961c586fb0ec940962ce9024a32346441e951998aee17228cbc7910e79465620c84270c65464e232849ea32315fc319518f8c1e18ca8c6c2170501462e26580fc9e57022410c827b221a0a0412f8f911e55462626384f49f2303ac7c851878936034a8b0c4c722c1461641591838f9a01b28c0c82d104145fe0ee83a9038a098a8bec5a10c6545ee35c873ca2f310e42d68632a2ef10e42cf8632a2eb1d448395173848a01e28b8c22100b945be1fd803f00bd45b63a8852a860f1bfc183516b8192033401451698b7a17ea8b3c7030c49459600b805ea2c716f41f751618a7213d27d0c4591f41457e7f083f0a2bb448c1e9515b8f7220b41f25159a21601728abc21b0501455621d8fc8a2a704e403c48a5838e22928a8c0170032442c14d81df07ae02d28a7c3bb011206ea8a6c85310e9452e2f0804aa293049c845514787f20f728a2c68d094112fe36880d5097d450e044822704fd4506017913f88f20f4289ec1c5005144ee26580faa273120c34b51378536442a89ac41509ed44ce09388a2a263166c2d78696a25f1d443d4512d81c60842884cf8f0996442407c51119f1e132c07e9109801e1eba861c5b50529429e10c805ca13f0bc411a508b8126041a83dc3a9222141ae015806ca0c3039402e4fe5886e121c85b4fc7805e0f427dcc16105893dbe30487ae9edb0fe48814f3788ae41ea795d11100b92c0e06f80e7058922b622b83f0914b16542dc857c9147024c05948a189ae13642cd8696913f1bec1c583049133008c05842238b7a0fca108c21104460b12448c02b2211223e0348fe4911b030c7e3488b8782430a443c459214d2206363906090e3019c7dc474b89722c0a36ac6c71ed916de36385b687a30f041e843d587820f521e7c3c1079d0f4e1e083d28d871b0c36a47498d8a1d223a3c6c50e950fa6362874687c70f0c1f143e787860fa214ac3c307cd0a0e141829487cb0f0c1f2486f86da3dba436c28b213d21ae79584471e6d21a622b906a903f116484547ed903e1fb241cc8991071205644c886e8feb20543fa47d9902a1f62403c8a1100d004e45080128fb721ac3ed4453910e114a430c88710e1214e452888a90a322944514843914a21b2406c8a51019023e456808e902721a4409483f9102214a41ec89110a120c644888308f5f227c3d7483b913e218233cc88f0cf120e6446867888a7210c2294417907a105a41bc83b082d201e41c84168f9f20fc20b47af906e105a155c8070555023e3e7808e80271ebc00950438d92410a82fc06720bd29ae1bd8a6aa04f1b34813505b88da416a7f6c6cb1fd9408e1759022a00b179c80250038d9a400a7e6c6cb1f993f9e0348fe69f631b247d84fad8d923eb2371c6c90dc52c1e3648b069f5f1b347d74b0b8d9a2c2a084c069021104160348104821701a4085410d80d204321fbc3c707ed0fbe1e383ee9ee30f1c7b8475d8d961d72185c28b06150c2614583088ecb1b2c3b2475f8d961d7a083c069020d11c61e4847080ff019c03f408180ce020203cc06700f11b8636486e08dbb1b2436e46db8d921b6a1ecc3c507b11d8e36587628b971b342e54f798d9a3de22e7c6cd0b9d171e36685c69eef1b347bb45c98d9a17222e6c6cd0b990fd61e383f487e30f1c1f8457d879615f21eec3c507b901f6033807c9ee71b3c7b9449d8d9e1272252c6cf0949127e367849e89471b3c25143df878a0f7a4a4c37112913f7e2fa8fde9f030f147c0512b88e6142a433c88110cd44a62e281fca24f0b140739125853602c2891c8230f75448610d81dca23f01243e287ba87bf10dc24285af07bd447622b8434a1df1364877511b8832109428551198b26168c34b43db878a10241ed5063878a418a88bc567077644560449113827a03940de47c591421f12882c0e5220944461db910a8f8b1f14887510b8076442a887c23f00dd418e2049062a21b0ea4130827ea21700f41625105a20a02ca03dc067010e01ea884d07900920b5c7cc5107847e01ca882c01700b93fbe7f7820280f710fc03d5103878a418a3e0c8150f8144061138064a1ff1adc39d50fd881a43ee38684f6a1f300dc83c50f781b615440c750f5806e35ea7cdc2ab0cf23e6c40350f38d6e1d02878c2e5016143be26b8696a18f003407e47b1805e1ec2795cf2b089a113c7a5485d90ba1892114c2290589398e731811d218d398e6c381171cc543b63d987d690170aac40f880aa1471ea485187aa8fa722843e950eb804602d2874c6030c0215dc2e750e78dae1eb2736c4030bfd397e72f8d831aee04546cc4e5f9cbe044408f8e6c9cbf3a6408c8e5ea1cb1eec871c8a10f8943861e484349f0b0f141ed4ee79dbe1c147734e659cca01b2742c28b1f09216e42d8881104d35f67428dc5023635f2742c11702463a1286fc6f90ec11f4601587d0860f0a2c1c483069ccb1f1445087bb1af7036c0244d759aea047408981211af535d67328123023635d2732cd89022e399286ec28b060d436e383870d1c91436634b90ad079610d243bc89910ed435e14d81daa1ab119434b488b911619e2865d0cb01f9434e0978093016d434617a8e82a19f00640ee50cd8032076a865c00d0469)) (q (ReplayFast.packedGroup 6 0x109c82e852b07221d7a961c1c303821f9a916c0370f7620bc024804b052a0b5c91652178c1e485c21a52c18fd61ffa931d26321151f9e10187e70b154af62178632a57704b426d850aa5673dd43f3c8430fcd4aa6217850a8027004c68452378d86405c1ce51fb8ac2307a009c013080546f60a38080a2db184c30890c9891644e2643c24d0b3e321a009c4091dd6004a84fc4e11ddf04bc8454eeb8b4e086c85b824503c602bc0404e978ab632746bd40138026100a6cfcd331aef412c9554c1d891e307a009ce09183a10240098d970ab6169c7f290b71dd211cc08f8d3309871f348334013888e00dc91b80130aaa4aac4228849105a1ef441e82950b66036c02681ff0b4e42dc23984c31a6b1b442fe4d33805634be08f806c8027111c0098d989a5b00ac9594c9fa1ea3276954845e993705048fd4c87810242dc2838638983b30749568df0983f11648b64c1d9c124a642048c8719ee34bc6968d250786326c60e8c1f08be211c64e8d1d024e024c64f8d350b3e42dc2458483048e49fa64fc7f121c6182411f880700de1314002909f0215327642b80f31a6a167c7f290b71a6211cc08c84cb09e903ce3f890e30c1208fc403807100de03cc8644c9b8a6e15342a08d31193e34ca643ce0908124a646438d97193a326c76e8e97005635dc22f884721c601bc11c823f1dde167c8bb86390436078c85b86f10c220a8489c4d778a6e15342a08ee9193e3baa643c0371c124a642048c871b2a360c8de8d7708bd366e20b87f309e535de1e18845105a0f942498d9b1aee1ebc95e860908e6367c2cf90b69aef131495d8d77257f049c0af908aa57b211c42b884507861ebc30286091b3e167c3178fe50e0613cc6cc52bb898a132c8508d98a37b14dc2a685411b32366c64fc4d51fa5321e70492990812004c20144958b4246f2009c02b006e0f0c2e892b100da01bc0878239047e327c2a6811908be211c4228849105a1ef41f2829521f2012424a84910b6607fc0f480d505ae080c3f28013012602cc8fb80b107ae120c1448e1124fe023e36485fc802739c4643859f03ba023c0df8012993f4aec2cf8fe5216e328464f9282a57748dc77952b98436091c14052b78e56159c28792b5885e18ba959c06f2563438c958884708bd12163098611090a11fc34b52b1806e1f0c3e3882d0f7a012425783e4a55f0eec14052ad810e3f2a955c55508bd4aa63e0884c9f3f3e7c14a529f888e4a7a953c72b0a1148c62d69230a3d721b408651d1888e00ac8f591d0a54b20c442452a3a09601b28e8c0370f7620bc8e852a1809e13ea94fc03700da1f0c3e3882d0f7a474294ed04b00dd4a6e2658806a533111c7034f9f8bae3e7a94bc4e102dd4a560429172a27f00b489f52938c1e1952948c09105894a3e0048d7aa51b095c329528b860a1bf421a52898e0618da943c02901460782860c02d08f2430442d83d0a50b0dd412e528389164a06241927fa3d218ca93ec5770d2d49ee26f84dd24b549e626590c0a4ef20c441b50a9805a0f440248473215149d6860885510b23e3c41280f900060f42939d0d303b2417a938c609100d47e61ff91f8a4df000c87a526d8c1208c2935c10b241e041a8c4c85b231149a616786c2a4cf143c28586b90de21a5a932c39504fd498e1c4810aa4c32144388525f810a093403e525d829e062a271c4e509c6496e2cb85a90d2d496625383e4a4af169c0ef50c188f2430292ac3fb2205494e06784a28fef0f443fb84bc84530854114525188a21eba927d1ed00e5493624091e8a49712ac0c5524988da12828c4c53f2311491e09992458126042a920d24121e9456e87a8037089a124c8ad5243886a042c37e8304a4831eec871906aa47f20ac11f87cd00dd48f604a923b892e11c291cc4d5086948de2d38fe4a46b0744014523382aa133c07c520b8872482a861c44f218548c612381e2a45f47a421a522d83d23fbc440522b890644c2914c0e92215489e00c81dea44b42b47d04f938c1208fc11a8f9300e1439687290f4a3fb0f1c8fe48a38266228a911c21900c5488607082c4a43f010c162521d847208c290dc38906094866034843d0c1e11647d09217879646fa90ac43d0e62122428852138c1e3e860348fa0a4231444085920f871221b2906d1c90d2d482e2d691b4a23f036c88f520985c203b2903d1ed00d94816017910ea40708fc445422388ae088a900c53d09e547fe2208253010147f6307911ca3f71104043824d00fd472e35a91caa3f310e42cf8f84a203022488051f1892647c28fbc0b10d8202ca8fac565169147ce2b3850ea3e3113c2da83e2a3df01bc8f6d02d07a547ae871806ea3d3184c3088696a3cf039485351e5811216b4123821903ba006483051e3848e45e28f0c49307c9477e35d8636a3bb1f3442051dba1de1a5c3098434a38b183c2d091c4a3b3167c7f251d7878a10e421a51d5a006194a8e9c1ff0095474614a85db21f1473e21c91a6a39b183c79b51cb85c61b7a8e4c09508e1471e01181dca36746cc87c51c5914a46fa8e1c4390b2e16a41eb90ef0a22189c21a51c189c61a5a8dfc43d0c5e4386398871f21de438434b51bd848e086c8ddc1dd004602ca8dcc38710d946de30587aea36b183c1238632a367439484151b18b5a3f928d7c21100b946b63928696a35710f4395862ea353) (q (ReplayFast.packedGroup 6 0x107495e521f859e0a0a8c6c37d0e8d460e1ac873e9f3f00b442388451092208c41687bd1f3e0f4a8b1c60f087a4b2c86f8434a1bb16843e7c44104a6463a20bc609047a0bd420b87cf0faa1ecc07e800d25ed40e6265811501f13f3e090853f098e43ea75dc02d07a13a4601b829497c3043c8954bdf8056047c9204bcf87a2216c2794bcd8b4218c25e4c4f72306217a5e3c4e1092e026c2384bc590b220941e74bbfa07201b25dbc257046d2e663968630972f0eb48c64b8f89aa15849534b69a61601c25a6c3f91f092c3e020921e961b10ec1ec4af7818614b22a1c4d508aa14aa18cc0850805030639a86b70e621aec99583190d021ae40608af7027a02e40728b0d1c22037c0738197035e0f342ac854309aa142c20c852d22d22c3c3318e58961f1064341867b110e0b1402185c504be0fcc83e840a961b1cc471d4af79fca38822a1c6bb0d721abc340849f169a150c1928bc9178a12a45e3454397c62f7c2548be086331cc4995854306312bce01a88048a8715742ac8eba86331cc439a8e110d5e1cd435b86b90e621aec99580c10632150c57b869915e62c3413a8be3096e2f7a586c6af0e6a1adc35c87310d764cac18c854315f343ac0f04af78736051c0998d8f15ee08ec1ca8b8d17563f3c1878e85172d2bde139933295e72c345878af915e61e2c57d4af3859e09bc13b8af715e6079c2f191628a87150c06a81471fca36a40878e111d560e6c0c787df21c601c40368239005634ec10c81e28a870354708810f16d2150c0c787df21c64bc40a38d6e96d30e6c2a1c1470116015402b933c8633030499586bb0e621ae4393873501723a4428584d509b6384435d86af0cfa150c5b48b8f06321e2c5de827525b22e3418e8bb6863319f41928319065e2e645e690dd17ae0aec1578bb980ae03b25ccc27525b22e5a5c7cbc9064a0cbc5f1827517552da635d86af0cfa1e245b48b8f0f1e2efa5c7c27525b22e3c18e8bb896d30c9418c832f16d209d496c8b9896d32f3c1838fff16d22fb40bc851b1d95150e5a6855d0a863b2a5a6c6b90d5e1a045ab8b4d1ee612a45a84e918d6e1ae439886bb0d5e02e421f8e910115458e10192c105054476182810a9ee3117c11c929c9def212c22f4e9180ae0154301930d1ca5030635d86b90a0a030405c4d29878e4472060c6af0e4e1adc39886bb2656141435c933903623f94060856f0806102c22a8f711c76198c2fe85bd1cb12f6608892f09683115c8b140c18d5e1cd439386b70e621aec99585050d724ce40d88fe51a520304759933f26762d0477b811d02262f643018dcf21a63a4277bcbd90c063bda99dc39b26754cfe17283bca2d3031c2504eb385760abc07640c183621adc35c86bb0a0a4ce429980c1016d34a60d88eab1d7606c469483cd1d66100c205856f08aa3dc42fe85bd0cc63b5a7b8c5f10a663edc7b84eb38362035429b933d03fe01343de884908be19ac33184471da23b5c8b48eb2a67b180c9868ed0a677180c9868ef6a673015499880b6950f2a2c54284a9150d327664e8048a437042c90d8106a66f111c99ac55b08bd4cce05a93318046077a997c54908bd2ad61888ab4a65b10dc85b532b8e621c9c72d532983fe0132993c7370e6a16c2050c0a100514c9624f874a970f07142158431007a00a2592c329065e0c745da4b21970e4c3c590830f16494c3e5c3831306322e225bdd30f16f617645bc5323848e4b3a990c23f04763bda98fce3b1c5e474468b4b938892150422f4b8796462e1c1928b92a1cf1c9c8734bdb97b62e845c8830f17352f6e5ed8b9306362e225edc315064e2e1a5eccbdb17b2178c5b9515d805a457498e40c5818a0304014531d805a012298dc02f00dd2a5e2f28a96a63300dc62b531785120a3c05b531582861cbc28653138faa212a903c58507a52fd601792069603032c01445b98b72194a33bd03f0d8a0dec972867710092bfe1b781e725d52bf657e8bf515fe12b45804bf5896212bc5fc4afd97e62bf425c8bf4a62310bc20e862ea4d31a84934530f8bca176c6005031805e40c2606c6cd0d96193a605c5411c99302602083f2980f02440584b058bda1b823a5cb050e96301c25784ab1815301e60484b518191d2e25b874b0962301a948c0b901660a24948530da61a17842f28bfea61b2dec2ef8b76a6173e9c27a5309899613da983c84726054c162638449100d144e3e390e3104a211c1e8845f08e614dc286c50d083a144a981c54d08bd4c060178d2ea5ff1fcc27d407f8296092403f52fd825a3f9a97dc85b09f14be61e8885b09e90a660748299016146be04491aea5ef182411a52f5806e0f92979c54d08f2117c82983d0a5e300bc03652eb85a24baa92fc44124bd18e62fc8b068c6318c420f8638a5df07e42e44fcd8dde148c7e652ed89c204220f9c02920de07cc16252eb840e27a64f483a2a5d31bc43798434a5cf0bb407652e586f60fa2971c01903c14b861fe803f04454b7e21f81410a151ec61e087b0a5bb1bbc3c98738a5b71bac17c52d986fe437296bc6e707d14b561938292a5a73a943828eaaa5a31dbc1b9839ea59f183c31a52cd8dde1d8284cc4c7213148b63e390e3104a48b41e952cb89aa116421a4f8b8ea23e2a009c013079a100a964c24501014a8e08f92a325554b1e238927ea58b18143818634a0bb) (ReplayFast.packedGroup 6 0xec7c8821100c94e762a28493089a14829ccc2ed0dbd4a268f49288a72b115421a538fa4e2211a9c3c09f00514dc6224853b08bd4cbe224932ea6d70fdc3689369891e1302983d1cb0c054b6e26384f6a5a3047c85c509d87924272908c43f028e024c26d92111ddd4afe01692f2a15300c48545237881a117a8f0c6b30db546e611f8d2d888e34b23e2c7c5108d469e1e184c7089a1eba8cdc3f9002544f600991a6a18f138495f5029887242da7f6c03714513e364168a289def13d422487f31ded3dae83590e3260d397e21c919a860f0fec1ec410382060c1a6bac0930219298626392508caf066499f434f869e46e2328c657084e19420b6d39302da49a252ec44101012966049810494ab0f1c021913c945311348f049f9810e21ea4edc7631ffe0e141b349bf8dce4e5c96849a58d461ba430e8710931301a403389699aea397a4a4c1eb0c8a1b5249bc32b0c461c42473c69d0bc6200e16c86c282e3033c0b8439f8866108400f842911ce0e7c49b8989129229644df896904ee09b44fc8633134a1e2c11589db1006078453086552052191c52e86211ed5280e14e81e0937f24dc00f81ff03b9252649b839f003e472c0f04937873e239c13a89f91292297486389db14060c3c18989bf126e472c05480af271e2962501c8e704ea27e41cf8a29140629643c58e14940728a44a48a5d11ce09d44fc8269073e38543bc8a0314c1290e442866c9453252452e88e704ea27e413489a506de09cc4b4839f003a0d741b089bf1426296482180b094270b442f286a10f1648da501c39f086610a43578f9d0db60abc7f686530bda284a4a4c8e704ea27e413489a506de09cc4b482d1073e1e144a4839d10361ff444b939b14b2472c9ce494991ce09d44fc827312d20b4413489a5073e0c5419389db137e200c8e58a6114b229ac9b59386873f239c3b3839f13b6200c5308949218e2974139827504d225a44fc89a50f4e0b440f3837314d622c445a87e9201a4b6c18693950ba2080a4a4c39f13b628a480389f913124da44d280691fc629741958a031292200c5308767148626fc164839d102e40fc5354a43873e276c5149007003e290c0ee4a29873e276c4018a610ece0c341d989f906e628a48148a5d148625a4168839d102e40fc96b863b1f1a0e1c131864303f229527c6ca29076609e4521c39f13b640a440187a70d6a086c9b84a29873e276c4018a6111ce0ecc4fc8373061a1d9c4df82c9073a206c40b87fd207e28a413689a50c8e4b943388292945327e44018a6106e61d9c4df82c9073a206c3fe806905261a9c52e86f5061624361c38278873f239c1cf89f904ea2624137890c929b1acc31c439f873e007c0ee898911ce09b4486c22b13490e7e473839f129a243440d87fd112e1fa49cc8a5d0dd22064428876704e609a44b489a505a2079c9cd8a590f2e290c7c68a290d664db42e89371273b4df44df539b8d36179436153998f22296416a938784e609a44b489a50bca079c101494d862a0c3c1898a5d137e24dc3c987910152290c9cc8a58921b0db43b392da873f0db43b388e714c24e1c45a900d073e243449b831325b524361b6876711ce2434521894d14ba0c5496d537d8d4e0a4a96dc273073a0b444b4494d86c214149cd490d872a239c29b87a906c24e6c9be8507015228a425a890c873f239c3b38a61270e22d480688af101a0e541cf89370356290c3d4836127390e7e0b9836d06264b6c1cf80f105a625340cb890ca70f4e1c13489a4a73b05cc0348fe313b61bac1b688e703460644486894d05a6146c3a488b5201a0e8a9cdc06900ce053449b83131cbd4e6625c890ca72f2074388539580d23f7418482af0cfa1b829c9c6a105254e463cf82e71f394e3e48684b714514e362828570a71701a46f882f51bb54e2610c81dca70f191c3bc86eb25c94da60349368871f0e3c3b153858ede1b9c3a45383870e0c2a9c0c3870ca94dfe8e58fc103bd4df600f81e104e6077a8d7c16102c646ba863c069069e3f8a3f7d03f07d108be3f78f8f046608bc20a90c6a6f724642f28938a08301a40b58431085241043d087950a55294637587489493294452453798afe2fd29bbc5e117e94dd635a9370a6e70e0c1de49e985a227a4101537185c61b82526c35d0a210cee08b82f500e60cec408c8110f9128c62198421048e18d2512ca31149a13c4512536f8e5a18d29b6c7e904054dae81f87e4a6d30e1c7ee53678e6e18d2518d36709da13bc5185367925613ac49e4837904a20da9b2c3c7079245a2471c8e511c600a29b1c7911f394d863598b08a6bf1d540b18530a6bb047c038535b852e08740ed414b82964d429a4d3490979083e10793598b823fa239ac7350d2d4d5e14986ad0d4e13e2579c03315e54d56287850b086a1cd4391848121394d4e0978fc8a15b1a5c85683cb25954d461278080a69f00fc030534d85ea08d29a5c48f07ed444617a860b22214d2641e8848a68f3ec45694ee39b5208ec7715345a3ee1234059534380323f541f953418aee171a99ec13b0379104e0ae81b688231044007841326720bd43eb933b8f6608d209fc13f049201e299cc2f5023603f20adc09702b6041a995c29d03b54c2e09d83b506d54b6610681c503b54b0604880e101694af67d38070a54f08640448280a53b16ac2cc8696a483)))) (q (q (ReplayFast.packedGroup 6 0x533c32e8e130c1208cc8ce82f1248e37b2a67c02f1c1238f43038233233a533617892471bc5467617a8117045e46725f0d0e310462f82a65c1f703e5532601785090a1e11cc0879410a98f136c09b850ea8630a74a185437826650daa37c02f07a63f1c2bf946ea98b01cc8f6c57f23d942a600b90a8a987158ca5c54aba95635eaa26c5452899492e253924aa8bf1424286841b28bd0f9622683e4a5b714fc96d54c1896a0132a5fc25724d952f6224854120a152ee2239050a85f04b4a17434586fe0d1443654b9827a1432a2ac44d280d2efe12b94548c7f04445df863ea96f0f2c0e38028a467187419e463f822248ca28fc63f0a3d52d6223922ca967193429554b18afe4ca2a57c2dd058952b62bf87b0a5f711e497d913ea957002c93648878ac6135444354a98c9a17f2a53cfbb061551dea3b9370a94b0a6c05c54a3898e11241e094a1a4e2526aa4fd2a51451527636786cb0a5d526e4239370845308a47c88064a9331c3408d84f6a7e703ac9f9549785e2491a1ccc85307320aaa427c3d3109e1892a4ac14f2109524e35e848ca923051414e88992875523e303844f0f5d430608a84cb218152362498a0ca917002c97b4763870a1d8aa44c049009603540ff9332a90f4c144234fef910207a406c8feea15b1c6c39390aca5ff4bfc41354858dfa0c22a41c3f107ee16f42054c9f8ab600b42238c9ea9030734014547f8b8a0fdaa3ec11328f70bd4a025479908e208c75d88490f7a2114416844725ea12ac9d25477908e208c89f5475805a51ce22392f29f6b416c05b80b305c23ed2a38c1c70af9516e06d945aa8df11cc999546d85ea044c59c546b887e051c2885469804602daa33c0b728cb008c0f05245825e4912a31c85310ea2202a30c7410f4d44960749124a8bf028c014545d826602caa2dc4790fed51663a885610f55515e193816ca8ab06fc9365453a0261b0a9cec289051a077a266c24f099945361478289016913360a2807887cb4e7424984cd00730f8c1f2800100720f4c1e886d50d5211d48a6545189121a5aa27c131021551362498520a897030c162544981c2024406954479fd20b1293ac4790996045493a54458996046c20b5435899650d256cc47915b1510e2a4906ca88311cc1e7543d837e077a86bc21d21ad484601181daa1a7132ca1e4a4da1a604bc21f84db237a2934908543f853a0d92a1ec11509e93f9e06180971fcd469e8d388551f9d50ee127932aa873025c086543789b61442290c155099e1482a1ac113082d50ce049812f016550c60498131016150be26d8108a85b13846ba542b823a0632923c4db248d50a62ab839b0319509e144828d03c1509610b829b03c52b9601891d3219d2b8e57185d915c9508e6ba814ca843132ca0fc11909ed50760f18289027a07740e281c716061a5c2409290a8370a7409d9416a8330f1c20288d8a82f0ec41b55415883a10bc31a4e8ba82a045c0918e8aa82b39cc08c8ef49d8b3a7c0918ec4a8271194246541180e640b41e8533b805e045c17a933b00e5354629d85531aa14efe12593be9d9f14ec2a98ecea81f1b341fb540d880201828edc43d23b5502e21e862f085e14229e3c419278d3e7e01b8f9ea77b4ef499754098892501e26787aea6530a7457c81e301aa4ca2928c4c70c164942861c03721854f8e10b93e2a80b133c0aa80faa80748dc27b540185120a2c1b453ff851e0a2c08553fd8192030c05853fb83c607840ff8023016202dc06a8473009a448c75d53f98a92157c7ac53f78afe46fa9fac479206120460398811066d4fce10e805ca7df024c09893eea7e3024c9f7c29d016d4fb627291c0a7d7112497953e988f213ea9f3c15d14aa449a9f2c02703b54f8e14b81e2a7c310642138636a7bf0d949eec12b06154f6e36780cf05894f6616281c5265503fe1b280ff06d54f5e39692cc811f1b3404753d5887a1cdc0a19056a7a7469c422505387a6414c9b853d18e0618c29a2c0cb2689104e0448412a25b022489649bf8ede26fa987c23b0675444608d911093b7407c4ed49378d4624da592cb25261d4f3e22392aaa56f10f495b529f80564a7a939d27327954ede0168d7aa737091c9db416d859e05b299cc4cb267128960878a24a6bf15949af44118efa4e6a008c0110821321e2208c869dd710ec77551878082461a9c9c24722f9195e1c186569293174c4a45385859e4e4a528c373270904fe043813e86ef0ddc528521f8d42487a582c6b316094c562b3931480ff10fc03f52e7818e4b9a440c5d7110146f621f91bc829710fc0a553cd8f3a410a9e5c43b216d4f260639032914b1854452505b8d9e416a811c6b120454f1e2138634a78b1cdc21e824b0c694f0e14e81e2a783182c11a53bf8e6e18c29b3c43d26cd4ef682983d2a6771f2c305933aa76f10f411385a103c646d40ee81c5038e18c439593bd00324eda9dec3fd0b9e4eee8e585fca76f4edc03153b9818605ba9dbd0430c054ed639b93a0a767131c2905345818e12649a250958d7e16c2209d09501ca049c896907b08253fd67fa864ea76315dc2f58f76a75f158c28553ad960602c29d5c5a707b92f867e38be125e14ea6042843b10e142160999084a74f0fec7c253a5806e4c729d1c4471d214e8626d81370a214e7e09582fb02ba0412896d39f00be44b4030539f807a) (ReplayFast.packedGroup 6 0x4212641c13d190a37bc893815d21090f9e018801701ca0a1c01783e71042209c415882d0fe61f34039810f016611cc7f58e151906382a7f5c1170246379471490c7145239021f3c227008e00bc1e983d10afe11e40478e3507ce3faa641c1190e0a153c2798ddd098e2e168638e0c909f08fc42749ff870e4eb2427cc8313fe40ec0738609050e38fc10d802f23de382438387b7109e38d42bf8b85027a472c36f81df0d6651a281dc609050e38fc10d802f23de382438387b7109e38d409e821b0afe2e148e5889903bd320e4ff922d190648b4073821b050e00bc81d83d30afe023c2ff860323961b7c0ef86830cfe0714581910d0b9d48b610d8287005e40ec1e9946f0afe4c1a8a4c4db02b645227f4c7b1206215fc23993bb266527fe4ff83cd08063fa49165149827a45227f4c2871c7e318c62f8fe9288d452603484db2292024c9f34fe981be039c10d910d0b7a3fdc5818b0f1fd148b610d91ef1c120a1c71f8707245a511e32d8e3ca45b086c01785bd0c12213c2bf85fd239651bc0ef882b00461f34a6c80b093ff0f3420189ff190700bc81d80e701be320a8f7c3b12459320e10d8287005e0f4c2bf808f29be0ea410d865d0cd247bc72e8c830b7a2c3ca2354df850e09fc8f7c65d0cd2320c7fb8e5c93ff47bc10d8287005e27fc0d683a9076e40ec1e9857f29bd27fe10d82870c3200bc140827f048640ec1e88479005e0f4c2bf83c728de472c0e685fd0b7a17041f68263071a06dc09e80a30e7e39244ff8028a3df00bca71857f23dd538e10d8287005e40ec1e8946f08e6472c2fe94e187d61d2aa6fc08f005e0f44a37847323964a44a6ec5c10bf9536e01f8f94a9b3043c03954d78d921b2c3d5534f81ca022410c9205a14e4d3c0324be984864f0a143c3bb240a022410c827f04ae4a9c1218239050e00bca6b8e091c72161430483d3109e20a441587b30f9a2fa2a6bc3bb240a022410c827f04ae4a9c1218239050e00bca6b83d3105220ac3d987cd00e6199c707860904660c8442754d7a40a0a1c2c2935f077631cc6378089043209fc1e6910d04be44b47c890a7269f00fc200523f847e420a7fbd10d1fed481611f9205050e222c71c52078486506a902c28729b248149a7923f050e00bc90383d129ae11cc1208567005e04f4a5c870329b602e48998291261e37a2a6dc197103e52f4725534f850e4d3ca6cc23f29a5535e90383d11c1e11cc98a534fa47e4d3c902c82b0f9a48129a7c287077600bc90383d108e608fc2b3813d297206f439394bd16125164725523f850e00bc91f934ea9a7222c9afc65d1ca94d3e01792071a2a44fc721422388ae16f41118c0917ba084a8a7d3ed0219450e436889f0f5144561588262a0b30ff49a747b7805e535a143c23f0f6e159c14383bb20b2450c88a8d0ea287159c1dd8287222a535282cc7b70ace086c14383bb005e4d7c62f8c631a1e02248a1910d20b2095c12f919d1f22534c6f150598ace086c1dd828104fe4434121825f1a12313c6268f91037a453c8ac812d0db2516482c54d3825a06f29afc8a50ace086c14383bb0f6240c4a5e857f08e6023c9af80892286443412f94d30db2039409e9290a6bf159c1dd90e71832344c877813d103e516422c8c1f26be142c36c93db083e16fc12f86528f6f08fc14383bb005e1edc71a8d0f254e090c70494d788f2048ca0847b78f6e3faaa6ac65d1a3148b6121828098cf19747234be984660c8403947b7850e086c3d890310afe023c23c83e788e634446328089221a0394999829b22b10a1e11f8be907ce40c491685d1005e01bc31d888d0f8e1ef43e587b30f6216042c39031043618246338257046206fc14387b7283a52d6121932aa83b11e47054c67a06211e471494bd0b7a3e2c72047b7846208cc00581c105ee012402582d704061f9423c8c6708ea1eda916c4791c692fa611f8be8a41b169435d81e297d30f9c5f48feb8cba40c423c8e4697d30f9c9fa8e3487cf08fc1f3422388ae16f411186011812010c36c82c517bb09843a98650970b15fc5bec21b0c05223601794b487cf2df47f5903108e61ec42bf802f00de1f0c41685670776439c02385d1079a229410d808f170a100c30185ff0db216cc2df83e72746315c87794bd1c5604f440f845926be223494843e78c761f0c4168c5f1c4e2f748778037183a0f9a5eec02f1c4e38dc226922c970b086c04785670776439c22b85bd0bfa1b645c2907d0ca61944217879129912e162b3826904c2507438d94b896fb40c423993150f6215fc017806f0f8620b42b383bb21ce174410d808f170a180c2ff86d90b6653445be865d274631fc71894bd0b76170472790ef027a11549af8be896fb159c3b381731c7a096412d94b90f22191c5ee89e916f92e1610d83bb29aa1ec42bf808f206211cc2b390e7008e0f342018b850f561eb42fe86ef0b760faca6b865d18fe4832a6bcc5f241b43bc9064b85808e0f34201903108e64c54a68802f00de1f1c41287bd0ba21b642f68b850cba31fca5e8e4f027a135422a90a926be3fa45f4cb0325212e162b3876702e638f412c825b29721e443228647170a27a45f454d584ae40c4239931529a13fae1dd821b04fe095c7f554d3a9521eaa7f5c02f00de1f1c3de87cb0f66159c30482310016012406a8feaa9a300bc03787cb0f66)) (q (ReplayFast.packedGroup 6 0x1f243f990e3108e047456d87e10f863e3c3e587b3206211cc62492e1023a19a4997855b1c5238ac71984d50ac2207c60f814f019e12840c5885308da0354a2e8de098931ec42bf865d005e01bc3e3883d0ab641442228e3107fa00fc301922307e21b4406a9368988b00bc03790e3108e197499b8e1325c2381a376c2f1291628a201cc097286e08fc970863b0ba20a1c017806f0f8e20943e1882d0f961ecc3d885810f9a40c41e08c45189237d4223860920a2210425392590072002c3768234a86f0a1c32e8e00a7cf1c6c3d4504b84be412a5d4c2270afe023c07080e900a2015c4c0897f0bfe180c837861d0b7e2ea4162939104c209e29d6c219048600bc1e68ad717d2043ca624aa7812e086455353598262422a907c6cd0d921802901c3b3050142b6144828d03b5426e1d99156a09709841624f99a0964c025dfc27b177e0772553c23f154d34d6121829d0292519a638c1bf26552246047889098db3e7436f86b30a212f1e8429247241e50da448c1df111b0a24a5740d780da2fd481787c70afe11cc3de888c812f480c06b80971c71035e04b80d7047e222c68a488d84864ca206bc0d7012e08fc017806f21c6211c3e487f30f863e3c3e587b30cba222c446903108e60a1c03583cd01160bcc334932f1cae392c9f38c6f18e638b43a884590caa10cc20f842f0c2e538c1218e0f023a22445e38adb1c86158462ad0ad29912b6e2aa870d28052246707806b1bd20c2442982f5029e2a0440f942285e7222c1438dfc81af025c11f802f0f6215fc445828704ae01bc3e387bd0f961ecc6368c711bfa1824119823100160704822804903fe035c5f4889105e6383a56bc29d17d24cac01181c71fa202da562c3b306d50e5e5f49247090212242ca82ff0d2d062608e80db276e42fc0c48033006a0b441cb8f98955f133c3e84aa7a95a2fa2429c11705ed192669a84c085ef0bd497b800d01ed0aae3ce91ca81b30ecc13c4097955e343c5578aa700d60a1c0458287005e37dc11f806f0f8e1ef404b90f51c4d025e143802f047e01bc3e487e10f8e1ef43e587b30f861ec42c085870afe40c4304821b18c6318462f8c5d1bee17441e08ac515b609ec13f8243072a0ee41d5909b1c122c3c71e811d26b2096c12c8fc301762244005933b2782378c17882f7012e19243d784c508c60434429814f055603640c44ac58436539a557c287158a2a9c035808b005e0f34683821b047e19743d8806f1a3215fc871884704fe19a49978d1b1a26426c5574ac5954e01ac143808b0ba200bc1e6823f0cba01bc871888d108e2b146fa8e3104364cbc3348e2b1c662abe3a88403152a2abc56b81e70ff12b16017823f00de1f243f087b10afe1974143821b158a09ec13f8243072a426c7008c551c25426e2de86510f3217f2562c23f043600bc03787c90fc20a1c562827b04fe090c1ca86691c2a315608e855b21352b163348e02954f2a9c5628d0e95d30354a184ac584ae08fc574433d8e0e0e6c19e4aa7954e01ac143808b18aa0a1c6838d0d088e19a468d8ac518b3156c8284c55954e095c14385d1005e08fc32e87b100de15fc3e587c7111a1ecc3de8df518b2315410d860924da08cc00581c10092035c5f4889105e6381a553caa71a1e2a9c9d6825700d60a1c0458adb95b62ba6143802f00de1f1c3de87cb0f6652ac6fb4adb847209048ab83b31c112a9e9d6806b050e022c5538287005e341c60d8c1904362b1432e87b100de34642bf90e304c2097c2de88470bfa1b6422b932f058a4eec6894ac5847209048ab83b31a112a9e035828701164eb410d82570ece1744017823f0cba1ec4037857f0f961f1c3d987bd29a216f42fe860924da08cc00581c10092411416b82030fca21cc36a8aa70c3a099c5748ac50f3a0db44f4818715b553463d8857f206211e45f494d118cd4eb69d68d0f043608fca73c287005e37dc71f87b100de157406d857f0f922fa43f08e09073604740c753ada75a095c143823f0cd200bc03787c70f7a1f2c3d994ab1c05539610c940ca8c319ec34286cb28c1538e2058aa29cff048c08b8e7ea8df1974a3754df8e060d929f1c24327c553662de8b411812193c7fa849f0d1a1d82a69c24304f151be32c865b1e9d511e10d808920b10fd601f83f4a7cf534c71e53bb961e126c1fb51e78432433c19dc08923cd0a1e143833b269b19943338e3e86770cec1438e570cd238e2866d07b214d3fa60728219219a429a728c6cb0ca1320e26384f2867708fc19d43e7853a226219dc5d1005e0f9c10d833b0cba0a1c04493ad00de22343e38825206211cc3d8857f297a44fc3348c831c9238cc72885bd298617f48218fe886770a1c04493ad005e01bc3e388250f7a1f2c3d987b10afe38fc304913f1c6a2fa47048707067603540cb8049210a002c9a68de2a75b343c3348d1aa60f4214740526585120a2c1b1489991324caa916c13d220940ee08b903aa2030394880503b80e61f2c409919d05ea095c93283389fd74b3432a4c838cba397219dc02f07a251bc239829122660cec6f1488f85362c3a1f3c23f07cd213e83d92a687cf213c11380e500ba00ec01e801720b20a1c01791ef07ce04f4059847307a220ac3e68073111e38243348e14911f039409e80b10512045c641888f0cd2378a447c0e5027a02c414d84db111e) (q (ReplayFast.packedGroup 6 0x86c27f4533885e144227fc02f00de1f1c41283d30afe04f495b93bf297a1f2c3d9903108e62bcc073853309fe14dc0cd8563036641448428e0d1bce423c13f44ff811e10f427f4af3827a40c423984948ab3112c7274533811e04f495b843d01ce06c427fd40b2236142c7ce8431085e13542fe8c6b0b7646fa27ec0e5219906260c480d70072394c71d80390ab2089c63d8c77005e31642998dff0486022419d94471c2200c483d8e2f0f6e391458c91130ac613f427f850115e52c66044922c95e73eac7c68e4c8ab3112c2238e5925c238ba0c4c0391ca600e468b821b01ae00bc71d806f0f8e20941e9857f17d23844017806f0f921f843e388250f7a40c463a8c79227e52f47228e4d0ab237fc06d8d7b023a42fc2ad8189006a063c168820306e22bcc3f245599c2201bc3e387bd0f96204c2398173027a158ca6190c70e0637ac7f18117233a0bd459e8b190672079c2ac836f13d140ee3c28bd69cd311e47224b19a9822c6262acdeb218e3932624c8472669035e11d80d68a67089c6ff8c7718f614ca5dfcc0d18892ea65f48b85821e4de256dcfc506d52a9e0888e8893ff049c058490d9d860464734488ba4824b1a3d8d24124d618c22a1c34b016d0f961fe83f0872f039490240d781ae08e401783e5072e38e47078c6f18e6086414e8be926564b642bf8023277a2fd4725810f0222047c14c80b11bd2390c070908502ce0b121cbc03907820e5c708939b1c16047c2a14397844e0e5c344c5a117d10e5e1138039072e2fd42bf8be8872f31ec63b810f0222047c6f58e45072e4fc21f2c0d704720f946fe8e0f01120a747f443e58472089c1f28df1189e3134299c08901ca017483d828087cb00e411c822717d24cac2d08019067637fa06bc3e501ae383a1ccd4311fce14ca06bc3e5073208e401c802f0782345472980d7053a044408f8de91c8650c484287371f8a03fa2c0d3d128050f96035839902e6022c11c803907ca382410d81731a1238442d08bcd257209eca1281dd07020ef40e282630e561e548da8e0b20e64a646cf43e5847200bc10d8be90afe0f4c41587cd0b420a740ed801f0032008c9f2806b02e6022c01c8d1718f634cc8358e45021e04445cb828104f602c46f583a71fce07ca1ccc3991c1e0e646f883e51c1113a627487ae87cb0f041f2810f027a150ea0e902e88db1c6434b43e5843608e401c8e110b4246542368e0b283a0f92236c2390b42077400f8c4f215a471495b8e130cc638521f2c02f07820f448178825023221246ee937117090e661cc83e51bf9118e2bf93fa87cb0f9414e8239007204eca0d83b106c6499472986f51a2a31cc9fd929d050209f404a820b13fd0f9614e8239007201ac045813b28360ec41b186f524ca394c39b806b011634546398e4327f64a742bf809517ea02c405b8119032e119c8458de887330a7411c821b03c616841cc821b007247bc6ff4399853a086c0f185a103b6071401190ad007201ac045813b07620d8c0588c7b121a2c0a179c6890919025e72386631c9100e611f8039154e00bc17980971c12047403987c7104a0f4c2c28e38812f0bcc11f8039111600bc03790e3108e025c99b8e2c812f1ec4017806f0f921fcc87188470afe00e4445865d0732047456d8669265e1f2c3d98e55012e08649ce803918e6392c72b8e430ea213542b0854304b6126c12b904b24da0a6ca1e4399911600e45538e0e867b0184914806485e708fc01c82f284b7115c3a8852b0caa125c219841f18a90966856827b05020e047e1933e807311b401c823f154e382412d8097044e0e6412c802f047e11b455380391c12047403987c7104a0f4c2bf808f273a0f4423985810f8620ec41687cb10261ecc970863b0ba2318462e8e27177e118c6f18069012604cc842924709b602dc0a78291039a0f941c4886d05360cf471b910b28be158471f4463805e047403987c31f1e1f2c3d982f728f640ec0a78e370e0e207c71f4399847e11b455380391c120e6412dc02f023a01cc3e3882504b50e66017823f08da2a9c01c8e09023a01cc3e3882507a211cc1e9857f0f863e3c3e588130f66096404b8227073204746f182f705ea51ec0a78f931c6e06fc40f81df1c7e0a4419e4399812601a44518133210a491c0288057175224a405b838906050cde8e586df0d62077a12cc0391c7a08fc01c846d012e089c12c802f154e382408e80730f8e20941e9857f0f96196c9ce88130f66318c71f87b71c6a533c12b827f072a0eac1dc915901c23f0c0e281df052248ca12cc46d007208fc04b8aa70f6240c4704857f189238f404b8227047e1ec42bf802f00de1f1c41287c31f1e1f2c40987b3206211cc2c08587154e00e4704846d0782523c231924b26660a446308c5d04b2378c451825ba28238d212cc11d005e467412d825905ee0bd4269815107320cda925c44f005e01bc3e487e10f8620b408e903100ae17fc2d9829507c6002c99d87b72496378ca4a8e34989338f4113939d1c4e4da423c8c491c694da61fe803f24453126047802f00de1f2c32d8e3f0f863e3c3d9811d01c203a402b85ff1c4e17041628c491bc642141c4924698930bdca3d814f1c6e11543aa908c988b0b14825827f10a70e1432a446d80720a1c6fb4039847e025c1138aa7007200bc03790e3108e311499b802f00de) (ReplayFast.packedGroup 6 0xce2046c039073200bc03787c7104a0f447348039012e00bc1cc8ec31c22023403787c7104a0f4c87188470f8620b43e587b31c7640bc6ff932f1c9a135460e825b1c5d30763308e59088e19ac2e990511cb60f8c29b8c1c84b704741e3803f04b637ac62c80690126491c207802905e2410e0df8234a05f0234017839900de1f1c412821907a211cc58c408d812e00e40468ec31c2237fc1cc903100d6022c734802f00de438c4238e3b265e393498f811d0ba21f1c41287bd2062096c6f58069079a50642398d1729c604cc04990a9290202da12dc4d5005e01bc3308e590f863e3c3e587b318f631dc8ce82f504ae306c828866b0a6e096c72d4fd99a6a471a62ac89f234a21b2046c0391a2e3b0c7088c7518f20e6404b802f263e38ec03790e3108e3f647229371011a31527ecc02f00de1f1c41283d30f7a1f0c7c787cb10261ecc0b98c7518f631e463b813d1fd237ac08b919d05ea306c289866b229617843818035006601347ec83389fd304f48a44ec38732025c2e893ad00720e641218d17005e01bc81887c708e61ef441294b107a53a7694b810a9a8b19ac70a4d35842e082c1624ae995d204740918ec295d33a7408f8ef2959f0f4c1e8857f08e6519a397cad30bbe2b3a231d0c71bd50e6601c83991c8a118c6ff811f17ea15fc3978d1704322fa46a2472f80720e6472283c108c637fc08f902f08e62fd42bf93010f8e1ef411c93291a89118e01c83991c8a08e42318d170112479c7f4857f053a2fd40918e1088c700e41cc8e450472351401c80970ba20f3409d829d15ae07fc231802f07a62fd441581190f8237ac574804c873308e404b85d100720f341cc8d45029234d21ccc039073200e46a28039012e38ec11c941b0e5e3eae3358e5a9a6b086456b43999a8a025c2e88039079a0f041cc8bf5205e11cc69a4399829237fc11c81111bd60e6456b4d358afe34d27cdc3d30afe18c27c6c44708bd28a60048a2883e707cc0fb82c49aa309e4579c2b115e5353621e8631282a2e142874d45847638425bec6310c66463c140827b0c224e447bc85fc95e70abc131488b84f206d413d45759aa235142a38d4c8313008c87581a3016d035e93f80951115025e06b8189012e15d457993f51c852bce0c480d7012e15d40178e3915e6383c5be8dfd023a01bc5fa87cb0f8615fc3d98f8f01ce37a417a8c591837103420790ca96fb0f349a74af381ae0624017806f23da4efa306c2c104c515d69cd903108f238d42ba8df918b212542238e4725c238a22bad03108f200bc03787c3105a089c04480e520b201747148031088e496482844958896316204bc02f01ae025c68a8e3900de1f1c41283d30afe40c42398c7318de06241e6806b227e52f427f840b1c86392c716843d09aa115424a8dfd0116316446b844b242e395224ac4d5027a4eba23bc11f024637c2222c7092131023608c903108ee00bc03787c7104a0f4c35487bd0f863e3c3e587b3233a4ce417a800d0012023489d8235009241141bc860d0aea0b5c0f38f9a81cf10f492390850712039a176c1650589039e9df830510da184c31740dd98ae316c34b4097812e062406b802f00de40c43e587c708f21ecc3de80dd1a2238d46bd90f518b2002c714840f088a112c0738e4681bb00bc06b806f0f8e20941e9857f0f7a1f2c3d9903108fa01ac04b81730116062401c83cd087a4efc1768d0f1c12036c6bd90f501ba00c47138b7d078e38f430785bd08ae463c7c694830c5e3fd432792e70e5622dc8b142ed831210f4035809702e6022c06b83cd297a3164222844b088e0bb42018e311c56236446b860f24710bb606b809718b2112ca5e8189087a00bc03787c7104a0f4c2bf903108e601ac0b9808b092a306c60c8d131a321354579860f231e3e348fe82e305da007405a449581ae31642258445081e156c017806f03121f1c41283d30afe4efc3e487e10f7a1f2c3d980db1af642fc00581ff092a04740c78395212609fa24ace1301cf183c2de928d0461025e0c480d7007200bc035806f20621f2c3e3847d08f21ecc3de882507a615fc04b8c4b1bee37e40458d07188e52f427f843d277e37ec6fa8df109aa115406e80e71c02183c90c92170c5e3f8c9c588ce81cf4cec9e094971bb5025e01780d700de1f1c41283d30afe1ef43e587b3206211e423e8473031200e41e680971a1e38d421e93bf01ce382406e8b7d1c7a183c8c78f8d080612527c6c5bd08ae194c13285fc81bb002c024804b01ba4b0a5bed33b299a4f0204bc02f00de1f1c41283d30afe40c423c83cd012e100c24a8d111c5213fe22392b0892b11cc5be80e7827a4adc21e849501ce410c95a8c6c812f52f4017806f0f8e1ef4818847909fe34446328c691c82025c0ff8225009a2bcc25a8e470896414204bc4ff206211e4a5e8e41218e379422a8c6918ca3444017806f0f8e20941e9857f21c6211c3de84731f1a025c8398495027650745798e470896117c25a931d00164cea579c4550c1e16f45798ff52775025e2fe8fab0b7a159404b5073805e40c423982e30db202e404b813b0c1e16f4a0e865304ae46727d5c5fd29c2180a7c6d0c71bca11546348c651a2200bc03787c7104a0f4c2bf87bd2062035407380df263a002c5798e47012e2e6499d941c9733092c5cc4af38c1e16f4825865289ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4d425c7c43d171d45460fa857b8af6172a89ac0710f961f2443e87f3225b44d431245438292024c2a192469633121c58c4801a25a039419d821922a11f6e09c808322a9049614981250fb6200298ec5e524d14c5e17386b124af1e8c36f511d83664cfc1c08eb300ae09ea59cc78128ad2cde363857328c52cd69e38654964b024c892806905e61a547dd910b164a02b407082c5042207140ef80290d7a4272592c0931f7647dca18848d08ce4472179c67b05e51a5634a868309192c865908b2516722cd41888b3696730c8c18b8b38a197432c92b8be30ef2304292bc7770f1e2fb2865c78b0f121dc45f350358c2215f26a2c4d5183e40d440f4ca3a44e018a63bc43d0e564b3a62bc11900d931462238d9e80ff021c03f4c4d8d661b7a3fac7d90fea432a60cc0dd19512e161c2837f0e0127fe1fd94da81e70374037828718a2306410d9256800f438c887800701e50a36404813905190d8e144828f01ca27fa037c06f18ae3142146c6830d2a0a24147848d016d01be63b806f051a0a2412381e080df31dc0378b85262d01be63b824701ba31dc1b18c4d077616842bf9317005e0f4c41587cd00de08ec6a28ca2989b037463b83630afe4c5c145828917ea2c9462653198ba2025a1b1c28b05120ec41258362a14b1164852531781ba27e4612514d848e086c2d081e2a28304b498f511f8c1e10f49654c6f8d061a54144828f01ca02c48a6813d09192b9e21d92ac95372b9c2ed8a9a953317642f28a98969b10e45a64c6b80e215342614c5798ae31da5a6c59f16992da630793c48a2700bc5fa806f021e144a5a1c47921a52bee21c859f0c5d013e02792aa95df103497c417d84a231aa0bcc14520bd05d60bc817d02ea2d0a0bccafb02f22bba434c487275d037662380dd10d231bc5b48c2498df21a463b808d18a2199c637822724ad41be03393ac90d331dc4348c250cce31bc63fc24527f530663338c6e90d3306401c8c5120de00c498c866718de21a432e8c7ea0df00ac88f4b69848a4fc2347c0851011037662380dd0d1e30945b48c41011604446208c1920d6438c42387c90fc21f1c3de87c31f1e1f2c3d9855b217e036c83781ff031e08e48a0506f88be112c60d8c7f05ea183c9e28c4c98cb05249e84c57848e31aa5b4c11101de31942aa84cb16d211cc98b814d0496315c2aa811105160a2469987c90fc21fcca10870306ca0e540c780d522992da627a8b6910be08e43e68d3318af4fc460c468f81ba1a3c6234c41848e4fc2347c28b0d1e491c620468f8d1e30646208c65184a01a49d68c57088e4aac42390e326ba08e49f84c6b851a0a242d681e08d1f31ac123868e98d731446208c65184a0f1421c8d9f0896112463f921318d51a3e146828918ca309408f93f517e90376623824d24be500c60c80dd237a319206eca5d0aaa00b42208067021e04bc62084cb25f211cc0a2914d189a035483780dd108e21243e987bd2672002498e40dd8aaa1a4c34786830d2a4f3c22f80dd089647f463f506f885641bc018915d0afe4902a01cc512806112c9058c7ea807497c126905f021e04bc6209403028e3192a01c2ad056e155495584cb108e215c27a847301da45329fdc21b21594fe6257845ea4af0a341449256a7eb15fc0f053f1843242b29f3c70309ed4f4639b9400a78310f48fe4e658ab6413231fc02b0c7e04440048e64a09b413483553af828e4c5a9d6c3c7007e41ba9c5c6ad26530b24187900110dd095612a8a5ca63f136c9ff52e7805e08ec039933b0f860034963cf8f26714b0e05982e1016d4ade21e927f0e6218c295ac2430e6e2f325dbc2f1037e2eda873c49b092e16ec2e090e6a2cf15fc8b38508a5631544854529988e60f7217fc09305fe513a854c12121514a5e2d78b08a3bb133c31f845100da003c8ee528d875a1b7a873cfc30ac2439c34b874f27cd49de121943ea25713542478525225612f2932d1930a21496635f86969e9b3d1c29f8f4ca38b169c8e2524b8292144291cc6611a8d48ce32e8cfea45b15fca204e6d8b4218440ee81c50b9e39b2585cb0b268203ea914c1111ce9485e121821b053a485a90cc4250a21439601590e5221d485e05b802326550126015829d006e43e402481ff01aa2262902c21b0b4e2fa28f6d1031fca169c204468984361a228f3c23b00e5471621b8f84a37f091c2d686309aa719743308d52a137090c84d51a58812473a8cec72b281540be21e902ea30315fca0551638e5618c28a4c2f1021945061ca8280a277024ca274feda4ee3fb212dc70704b543368c090c2a1570b6410150a98e1a13ea84cd25110aa4b6a849c2f129bd3cee05681e29da304bc8aa4e7da1c6211c99b4c498cba30ae3308f3a9453444442248658cc2197476848638cc239f231ec63d07c5128e06384a28a43438c62440f98926055429084cf0226218c43287d3106228a407c4c29985630a4162508f9b3a044c6c64aa7823e2a9a80cc68120313e6e01788231f3541ce9b2852aa08b092c9014f999f324f3a817c737298d1cd639187349ffb15549fc4f438aae3d0a779c6851ff93b0e09d8e71853a0d8a23bc4771bf204747054e69890202540594acf853a2b3a62cc43d215503ee7ea81dc81ef03dc07d800d082a08d260ec39b0aba06321ccc399022e048c74443999ce20464779425b8736) (ReplayFast.packedGroup 6 0x42dc20c841f17fe305436686fd188a173260ac57f13452ffe1fd80ec97fb015c7be4b8196fe2ddc2bf85d1170207344d18b15270e014c1f68404962b15fc2ef8b14970315fc0ee81c50eda2e0499f82bd04b12e0e11e8d94970315fc1448fc30d9a268a5bfc57f26191db65bb857f07522dfc20d89a30d9a1bf4446432195d62e045608add15da0c843b68e14970314bc5888b2f167e0c7c7064b7f8afe4c3405690b70ba22de25bbc57f015a007c21080a916ee077485b8275048e4c344d186cd015210cc21884210852174405682e105120a845bc89890a1614443d0933f0e760ae43458c450b912de6072840a96ef24e42f1891896a32ffc2ec8bfc8baf2d842eb8b1e820b3a7408246fd83ea1bf258ac96f0bc2296a4d1cb7f17062e0460a49a185c20a241e38b0f270d22ae0468e1e8dfb07ec9c3410186fe0b8414480a9162a0c14342810122163f12278c70d11550cd66e3808d1e1d07be32e8f5c8207040c0f785db17f907be5bb81038ba617845bc4101a0e6401c170837f060a3bcc5a880a9162a3f740808a5505121a1469a86fd0d16227c436810303de02b49c381fd0846106c288865528360b8420d8423051234d499f80ad0caa171c9c99199134207742f4816f0f4a14542928ce929b60cd434d89a30952282a19aca2f14e226444d684f10c8e0cd477a49a18f4a0a2469a81d902de14542928ce929b626845178a7114b626b427886470c3a3d824d0c69b134612a44b18a3529be26824d1ca4113462594a6fc2d90e8d466669a85ed0bce03b40ee8275067941ce170837f060a3bcc5a886fd113e21b40548b1502064cfc0f79007015a09bc13381f7270e05bc211841b0c6a41cc3d1852519d24664a6dca33147e12a4536519991de46644c283350c4238428ccc4a911c133a6498892d095224ea650ccd9187633a46468ca49927014413d4c8d84821c345984c2d84821c3489a4b5596aa30b461c8121185d2d565aa8ca1023a324a5aac11f024632325a8c199034a2c561bf8b1521163f7258ac42508564662588cb11162a2d4428e8b5a962b146c28c8b5496232c4c58885171629506e2e885c68e870fac25041ef838a1d0a0f6c2e105120b140f781ed270d45bea0d916ea69311e49a49302a843155408f8aee8a9f153c3829420a9a3199c708546b89aa0f1421f8067028e3f9424394370a1651ac2b092e921fd466620e9198a99f08fc82754cd812e3672a63c6db1f5a1abc31748ab9c12199c45554c588020192455cee1007236723a3c6470ee20dec36188ab0e8d1bde37b875c95df11e457792f2972310f426a872b171e143c2398b90a4a30f0492854c38cba34daa60c5670e561432950c55525424aaa954c755071a14c2930c41f255116761738c6c8b23498444a446d88da47a4392859d0c6111b631986350b3a164423642f78fa61fc417b50eda1da4bda07cc44d01f152f61e394b1878a101a945c2f51ced494e24593caa25b1494929487990ae21e48964bc588f22f1427d46918d2219fc2464b818bb62e025bfc5e50bb2177c5bf45ef8bde409a337c6430cdd49ee31d8f78a45f191c337c3e90cde221644288b29d27385417a8e9284ab051412a51999fba0c1404984e5248542f6265870d25f53f5e1e2927b245d32763fa885e97431384777924502ce4c7c9454b91821e40da5c4c11521792ce621291c288d300dc64e432f88d2119c085432986522ce419a832f17812ce61948ba106662e22194c329065a0c945c8481d8f0a0c541ce881d13491c5e2f18b388e2b1c543388716874b1b1c16881e91fad0b7e14482df05890e862f4919885470e9415183a0976b0cc418f8bb4a95f0e7480b926897770c441958323177545be01f83fb22de01847f093b107e944f621c913ca95b0fec01f80628ee71dd43b951f3887a47caa2ac3c328a9510e0b994429d9f15547674b9784862e5a939c12f24e54b7e2b192dea06b166481a52638126498a91ec4dd2479221e0b18886a89300eca2453558d66504a924c2471799104616c8410974b033c5d240cb81964922668c06f19a1499e0a49354a48701a492151c3878a470a81dc42f24cd2fee81d8bfaa957024c9318b24a93f169c11083dd03c602b40315495848a46f2a47c74d0c9d522e01584ff20d54b7e26a92dea8bb021ca2e5483889a00dc9d0c54127414596032916503a602c2a3dc3c3291d4e9e3ad83a90725457e1fd803f0442169c03193a707ba10648af5467825e01e242dc3d310b613daa31c02b09fd40d60e385c3206916062bf90e3108e1f243f98555023e1602a2fc72b282a47ca111c3f90445517609c9172993b111c64e545784a618ca86fc64f1fea437aa27cfad23c242da8c9cc0923252e96292919297472e8c5d384a91749510662680b4a87f039409d81b6a87b472c05851858032018260bc78b182d2fae3b887790ed62faa60bc785182d1dce3b4877317c90f56017918507a929362438a4c85ff139417f53a1a93e117a2a1c543274147ce39591f2a86f4f2c82f862b0a215076a0a850ea5db508c976539589c201a41e39394a1431354850541b88aa502e01f83f327620182a01c7f510814bf60af92fca25f1594897527d89ba137c21784590ea24b3c319864f0e4a49f29fdc3c7078a100446c53f58e5a4b3a9f8c1490a1d4f4608c906aa75f112c981531f826a)) (q (ReplayFast.packedGroup 6 0x390c1d4826700a202b407284d708060764107889089af076485b4433886210840348067021e014416f8101015a10cc288899312d206cc5128ef11b32025c072919b1dbd10ce17080ad00a210cc218842100d2019c26b876d0f42016c88e44d7821e142c4b483bb0e7e397c9c98b7880a30b7c08080ad00a210a400a806700d2108421884330152135c0d7827704ea09bc26c898916c21444285920f0d764f343d08b4b267e1cec15c83850d1a19544cb90e907e23dcc28a85330c021a7c4ce94df12bd18064e989830ee20c7470a453393c226ac115898e89b30144054892689af235c02844a3a99a3b8219eca5903322a6219ac41f0a650c86404827523790416109860280a30a840568289013e01440d983a9035e0eec08286cf26ca34d444681c514aa4e1c8b481f70d1a09ec12383210e7652e2082c2e100a206bc1dd91cb020a02a48b981b301ca06641d4809f05be04040568289066a091c19e94b918b21c7c26b9241253a30ec652823b17450cf672f8247020a29648b9833d038a506410581dd246a07dc13d433d873e22347798ced19b2322c61d873d02322d1a19ac051035e0eec8e58105020202a40cc8a5922e60ea404f82df067a1cfc190826704d60cd44468cd9191630ec08c8ca0866b07140fb81dd296e128c91a432180a20eec39f81af2396041408080a9033229640d983a905be02b419a84d90d9a223437e8321084610b432a4335a2e60a243658d3504f607641ee88ab066a35fc6ce811b166913660828651064345cc144832109b234d413d81d907ba22aa26ccced19d6198c667433d85c201440d783bb2396041408080a9033229648b981b301ca0ea416f80ad072a0a4414494b922061cec342868b09b23bcc3778d350b62142c0e2841b03ba345437e823904ce1944190809700563b8459d928b10210c866e7946f1ba10146170805101d9041610d86030c020764554827a80a304140809247013e02a416f80ad252a2a640288b61064209d4541432185be0404082924701524a54056809f153201445b08ae32206086419e832087eb0fd41f884571fa90cf610c809f015216c45938687296e09ec0fb825880a30b845b38219013e0a24907833d0c0618042ca8aa921de09ec02892350846106c84e93650a1614443d086ef16ef14d42b74b678dbe4e443d1850c867b0864907828904ea076419e860307561b7a571c2e10202041492380a905be47fc076939b15c62d865b0908f1afd2d865b08e6f023a399a5b0c11702223a6a59dce771dc2045c6d34b338d921b2c3d24ae3848e027c054821915c62c9c13d8f95070207dc99f8c7704c52c9e028892924692b8e10c824706434e248c2826f16762ccc1158b26820b027c05482df020202b40828657267e0e141c08b7724124a548e58ae316ce0c84123827b00a215c45a58929246a18c492091950e7a14c43468f731622392a5a5c5a10c050c8608080a9267e4a5457191cb16ee0e1416f832116c22d2a5b3c3c507ba0764649923496972d2c78f81d90c052d8639f8b6086431cfc08080a9267e4a5457191cb16ee0e1416f832116c315c45a343218e7e472c94a8e15064208e40ec86031ebe1edc6e94b4b8e7e2d2c5b087078e0e3b9c70847078e121c1c7884b6196c61dc45b34b4b8e7e385478a8f23191a36b25a3cb470f061dac5ad4b4796c61e245ac4b35968e2d2c2758b4893cb279474d8e6f022a3bc24f2c9e51cce046c760410585c2041410c80ec820b0b7c082920f18e5041608282891f8607141d580a924120cf40288929270d2b0680990aa820b0b841d5809f015204042e480ed010a04124f2c12102263a1a2e4d17302090b7e2e8937505bd15de4c4892689470f142d8432196962cec18f8b26820b04144b442df93ca0b7c0d7832104de128c150857705c22ee22bbc0a90ba202b49868b6116f615dc2d883c507b21bf420c841f073e19542e449e58542128c16f83210ba20b8456089e5261a440c80449e585be09d48de89e4958306bc56044a385be06bc19082e109462b065dc8b7a89470c8416f8275166a10f45c3859901520a8404f826f035e174405682890d9a43bc288872b267e0ae42518ac10b912e1e2e889a303ba463c7ea4b3585be06bc19082e101522ac49868b61166a2dea5b0c98926f52cd62cc82a1013e09bc2e880ad0512128c5608a550b912b062e2860f08ae0e7c32a44a38d9a16641378275035e2c2c801860f05724cfc8528f7d09462e1c23886970e321d3459a4ab1835e2ee254dca9b0bca176458e4a9b963e176c5b04a9987062e024f2c0571ff1264e80e899313ca0c7449e4a9780a61db21cfc6cb070a223216fca99064209ec16f81d9152e0e7a54cc39f06422aa454c439f86420e7c5548a9b13452aa61c086cd03f2223254dc39f06421744170828915361b348258fae873f0404560839f15622aa25c0c10502d12b8e1c183a914b225a2558c22b15611db60d980ec873f0c8416f81cd03b20e7c52d930d13461bf49c3805307da0112190c2192412075c13b82df05c20a241d48f8915c50b7e08080ad05c20a243b6827704e208641058b8103660ea40cc81a507763e2416f8ef3293a1d845bf86cf0cf6177c2e8840b0642397c39d4b8196ee1db25bfc5d30bbe30025bbc21924111db62bf85d1015a0b841448b770eda2dfc5fe8b81078a) (q (ReplayFast.packedGroup 6 0x380c1118dfc968f01ac5a34b558c1e15ac852857096a71e449664b5185ce1b725a7c2e70f4631325a5c3bd26e60dfc0844b479be602346af4b3f871a512a59dc6a725a92cd63599398960303445804b27818a01423ffc8610ffd18f637b901f0c69001600280728a3f089c82c4415816602d414e814c8453124c20a840f0a8208a4433851e8453124c20788330c79085610a803d007608a210ac05f00c208547c8428d889635c2079c69313c232a414680f318612c761dd912e96231c0c5e44ae380de32a2558c14f18392aa6281848c954f140424646938d262a660378c5e8d27186454c89e10d261a0c1228c7f0b62509a54cca99007230da54cc0dd050e309406e828d810e0a32512ca2513c231ba146c9e105192a5e3868bc4950f131c29d8bc8950b15345e44a598ea2428a512c0dd18bd27962ec8a1693c327840798c5e93c3317c06e8ae71849274e1ff910093574c0408f87c717ea40dc3de857f08e652224d0cbeb182e2fba4cec6e116f5265e097905e932701bc65f48038fda2274401498f85120a3c7d2437987f22d0420f861707b23e142329118817b0de405e8804931316a47eb49838aa6155c751493d8e024272495c4e12275246619a9366902320446d2490d870a1d82455caa712192246366808f13463362446d13b05fe4702442c38302d1014614e8050886310842188510841b08341cc476da0161db46bf811f1ccd1db63b6900a902348a4752476d822a04646c647438aaa3d4a37ec4b311dd1a1e49389290051175e34385d716bd1a1e3438b1b0baa2c72343c5dd0bc62d7232bc64725c903b630e88850cd9015602a80ec8b934db4458450d8bca200a272cb7f16a1135e220862e873f106490c433d8a8241b2190c1c70d2d0b8619082e11d4a044c73a43219dbe39ac08a8e9485c3048408d8e6085bf347c67c81171a61096620c841d0a6107de6be8e0c83db385470685471c1107361c081f711190666021845728fd040678f80971ba5014e71280971ae501460cc80a900a6472c0288101064101460288bfd015206640568a8482030664054810100a212cc0e68101033202a47be8a88839b015c544410180a6472c17080ad033202a415084e500a206cc3b68a9700ae016c45d81cd270d014e17080ad033202a415084e5013e014416f83bb01da011c02b805b00a60cf40f681010f4207340148919127a0b6420890130411073605681cd038a09643678a86820307b417080ad033202a415084e500a20eec07680530202027c54c805b05be0a242869387246a07141cf8fc30d9e527458884d68a1b24ac259893283db014417083bb01da016c029833d015a066405482a109ca07b4286433d85121b249ba85f31f8617b40e2833d0731143617082a109ca0a245a7893916ae4e1c25381c516a61b3c7e141ed80a20b841dd80ed00a6016c02b83ab013e02a40cc82df02021e8c3d08939167e2d8c9c39235039a2cbc0f6831f011e3292272c92d26ca24c425484a71276495c49a44d98436101226bc08f19c10cf613381fc8643014419081af15150c8617080ed00ae2a2a160cd6d041f025c70f4199867a0b040cc810f05be083c03c81af06422792107c2c10332083c02882df16c20ea40d7809f01ca52f40f68ca51916045c61d41ed85c222340f694cb04f50e660e281dc8583086c087805102020b8426b86bf03a217cc2d085a709ca0af434286cb0b9213643a087a50cae4cfc52c81af22e60b0428682870731143664c812319550b0616082bd187230a408d8c2e89b30b8410d84d703a21afc27285c90d0a027c2d0820f021e0144056850d0e760eec34384d924691a1e20d842b0a15172615e820f021e014405682e103661db454b933f252a4e1c3d08b55083610ac28844e58436135c35f859503a20664107810f00a202b414484e521de172413d8381111a07dc9c3841b213a142c288871b223917261708ab100a11396170821b09ae169c0e8805115621392299c1151bb9139604f8199041e043c028810104f60e044d085c901ca100a26bc1990512023c26b85fd03ba472c0e28fc289af06640288aa917fa09ea0ccc10f00a202b413a827109ae06cc1d481d922e606642868fe516f203949c8808f08065374446419983b2040416f805109ae0ea40cc83bb09ca09c410780e5239614cc3a18687023630e437e8dc68d0f0b846bf868718511d0e02882df185e367437ec88d0d0f17f437e85c10c030f14201453389ae04040cc84e50a66048c08c8ddc8a67135c080819909ca382c08b8de489cb043c52c44d789ae106c107805105c207349c384d980a603b226bc275021e02b426b833d1f9225a4288842b09ae083c0878051015a0b842868a97039a4e1a19ec10f0202027c19e44d7821e040435d8247013e135c923810b09ca1d0226bc10f04ea45cc0e684d7048e076435d8271041e0b7c056828916c225a4047850b24c210ac37990ef0e7615f437e8fc289af083c02882e1152e1e849c38657267e10ce211842b26ca0e145bb420f821e014416f8101015a0074214806700d21084218843303a6083c0d98a9913122d8428886bb279a1e840ec8247267e15bc2fe873b070a14d43468742841f10cc218842100d2019c08780ad0a1625a41dd820f048e460a107c06900ce10c421080ad021e142c4b4843303a6007c00a82df144a) (ReplayFast.packedGroup 6 0xbc8b88eb5199a332c642842d08360f2c0108423197e32a48708e151e6604746978bf50b023cb266ac42d08364e4a65fcc85197d01f61e38e33190a371c1e283c725fe486c03e8cd719aa025c85e85d1080248da03ed21b22e24bfc1e283c7012e17442009309143a01f4223802f266e156c423884520aa208c41684a907a617541f1530b943a12b4506530980363ec47e08062a6030f241e388ef097212b445c916911c14bfe6e38d72990b371c6428d72a4971cd49254c85a4363214125808ca5cb17642ed896ea5ab07c42e7528391d6190c47a4c85878e38cc96a8e15078a38946e392831ae645c406e842d07960084211811d1f3202345fa8e49190a4fda96acdc71b860f1478582470119371e6e38e3ea32326dc18d89cca1b725ac2f28a5a9b8f0f147128dc7049a497c1e392831c66346c01690db104a21249e791bd1c91436e6e3824d085a106c8c84dc79b8e385420d92c925060f1c96a8e490aaa043c72d8e3321b64f3c09788471bde215c98452d588364b160a392c892fb25f41888315132925f64be831f14094a2e945897d062e26da945c311061e25da941d1711c05495e5008901096227ca914c8cd061e2342904c42d084648228b8d22922e2021c6b940bd83ce02f43f28202a46f26046bfc23b1afe3852914d21b00d645c420d83c5078e022414380f31a3638fc0298e33190a396c33091d1048e397411d92cf1952385290dc3c51c49486608086611cb935fe216841b049635fa8f3c3c5078e011c8f35209981a33ba8b8d17124030f141e391e7880623628b8d3fb003603948b851df878e0f1420051d3878a50628e0ca05138e0c3c4f3519b9422129c25a9199941a4d9448251858f9a479a8c1c4af095a244a89dca27145e44be1e483c7097212b448391691445447635b85b08dfb1bf44715113a1e628f42558912a1e712a425b8908a1d31dac50250d9810a519a866c0e1230d42f66e1808d1e150f9601f83e4a14701a426d93c0a11f158c8895089851e486a07cc54501f141ce28480af0a1d226614e825102762262836c5a11ad941660908444900f201c423428f851e026c94e501d893e4e5425050179de6400c327500b8d9a1b245bd4bb1a19a0f4a5d7c79f16a12eae26e929c9683137c94e4a9596822a522e6c5cd175e1dc45d54b418bca2b4a2e6c7770f122ec22aec6d30aba2fe22bcc5cb0b9a15e43ad84590ca924de12385b090c300fc0fd85ca8dab0fe45a042a78ae621dc41c82a70da9188e37786af0f221cea2f1c50722f513ae3c184ea8b17188c35185e311ce226c44a886110a2162c33a8936a013405c0cb50079b2608fc76c4c8f81e61a4c4f08c8e9ff31bd43a04fd7a1ae008c8924d83847e360a7e9d45304112dc616c82cf16e13e961728381167e0b1406385349f2b1e8c9cc47ff85261ffc7ba42838ff60a0a275c4eb0e293e263c2839c9efb18ac8794f738bbe05b20cbc36f07390156061819700a93d860f482069e3f2c3c1fb42cd859a4df2787c02501613bde06f80509de7193c0fc865496eb2dd42ed8bf69dcf10e41ec4ee1a2a2172c1e580289d3b183c327458f8902122486c458d8b1a19cc2c74e9b8e5a0a74128930a91433f947e983df1141246639b891897fb3f945ff913092334d9c5fe891886431c843998e5f0b5a120c1908a029d0f3eb48f0932c876b0ed48974e77a1c6211c5c94e758d9e1b341f74e61850e38422bec57d00320fca6becc1118261e045f34c4785660abc0b746278c4e18a421a4b478e6e24622a1c437090e150a26cc66b012d01f603e8247048a2d1c6af407d89b215fc1e28df3078e37d403e8d5f005e0f4c41587c11afa341c01b91d30afe0f146f9807d1abe00bc1e9882b0f9a208441683c71bea106c1e580270792312c62381db0d7e1a5c5a380972186380499187210e3e37c423b91e69afb13642bf83c51be601f46af802f07a620ac3e6842d08360f2c01383c91896311c10c81db0d7e1a5c5a386350e421c7c23b92f080fb106c03e8d7d010a341a6becd7d1bfe0f146f9841b0102043c0a291bd025e37c46fc90bd1bb535f62d08dfd1cc235f47014e618836312c6238ce1259e38043308df689b339846af8e75078a009c1e382452712260426c81dc9ceb009c11c81dd1cce37fc10d8df71cdf199c6fe4e67883610b43194e61968e3984216841b004e091c8ef81e09cc32d1c6238c4b048e106c1e4927e940709445014dc7883636760a29350968f0f145a34d99885a0f2c1e484230b4a17a4a4786969aff32a431a4d7d8cd637da674c6b90919338638c8725213932fe216841b0c6932a639087332139328626387052401324e09791fe991b04d4124905e99174ba4844485b8c6a18cc381857f10b531fe0f390aa8c9707ac32586d498df209c41287f3109248dc279480790ae201c96284f6988b13840834c39805a00dc02585db274530de29d84c71ded08561138089221a0852618c13309b64214931816e985f00fc1fe80629853136c612c09324d530561118e1497ff02545ff4c01892e0fda5ffc149053a120405b4bfd885e48549264b918ac22e42021c0430b8a0fca5f7c70d227e11e497f4bb98afe46aa5d1c54d209d2e1e86781e30152429a5bfc24d23792dde2d692831cbd2d9e017811909964be24c4c439205248f44c44b638e1a2f225aec6690cce)))) (q (q (ReplayFast.packedGroup 6 0x250c35786ef0e710cde0d9893b066e472c48f4337926a009414880b1036624ec05e892500fa4f343c2893e836703d405e892519aa01f43c0878d0eea24fc49a894325ba1ae449684b711f215c449a81b1117d03d605e892500fa03d43c5893a81eb02f4492807d01ea1e3c49a40f5817a249407a93cd11f21404496842b08360f241e38c6d05661284255893081eb01f4215841b004a24fc288878112762cd4a1e40bd80fa10ac20d80f5066e06b41ab8385017a06cc2b1859d259a332a0d9c0bd01ea0cdc0d6835919aa01f41e2873f0e0e24fa05ec0f5066e06b4012842b0342041c1ac83571d0a106c0da8fc9036635642e88cd5078a16045c188c911a2232c46088b904e20a1407888c319120b5c05e458181ea0cdc0d68359083606d47e48cd5078a099c771435781ea0cdc0da81b303420d6466a807d078a0f2400d8025078e160439f8563093a034c1ab842d0846303432a826b076e03cc7fb458181ea0cdc0d6802503660d6466a807d078a16043838a730ee202cc5a78a6c8b0306b420d81b5085614445a78580866f0cdc42985cd06b2335403e83c50e7e1c1c527877714e50cde07a813d066d214e07a8337035206941ac8cd500fa32fc39f850710a6292c48584b7144d214e3c488ee8b9b03d41ac8cd50c460b9c20d8337035201f421583c5189a142438388f0866f03d466a807d085a0f14211802506ae303419b828905ba3bdc05991f7213a17343778c4d197d17366ac807d19aa106c2118853078a0d5c07a821b1f9610b401383c70c9e19542e6900504ce077219bc07d19aa106c42983c506ae03d47e58359004a02c405b8337166a1ae439d86ef0b99214e21680f5004a06bc05891f70512356466a807d078a009c2118853110a1b2c84e82770dde09d41378cbf06ae07742f38652910b472c66a807d078a0d5c2e6c35919aa173403e4853810e03d22e6c423085a19541e28267170617321acc3b101e90cde03e8025016202dc0d98b35197d089601382e7066d041687f85fc81eb03d46ac8cd500fa0f141ab8841074e041417382250779041607a807d19aa0f141ab8841074e3564082822586b20d02082c07d19aa0f141ab8841084610b46068c1901ea356400d83c7077a4cfc159822510a609d4133805d0caa1bbc39d86b708060412429cd5900fa33541e28357108203d41a083a786aa3ea207accd500fa0f1407a82dd06ae210414e83bc8683086c9f240f580fa03d46aa8d59074e0d02420c42d084610ce1c08852874f009c11281da868333541e2807d06ae03d48b88423085a0d041d38dc70caa08ac1c283bd0686278c3be89e6874f09bc2c040f581ea0b9c012944086af0d5c334865b1e110d5e78386631e4103d659a82e7068210ac20d80f50a1205241de9373086503d6215834105ce0e9c07a80c3110903d6215834105ce0e9c5a5835706860d04087839501e90efe30e898a81eb035466a807d0ae20f144c183bf078e293c4ec894b130e4b4c3108eff1e0e39e4223822d01ea063c3f18840969701f41e283bd070a260c2b88a4f0ed6294a1d3c12f026204cc1de937306fe508a1a0c3a71e1e0b942158b4b004a042c1a081071ab2009c7e2822703b50e9e787807d07960f2401280b7166a0e9c244921b0efa1dac9048a70a43701f41e583c914da1dc45399209870a3fc499f824306d10e9e8be807d1e1e009405b8b3519960f144b48fbb074e0c2c6aa8368a2fb106c7e48275010145c64ca91218efa264286dc5271ffd3b8e4648b839dc608fc5c14b15962a436a152c3c500360f1ca0694188413011c201420584120a9410250e593de17cc61f50c38be6287a85ec02501693da62548a36954f1ae45534f5f8b4210b420d862e9ea312c447d4f4f8a4612727a0ca650bbe295a791c6cb0dde427259dc2c916753c5611589e29e170f141e38ed980b210122dac3c5078e329c2da8cb89dab29b41958a009d6b0f141e38edd0b6a3b926ebc0271112374e81181da9b8f26b43be89ae9aff1e245004cd599aa35661e28e1f00fa0f143358e189aab09d42c04d2f981a32e24c1c9831e06157c7524b85885a10ac1738b85077932fe65f8a4b0efa293a665c93f0efa24ea65fc7830f1229b265eca110f06287a65dc6ef190932a60798c18990b32143bc878b14e132165038771140130fe61e8a050efa280261ec78b0f0a29b25d8c78b14951606477877d11e101f6216841b07960f14010842322e2371c642807d0b0232a45d88cbb1d5e32f46d68d3f1e4618d48708f1518a23c2a5d8c07d19522ec42c0917119952ec65d8842d190a106c8be4bb180fa371c65f8d03005a374c6548dd7187e30f41e38581190a10b420d83c9084618cc31a857f253a1bbc80b8bb11bb132fe03e8ca90b0245c465f8ccb9ea2356464f8ed8997f1a4c6978ccb00fa32144c0802f0b0210b420d86330afe0f4c410882d197e430c3308d429a5f32a42c0807d190a45c4216841b079600842118f4f1daa35546768f6918a218d48708f5e99970f1c03e94b0997f48246bf4ca99952160403e9171078a32fc75790e51a7d32fe01c8ca9990a371c1e280271b5a32a42bf85852242374a654c3c51b8e36b403e8d03005a0f4c41587c1078a371c6d6858100fa340c016917121ea364a2c0cdc7078a0f1c6db8f010b0200e47a04581878e0f147808dc71b6e) (ReplayFast.packedGroup 6 0x187c52f42a5854a0aa411392008553474c10c82a5918623c415288ef08221794449903f0552479c4c542a9844a1d9c1e583c70552079c0f489bd119623ac47a8f790c764b5a152c2a524021744461801b008e01842f985ed11d223ac351861d16974acc10249bd87960f1c0f381e911963dec47549b7818650e218dc2250ece28744e889b9063605b24c5c2d9131526a63228a68931f190c4d44987864e0c544da494385a2250c40d893d130e278c4c5c2072026104249ec2d11279261e16882a903d23e2418a89de92a328044fe894b85b210440f4901a9287225c3f48411040e07a4532493d86da0c547c440ed8ba208943b383cb078e3de42f3863b142a03b41f4493b86da0c541ce493592b20c9c4ae437b86f648ba498c42f20b913f64c784fc8fff0adc3ff4769870a1da2078c53701e124b6259912e8d5b024486642938d5a0a4a492c5e518fd247e125936e91231b2444843f5807e0fd247cc32b176923ce3bc8c1691b31134a2642e9805e0f4a02ac2e900a922163498ca890eb1abc5d7404388ae010a112c7030449214e22b94d89083107493e44fd811213f23ffc2b327751e0620f903a8eeb0ffca4f475f887a517a33ec437286d17be2b08d448b3b045c9734413a2823fa21b1c6c928c10d4e0909428866f08ec99d42cb86c6104a14fcc411e5509c61e583c70bdd089603e8225197e01f43be822511de01f411283531b8e0a0c1388337085a106c13a91210c6a1884165829f1e290d4e112833704de23ba14fc3850df60c2c1a1829e8597227c708831f13c509c63be8a70844b0cdc17386c904e20a0c1e583c7044a2e141de82b505720e141bf8841213a472c4e489eb0b9e1a64358831b14423ef41654225866e0d4c7de8224859725cc5348a631392187416587fe86a70cdc1a9814522f90d4e19b83530b3a19f446c8271011519f600d806300c23e548e582750d62078a2cec27711b10d4e03e8cbd017a0cdc173807d0506214c34983850d9210b421583c908460f1c1a986e322d21b7c2f6867d121a1d7c29686530186412a1a9c33705ce3134138807d0506214c1c283bd004a16743ba835301651dd63c189bc8b3b0a4485e43378f020d6419b89b70d4e27bc8ef8fbd0be617442f6895d13f627f416581e90c3a15cc3f34337a3961e02138c35904e201f419b878313ed0cde13883590b3a140c1418a070b9a27cc19b89f109562402138c59d0eea09c411248538f06294a3bac59d23961dd22cec59d0efa01f23c6c1eb119516761ac8a0100fa1e3465f428380fa0a0c2ce478d836a23ba19fc2dd06fe0cfc1de4787896e24523b4c42d08560af41bf893c8b3b1dc43b58a6c850701f42ce87690a061e1c8e5878d138e1ab437193170506287a3c6c76b00f90a0e7de85ed05051e1e3b58a32850701f43b58a5f138e25c453382cb0c86220414188748ed31dac3bb8a4e8b3b0d64874807c86b30e5403e8359187d16067f889e686b316041ac8a1f0be6477a1acc58100fa297c3b4850314661aa450f91df1f7a17442f6897114ce0b440f4857304061f9c1ac87e48a07009459a8c4d20920d5e1e283c90a060d5a07ac1b10ae103c63bd859c817b03c405e80f5021e009405b8b3501611da63c2878f149d03c68e580bd80fa02f40788c3e853f10ac012810b21b6041a078c0f1053e02f403e82890d763c8c64243378362235214fc0f5021e02f403e8025078e02dc05893c9053e14043c589f3095a27da14fc0f5021e009405b81b38d720f141e4848c81e303d408780bd00fa009450087870366140405b807d01ea02f450087870a02335414f810f004a03c4059429f8d761bd41a5873a81e31e1c087842b08360f14012810b13c60c4c14e8e6b01e225440cd8e95259204446ca41b3878a0f246748cd500fa03d405e8a010f0e043c0128c8511e64b7207ac29f00fa1e2c19b829f036603d403e87690a0a1e1e3c78a4a8ed30cdc3b44781987e01f21b0c3cb078a425219bc361053e06cc07a8cd500fa0cdc28286230ef71e3c3bc8a52866f0a7c19b807c86c30a7c03e8361066f1e1419b4775804e374c0f047698eea01f2383c78f17610d8636481b307960f2439a82ad1f390d0625b8900853f03d4013829f06821c1c1af836103c10d061a08707817a0a7c03e8c3f0e0e472c3bd4707804e4dfa1a0c1b301ea02f466a807d0a0a27dc3bb8789140e188c500429f836603d405e8cd500fa0a7c1a085050d6e1cec4fb86ef0b3b1ddc5034341817a335403e83cb078a30fc3588706853f090c07a81b3026e02f466a807d07960f141a0859d053e1c1e87285b08b3b281403e802706ca076c8118a010ed23e1c503434187960f14993835f068106ce07a80bd19aa01f401381b30e0e281439f835f06c2076c0f086b720461672383c07d0e0602f461f807d19aa0f143838703239602f4013877b0486375c0f0477b80fa009c87289ef0bf2077a0d9c58103651dd605e8c3e8b9b0f241e38f4e8b031e1403e41b381ea02f466a807d004e06cc2c0873f06be0d840f086b70b3b32ec39c4581836630f403e41b383660cda1acc8730cb622021abc6b309190cde66a83cb078a0cdc35890c30b610cde01391cb03be3ef450f41b381ea335439f835f06c2009c35781e107960f142d885f527c903d605e8cd500fa249407a81b312760cdc3c3877b127e)) (q (ReplayFast.packedGroup 6 0x1e8c4f7879714420dcc373896105a21d9c1bd8f89102e40fc53583e9133e190c0768a1886f725842818a1f0526287411287a313de1e5c51086e706e6162c4dc85d10ece14dc085842d004e006c2118025078e0cac1968cbb13021a1c0ec8075142a17fc30e80ed0caa267c323837b1baa52ec79f458b85a21a9c19390011f11140e1498a1d004a4f343ce8503055602d2149c9610216009c36882930c0628542c58a1f0ce201f43c5877113de28840da8385074e077a338c7670f26239c51088e11126220450c458b942a1794216841b0e0608943be84110c3a18bc44e900d0ce21e6c4f787170b1624f44dc898113a20d1c44f4671944223846268a190c863d9a149c29300fa08943b88a1f14421adc3498f228527258414989ef0f421e6c50f8a210822224c81f8a6b133e09bc08542938ece258416c85e507960f243498293143e1adc3c98a2106e617c444e900d073a19d467086970e360c3435b8671137207647fc89810622274233ac42d08461b34606920f19d6190c50c4671861a1adc187832313a226043158ff88be31b0c34f8aa714150a4e1ca82d90da20f2c1e487030822289c3d38895113a1fec806893d13a21bec7f88c190d7a26e4505832705250a961e283c90d7a2aa2132c4a9096e46620f2c5d107960f1c34186b7187e31fa085c1e500fa042c15288d504ca1e2c47785d58d5e3c8c156936287470f2c1e385f084cb079403e810b11aa1de447a41e583ca042c152842d07960f2421187670f3a1e4c37e82650b66193c45a82d50cea0a2435d878d11ea4a0c1b98671073a1ff434b86e50dea0fa446888b10622225c46485d507451ff6675821b22ae07642fe478d8b664b940eb892c8ce3205c81f881b112e1bf41b988b505aa09943b386c30ce2190c1f4467583ca0a943c988f5116a09943b387fd119a19d445888970bb249a233ac6fd06e622d416a82650b66079415287930ece4a0c46885d907d249a4a57867511260c8c43988c90b6e0d3c3c647fd8dfa22d43b388cd061e21bc40d87fd270922d60f282a50f3a23ba132c1e5054a1e7413288ee8caf0a2435d869684cb22e445a88eb0cae099437e81e5054a1e4c3b388f5119a230c1b992691426226c19192290fd623241a789251195099632b86fd03ca0a943c98767085a108c48585eb0caa099446688e911920c8c7b9465783ca0a943c986fd0d9a1aec1e583c905121a5c37a877b0dca1d9c1e388c1112640fc47a865707d249ec46548c1854a1b3435d83cb07920a2434b871b0dfa0b543b383c50d861a7c7dd88dc916b07941528793116922e60f282a50f26174445ac8e111d5146e191897a8a0f1bbc357919684ff2ed40d989bc83cb042c15283cb078a0f2446a88f10d921abc283807d0f2223d444283730d2e338438e86e50dea234445f88cd04fe0a040f283a383b223a213fc21b0432474a0f2c3c9054a23c4357850700fa1b241e583c5110a1c74670879111ea042c46a86970dca0dcc37a88d1117e23341718027004a006c471851b0e9222d480688b10fd2230c13f82d10bc23dfc1d18203118222e40f28b3e8fdf0f2c1e3865707d2266c31d86431ef2270a151ce090fde0a8a45fc30f10de38243f7ce11102e19743f7480393d60c444cc477b86e60db44f547078e0e35fc4fb45078a0e2392078c0f10ef627da259c4b522764d942598f688dfb042c46a45d58d3a1754361450782161e3c46a410b8836141c7e486fd054a10b421583cb078a009c1e4801b084600944d487950f420eec1d9888511ba238c47a88bf0d72146c08586970d9a303483f8802821710ac01286f50e36042c4b449a9854a02f43498ce70d723c8c4d44ce98eee1dc45254aa7878a0f245534ce78dfa237266ac6b91e45141e15286fd078a0f2446e86b90a0e123263fc3cb079231fc58a86cd11c21adc7fd4a538ee21e2452948e187960f1c62685c68dfb0a941e580270792006c01286fd00fa335436586ef11c2238c67387890d2e1abc47748e1854a33547e688e10dfa1bbc36583cb0792339c34b86af095223ba673c6930179335637e89a980fa0a9447a8771272223ba37ec2a5004e006c01287a10f3e1bf2401d28319cd146e66a851a8bbb191c4d4420785b207a42ee8803040d335628a8517094a2382440c8730c862202665c3c507921b042464cbf8c3a28ca65eca5b1472288c25480ad145532ee216841b0c5e076431a4c89805e493a49ac93512e131fe972896d0bca29924c3c987238131b630e89708a37146c4604c4d885a008400d8423004a0f1c7798ee10c9d30fe813892c987b17644c84c1987960f241449258930f261c8c84a278d921b2c3d34a2394b6243c2588a38925b3d042fac5d30bb2296a1dfc5f5077d242e1e583c725a917c60f885f10b9512d689d890b096e12d4525490b921624b448949bd944624244de89069447288c4de84af144d288e51b84b51445305e5da8b85982e2e1451b84b91479305e4858913095a24225dac42b0792108c1e3849d0942033c29844a587920f1c06784a497630b6c1698a00975f1a9c34d89c4970b12c42578a4a937b12ac253890a9173009c00d8025117123c6013801b004a23c245cc8d511c6061c45c48f1a602238a1acc359044a2812141c225050629ca1dfc42d08360f2c1e286b103aa18d42d842a985520efc4ca42a98c42) (q (ReplayFast.packedGroup 6 0xd0e3a7902486331874487422b84560c6403e83410a4a12cc11243418be20612115c31900fa042c0128799044a09bc13a89af132a0d048e580b7068608ac4f34341868212d2292c58714d912d61c282e70f320ef2259c79b09690e76259810a86330f141e38185080214941ce810b00fa0a0c3d181850be209d418c82a30b0e18842c8c985096e23f22c3c78714650c660c283c5078e042c18c85d1012e35ba292c10b00fa12ce216841b04ea18d2252c60103090e760c2810b0baa12d403e810b004e009405a86b519760dbc13b827503b90d060858025035e06a4059427f87960f1c4969027162908161e483c7096644ec25a8a4b094e45a451e419787960f1488e40f18be6061203ec591032e0d0410280f100f908160cb8591030a042c3008057040a1cac13f4205830a16440cb834106f6042c30080590d5e0dbc9ce86570e3608121b7c3cb078a17cc2d8435d85161bd432b4341832e16441a0807d27220e721a0c10b0d2606141e283c70632108c2c8819708560dbc3cf810b068a0d040d48197030a10ac012808b00ae0d7408684a517090d7608580570f3e0d6c0d4814d0e361c9c1ae909c8683061401283410be2149436480b105d61c6c8e54525832e06142f88591182d0d763678b848683061408583c5078e17240cb859104fd081602b827e832f061401285f1154e02cc08581850c960aac0cb80750a0a0d740d5810f040a1e840e98aa70d760a242c88703085a10ac21183c703b22c541a08ce11ff2508c13486550ad62c543b385f10a6e0f141e385250806025c02386750d0636e46df8cbd08f2161c3384683851a117a33ac84710ae4fa46b443419122023c64a8ccf198e3e6461d42058c960aac0cb8591021601f413a8c84832f00940cb81850be22a9c05941978c9606142f880af032e1e843ce8341032e1e743b3864b0d7602bc282810b03560d7c08781850be216441e283c70cea3fe43a086e50802100c2b585d100b21454023877b021606ac21583c7010a0534a1180ef225a0814458880f0e9227ac40182f8840b1fa4102896f21e6258a33ac289030a042c216841b078a0f1c319857f17ea16840eb840518fe0214836464b8c9614140c285f1004a06cc05a4671920e28bc4b18bb11fa50d064f88341140119b608583c5078e100420180590bf9195e36486af2139065e0cb810a8a374a2c4e6851b1369192e0c280250be202c22c8c185078a0f1c2c88cd5056e0ab481985f126c61a542808b848c030f1c30045f1821617561e283c70b9116460c2810b078a0f1c2c885c980ae100a2c8c6cb0dde0bac85e458ba3be0612295c42b08461d3c29544eb92ce259428c894486c30d849f243e9856a1da2151c2a314d90e766748a5314e10dee38387ab00f90dbe5da852a869f180c48585fa862731b44b542eb87960f2432b42d5878a0f24a4942a38c422642138c69b05aa164436141e58d360b5480486c2832f06ac9c641878d6e3c8a0c2c19714220bac4f7878f00fa07943d487ab0d5e28841b994d70796009c1e4801b004a1a4c670871d0d2e1b9437a871b13a222fc4dc818505460c4c34380a904fd0616013801b004a06140c38687015224120f2c2eb032e28444f7878f00fa535c216841b0796009c1e4801b004a079450f87ad0d2609c430c862f077e1ac44b08ff10d2e0b444e886e5062a24ec40c88510e2213ac38a86a7141613bc4dc80af0d0d09c61758197142227bc3c7807d03ca1eb450f83cb078a0f2413883bf0d6216c44b08ff10ba2179c16889d1143224ec0f4936d103509c60f282eb032e28444f7878f00fa1eb450f83cb004e0f241e38a150c3a1a8c138896105a20d3c50c8f7b133e0dbc40e89d11fe21ad40ef434f942a25842f0857303d21f9a138c1e5143e18741758197142227bc3c7807d0f5a042c1388a190ba609b44cf89490c8a21cc441866c83cb1a4c17589ef032e28443c7807d0f222874a6b83cb07923c8c38e86bb03ca26e41a79269113a403443742eb85d6042c1378275133e26041a2822b13a10bae0858a1f05d609bc4cf8225021609d41d9898104560d3e44f89d085d7065c2158423176a14ac50682eb143228845088517021610b4211864f0c863d2c257855b120a06bc76642eb944228445da8a0d0a2e10ac211852b143e042c216841b05d623842f38a150c5e18747a484af0ab624140d78eca85d74c2c5084293976a4c2a0cbc29305d628740cb834f05aa0b6c16789ef120a26e405680511416031c2548a0c869f042c1bd8a1d14421dc403e850307960f241ca87a70be2224c44e8873201a0e7418683e913a20a2c37a834f13721aec34b82bd10d90d3e1f489d10dea0c34510842d004e006c2118025064a0c8c34389810a0a0d3c7be8655133e2854485864b14310fa618783111372074c4c0439d86e61dc41ce419785260bac50e850307d21d9c3c9879b143e27bc34d82d50d862274806810b04e609b44c0899f0656065a281c3cb078e17442ec902714310fa6085807d0f160dee13b89ee85d70bac5108797044a175450f42eb85260bac1bd8a1f0f3a3e721bdc29304e228643218703044a1dac1df87a3142a27bc30e86a306e64b5c45788431ee90a4e4b08293143a140c50f82250ece1e8c3cb89ef14420b441b9837b11c2286432185db03d2172496b437b852628742818a1f044a) (ReplayFast.packedGroup 6 0xdc405f841b085a03c403e862f03ce0d643b389d913be05fc28c8ce307490df62c5807d03ce0d6425683c9078e0adc24e83cb0dae05643d48ff101e227cc51f8965147227541b882d110390ade0f3807d06b205643d4814f0b1612b436b8a2708560f2421183c70a5a0a9e3a784a1056e42720acc10d06da162c03e81e706b212b436b85d1083610b4078862f144e1d9c1e283c9078e1e5c0c285ed0be218046688047213a0a9c372837d02b2127428a85610e921234458896313e228b43f482d11ec1056603e81e706b212b43cb858b08fa06142f685f10c02011c153837d0ba21d9c4f9896514760564484447d80fa079c1ac84ad0f2e10ac211814f091e14d41b6858b083610b4078862f030a18042f685f1008e0a9c28e8e4c854f162c2e8807d03ce0d643b38a0712e629a448b837102b307a40bd92ea821b12cc086815780fa079c1ac84ad0f2e0db420d842d01e218bc1e483c708f2055c24e85611c89055e23e847508f20db4256858b0ba203c403e81e706b21d9c51f8a3914821b1437381850e1e17b44538a3b0c860a9a086c4b308e6053c1b6858b00fa079c1ac84ad0dae106c21680f10c5e289c3b3842b07960f2401283c7030a1ea428485ed1fe2043423c8cdd19b63a2484e874f093a3d544f989651476055c0aa8159074912ce23c846108e6053c1b6858b00fa079c1ac84ad0dae106c21680f10c5e289c21184b30f2e06142f685f10c9e334484e86e5095611f447d8911122e243c2c0c64318fa2cda259c48f06da01f420d842d01e218bc2158423078e14242968f3109263d521b6c3410b0e03c403e82a90b16079c1ac84ad0dae1744513810b078a0f2421183c706da127425082b7019e42743a7908d091a0614300804704d200e40428d69096611e465f44b381e201f40f383590ece27ec48789a7129e05ec57f436d89660db407881e70c3a27ea1b6c4b300fa079c1ac858b095a1b5c07883cb079216041b9836d0c3a298c7f889dc8b0f03c403e83128b0303c425983190b1601f40f38359095a1b5c2e88a2701e21d9c21683c50792108c1e38693213a1b9430e8a39095e12ac0c28a4514560f3c2f68797091a209452b864f14c61584424866f10d6117a259c07d03ce0d642c584ad0dae17443b38a0512e2245451f84b30b0212bc25589e9149e28cc0c08357127d16061e583c906e60db42c08a72896701f44b884ad0b1607a453385ed030912b6078807d03ce0d640c287ad0f4e17c42e68a23095a18740c2807d03ce0d643d687a70b9a17c429b84b30b0e16c47c688471046444c1e845b180fa106c21680f10c5e38ea2c3c58b096603c42fe85b3030a01f40f383590f5a14dc20d842d0c5e042c1e283c7000200bc2018529010a36fa294c4471f1a4a9414a44b380fa106c21680f10c5e0f1c71744ad80fa079c1ac87a7030a1eb42e685f1096503c61e584ad0d7a0f240788ff1078a162c2e8807d03ce0d641e381850be2100c2fb85f30bd2011c3d685cd0a5216c44a1858712dd16c60f392568a5301f425940f18b1601f40f3835901e21e9a256c4ad03b212b414e83cb00fa079c1ac858b030a17cc3d383c9095a1afc7f88529085a106c31a8a2718321d3c1e3874d10d61eb42e685f10a6e15fc7048e1108be0a8c423882321e60f3a294c1e700fa25f44e689e7065625ea292c38b051610b4013801b0846009432981fd1fe61d92256c025030a0fa62f880b4859b079c03e8986845705147074225a6e2494442241e780fa08ac11286bd03ce0b3401381e105cf09d4085422580fa08ac0f382e7044a0fa43d286cb0856106c1e283c9078e123428780ab0d2642743a7849d17090fa6173822503ce08ac03e842d0856106c1e283c90d921acc3cc83e9091a143c0a481330d2642bc84e42e783ce08ac03e8027095a29b435982e7030a253437082cd097317cc0ef44ad80fa079c52783c9078e12b451f9169097112b60f3807d095a293a25cc4b9122912d61e483c70a521272166c42b08360a0e057850f1995079e115807d07920f1c5a781850be2079c66582cd14da24542588a3f0b9a12742b08282859b08ac5a7818503ce332c273807d0d820f141e3810b0802100c02c85d1044a1e6c1668a7112de149445788b110a221dc25a86730d46296c2f48a650c8607a42db44b5844a1e6c53886e70ece0a2425a870f03b20a8a292c52502150b36115818507920f1c0f38ccb044a158424e83c50216100c02c85f1059a161e7a88964859b1a6c115818507920f1c0f38ccb044a158424e879b09ce1b04144807d078a042c2008403008e01642e885f105b2104444d88950fd6214425a85e9059a12c47b08910859b3d8451d41e780fa08ac5a78185078a0f1c085840300b217c42c38225175e1d9c3cd81e7139223fc4ac89c50dce14342588893137640fc5d287ef06fa251a0f3c07d04562d3c0c283c5078e042c2008403008e01642c382250f361744166833104de09d44ba899112aa079c4c542cd844a1d9c5d785f10b6229c448986e7059a1ed445487110e26187427382d514b516c61128767078a0f1c20085d102d9161e1e283c70216100420180590ba217c45a783c914da24544e38b7109621a8451f85cd093a29cc28a874704de26ba292ca6b04de26b225ac2830ece042c047909d0dca1c3c13a82a8896728fc53684b11229)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f41e28027078e4e242024185847210b420d81970c6a065c0c281ff0472008405e83c507921c6497290ad0b4232c494e4197830a07fc11c802703664cac0cb41e78472008405e841b07960f141e4871d06be32cc040823f186506ce0d98239030a07fc85685b3004202f421683cb078a0f2421181e7030e193c538864319721c7477241e783fe009c151932b1c2106ce11c818503fe42b41b0807d004202f408583c5061a065c0d98ed5054632cc6cc826f1e4219144d641b384720c340cb818503fe42b42d98021085a0f1421181870c9e29c4321823d1e41065e11c818503fe4f9485681b303d2008405e876705b2080c3f287ed10e6227436186730d3e1a6c2db8197030e079c3218a3483cf02b45538c16832f08e401083c51466332c8de8b82830b08e403e8021078a0a140c28caf0bee42b20c2c07d021606142fb8f0a830b0614142896f032e25c431081e700420f14659823906c201f405e876702164f946cc8c191e421b94322827112ae09bc4ae41e780420f140cb89710c4232cc11c836100fa02f41e583c906620c7c4ac895b0d7e3fc46cc81e712e5065e11c85b300fa008405e842d07960f141e48423032e17dc85681870c9e25cc3218cb91e421c74152c23d1dc90616142823900fa008405e842d08360f1431a81850bee32bc6588ce0830b10b420d82390c6a42b42d98021017a10b41e28423030e3384327818512e50a4e01080bd0e5a0f1464b8c9919c10a1611c81b304cb174401080bd085a106c1e583c50792108c97286350d6e1cb40eb8265181a313467087951fe2146c64b4265804202f4396810b0b6a3ad4670828b04ee146a0d9c5d1047201f408583c506c201642054159823a0904038410d8346143a076c5dd131e26ca03ec07d1416043403e8a0b2336008405e8767085a108c3d187970f3a27bc5108a1f06e603b47ef89610366286432786430bb64b5c4598159148506ce2f388e081db008405e879d143e1e5c51086e70f4627bc1b9842d08360f14211862f142a18740d98f1b04ca03b44cf86550c8e3c82132ca21004210b41e284231432193c0f3c6431e4106ce2e885d311c22862086c265143903c638d909c817f0c6448a407d80fa1af435980be80fb01f40d98157004202f421683c507920f1c84e81e70e9e1274506810d235603c477f84931e2d043603e83cb0792079c7f889d1004202f40d98157213a1c6c50f87670856106c08687990f2e27bc83989b90d4e4ca20f3c1b302ae42740f388e10ba20a142f3810c850b01f401080bd0e36287c37281b309ce1d9c50a80f10d461c3c45388150b19079e03e8a210366008405e842d078a108c50c864f0c86079c8d580f11e41079e3218021017a01f40d98157213a1c6c50f83c5021a0efc4b085db1e3a05642d08f2082b3008408583c50c42260413a824303b227bc7728327137104360d9807d02ae427408681588367008421683c508461b343658c0d143228840c2c6431971056650e84e7004202f43b386e50e36287c34d870f114e225c20889610a061b0c93482db137202b4482410d80fa055c086850119aa0a4c508410d943a0f141e586191fa2174435e807d004202f43b38a1f021a18841528981125207644dc833302d9055e01083c51951043601080bd0856106c1e583c9143e1e948398ff1063502fe03e8021078a02fc086827f196203c2086c0bf00fa17ec36680f1804202f41e28a150c3a287c35c871b1952427205fc07d004202f421691ab078a0f241e38eff143a28542ef8f1b069e17bc24e948d1e2d01f601080bd0ece0f141e481b305aa123466586b3143e287450a89b90bbe05b4193833113de0b9c4c040218042042c2528059030900861a081e700fa0d6405f87a906da162c25686d7083610b4078862f144e0f241e38cd1213a1d3c24e89bd079601f40f383590b1612b436b83c9017e1ea47f8836d083610b4078862f144e10ac1e28021084612348399267059a384205fc36d0b1601f40f38359095a1b5c368841b085a03c431783c50792108c1e385370f2e02fc239848d0ac206142f6864f10d638ec22f8849107a12ec71784931c9902fe1a0807d03ce0d642568797017e162c21680f1084604344828915122e243c48385ed0dce1a9423a864f0b022442086c07d03ce0d64256879706da162c20d842d01e218bc211810d146a06142f6864f145a190c72c410d8956055a05fc0bf078e2514086912d12ca05644b181850be212ac47d415980fa079c1ac84ad021a1e5c4b9897101e225ac351895d06da0d041ab88fb12360b4c0c0832d137d043603e897101e225ac35180bf128a079c4ae836d0b160d6425686d7083610b4317876708560f2c1e283c9030a1ea42f68ff1096a25b44ad89650d8e15cc14286e9062a38444d288a7107211844b193f1091902fe1b6858b00fa079c1ac84ad0dae106c21680f10c5e289c21583cb078a0f240108423078e053c08681590f523fc415b849d06fa02fc4b8895b09d6258c18a8ce5091a499c708437d86fa05640f389f7068212bc48040bf85a20df405f82b7079601f40f383590b1612b436b83c902b21ea47f881850bda0db451387670d264274372847d050a128418a83a512761a8c9cb43a586e203c403e81e706b21d9c52283a514ad12861b8807d03ce0d643b38a67149e0e960bf83a488fb) (ReplayFast.packedGroup 6 0x106c1e283c901762534189848d0216297c53980ed0b060b8c05680af20e62c1405f893f0f46299c50281e906e606044f4410b804a1a6403e801b004e18641b780bb055203c43648021085a10ac1e284230d461a9c3858a6313820a24171909d160a1c043278a57068e190c77240f1804a1a6403e801b004e18641b78021017a10ac20d83c507921e5c3c880bb091a41cc07686a30d4e270205dc0250176297c3548a328177009435280ba81db009452f86ab138d02ee3518a2a804f008400d842d00fa0f141e38401083601d42f9862f1c41009600d842d00fa0f141e38401083601d42f9862f03fa008405e801b004a10b43cb842300fa0f141e3810b080217b432785f300ea0aa413480ed1c4500960c28075003601f401080bd085a106c1e280bb0be61b5c317818702ae009c0868f1702da01d401284af094e02fc0568cbf01e1043620d842d003601f405d80750be618bc010810b08560f141e3819709263bfc01284af0a72151405f8ef9021a3a820cbc021017a006c05d86d70d9201f42f98187032e427437285ed0ba201d43b38a3f146e28e451d85390c3a15cc3878589102a229a0cbc1852739055e0c3801b0d92008405e852b02ae42720c3c01b0d92008405e83c9078e12741538bb4830b006c03e810b078a0f1c02c85f9080d009e00d807d004e12e20b6ca3f0c3a28e2078ca45094e28aa03ac01b00fa008405e879f0d5e01d431c939d003601f401080bd0f3a1e445da86c902160f141e380f10b9226f203ac01b0d5e0d74364807d004202f41b78719052618ac175851a804b293c30e8a44803701f4216841b078a0f1c012816d003618bc2f48400803705b403a8021017a1eb400d807d0be22444532807502da008405e87a70b9a12c451d416d80ea009400d829302da27f40c282890516270c18789de830b006c0b68185148e009401080bd0e4a10ac1e2842319c23c8c367907f14d228ec28b8cac830b006c0b68a65004a008405e8619078a2a9c5718a2d19c21b3c2548a3a82db009401080bd0c320f143668ae319c101d60128021017a01d43d0872b030a1b340b64185804202f403a8795004a1cac3d0810b04de03b4103827119c105b61038ce080eb0e74012c01b00fa01d401285d102da17dc1d1898d14ae187c0d9416d804a01d400d807d0216009c0b685e9215a26340fe862114ce061c0ed81e7032e09bc03a816d0036009403e85e9131a07f43108a67004e076c53281850be22a9c48884b71459065e21684230c9e00841e280ed054905b603a802703b9009603a8021017a0f2c1e283c705460d8458a802502da32c49f282a90b8e23843a682ea82db006c03a8197131901d603e83c5078e100c0e9810b02da01d401083c50472358c087807d0216015c01083c5078e01c43e190e3105a211c70b801b088e0f8c8c1845e82db01f408580571e1e05b40e9c021078a38620c2c289004202f415b87ac82db076403e810b078a0f1c33684030d9a021401083c5078e385c11c801b088e061414a88311092117c29b816c830b00042238021078a05b429b904f1ac505b6144842b083608140788282804b00841e2827f1e35006e01083c50b66006c01281d303ca3c6c101818502da26544c8869b03a6079400d85b300fa19b401083c51e3601f405e87670bee25540f48ac10a19074e0b68cbb004905b601282890b66008405e83c503d605b46708cb10b42074c73341eb804a0a2435d8f23003606142d98021085a0f1421181e50c9e3c6c79081eb040707640e9c1d30bf907ae3218998804b080c0f580250b66008405e810b085a0f14211872b0e4a081c6708f23181a32e4a6b826f01d9081e1e28284804b01f40128aa707d107ae08581eb040601f4216841b07960f14012862f1ebe081c02b80b50d7a24da103c3c5078e101c03e4203803607f61e280211c4107ae0c28021017a1d9c4c8897703ca49a444a87fb243d07960c285f525ca075461e416d8bea09940ea92e481770f141e3840100f9006e101807d02160f141e3801b0bee3b6200dc20303ca061403e810b003609bc1348991215a061c1bd8aa70be2164200dc20303ca1adc97285b3004202f43b3810b085a0f1421186530036076413a8243048a07f405d895912ba255c934816d0c8a07ac449830f064a36ac4398f93038616da0fec42d0b66108c3298021078a28044e289ad0c8a09c47728cb7213a0c3c37a89e2817707a401080bd0ece42ac3f287ed10e6227498e850d133619cc32285b68037009c00d85b303fa080c0f28185004202f43b3899112aa42b44ba827905b207a40c38645124a0eac1dc899904e21f9416280bb0ced07960c286c70b66008405e810b085a0f14013801b0846055c0f287a50f5a1b2c1d9826f04ea194c0fe8991132a25544ba8fc308220b640f48645113e02ec4498cb512f60dd440241e580fa0f141e3820900fa17c497282030b66008405e876702160b340ec826904ea1e9c51382ef0b9a1494103896f12e224d44ae81e512ad081e2d98021017a1d9c1698a6d138e1a8410342d392862542166c185132226544a58954840716cc10142b78d763c8c1bd42a380fa3c2c08540f1804202f41e283c90d7203c424642858d2a0812138c021085a0f142118d2e840719b403e41b380420f140d98f1a830b06142d981970367086c2fe41978472)) (q (ReplayFast.packedGroup 6 0x129c68b43bf9c8a4374721418183020efc25244ab8cba3722252c65d1ae10efe9af81851dd60efa250c245010a09ea1dfcc670cba1282132c555193e341409792c9083a3bbc0a782651a12048485483bf0315099610d82648943155471193cf108e215c0f38d19010a4a5426684a51c26132c20341e7a79e21243de8845105a211c4118555009506060f384a11ada35bc8fc808b030112860f38d6f1ada079c0c284a11ad10e661c0839904c512862aa8d63279e211c42b92490d121c0c6b0812127d1079e0c280dd03ce12847758e53088e47fc2d68e5f021e11cc950870309ae18443098c73079512860f38eeb1eb611f68e7925f0811079e23e84a103ce394c92f8d1483cf06140f38d171c4215549e7884710ae129e12290d9168637aa252c12f1bd9128623e84a11eb6497c6a344a19c8a079e92f81e688fb06140238c9f1c42079c70f447b805a4ef223ad2710e1a0484854823d099221e423d8b3688df182c94d42c385860af40b4908088d319a468141d380ce074a230c14b28d510d646c8dea885b198c69f442b8fc210aa208c609047a1042027c04f1f9d10ae42592aa884711e4854441b89060bfc88c44118e1a10ec5868f8508e615fc42e90a8880f1c34843440388e642a21f4c12f01260c4e931831287c72c3423990d287974f2c9299138809700dc01684692746012c7f783d2877f03541df439d821e11cc1ce43c9992634121e3cc9f1a210f1622c831907450efe2399432874b048495043a388b230347d182d8873b1c0c950437d824214ca1b7c121022a3472151d0cf0ee909fe1219202830b0a8c0c28dfd04fe482c1b7437b847601c21bac24301b10dbe3338dfe86db092c39092ce84ff38043308dfc830b0a8c0c283ff23f209fc2d391c507ba37fc23992051bf211dc11f8c6a86c3130c038435f8a82413a00dc01b29010d7600d862686b3006c6454357803645aa0f9c01b03e50d3e00d8b26868f006c580434180362e82062c01b01890cce00d9386865b006c90943258036447a18fc01b24690c6e00d91da8143006c050431980364ba218ac01b25950c4e00d92428607006c94342eb80364892173c01b1f410b6e00d8f8285b3006c21a409d80360272014c01b00510b563a8856a85a70944190863685470a8c13f80391be50a8e13f82a3011a3aaa151c2a31be50b3639b82a8854709fc15181850432025c2e8824b26562fa48a8857f0b562fd40878fd70802267215bcecf1d8d0aa622382a9047240c4828851308e614dc8c042a99f36211c7c685371a990a9e1288bcc854b026494e42a39be609fc04681850546025c12382a5087a31dc8da857f05d220ac33587cd1c2a08ec98d42a5848e11dc04b85d104322fd49bb8df10afe174c11d820d271215ec5b642a3812e19847004295848e168492491c7248249aa149c219048e168495c827b041a3e5a145c479079d09fe13f8d5e850708645c3427f84fe20241414285848a4362141cdf5030a09fc2668df9078621ec6ff865d1c02111c62580dd1be21c34a22823d1bb619a410c8871048a0a04701827b0832107420f8aab07720eac8258c55136e456213fc085030b06146834271a20606cc204426597d248b490b4209898e14ec27b420780225112102c4790a9a4be20f8c46f253906ce4048fe5237a440c2f482691ca206ca0bcc24902f107ae3668e5083670924643843f028e20247f29103090e09a42d185930bd219440d990ef0a221bbc3c9873a8367142c930911b0b7243ba0c2c1eb1cde06cc0c2920b1bfd06160f5818503e107f6333865d1da506160f58185036507ae0d98df5008e07ac0fe920b011637fc6af86691a5a0904803909b1b0507f60d981eb008e022c70081810cba37fa0f5ceeb036737d4223804703d607f420281b31d52361494f91d1021e08e43308ead047e08ec7558e950c1e4f1475281190092376c3dc87bd28624fbc416884926c24e8c22f866b0bb213bc757872d180506ce0fe81eb036602346c786671b1906ce0fe81eb1bea06cc33080971b1906ce0d98205087a081c8da857f07a62084415882d0f8230e41078d5e840f111c7698d910cd63e7c76d845f0a6e0432102c0371abe081404b85db0ba641e489182e8840b00dc9d18529105e20d487188230f8241ac17483d1229613b476042038ea2405a0fecdf303d607f410180391abd080e2e880971b1d07f62e881eb036637d492481fd0e56080c33180971b25080e2d0843d236a492495a914d05221c0c0d98d911d3e4c3c0738dda83fb1744223809725e636220f5d49503d637ca0f8c8651dae199c76941eb9bea00b422392f31bf1079e220824d2726086c86e8e6c83cb13548fd41d9a7f24bd20e9d103090e051c7f28b390cf906ce015802d1b09065e09190fa830f280c0b6932a830b011c8d24181848e10e42d683db04362df20bbc08b14f905d600d904682db07c42f5900282af14dc30c806f0e56165c2d48b33087a43bc85a410d8e5610f46a682392992144c2178bb8821718448eb869081e305d40bf817b02ee2bc2076c6bd21a902fe00d8093248a041c931816f0186033418180b0817b3c9429c8f26817710f49da8bc680fb198404b4075803607d40fd8028804f179c801402596f63ebc9864021a61a400c5bd401b80ea03c4012869900fa006c013861906de008405e87670856) (q (ReplayFast.packedGroup 6 0x4c22383c30a360b5c333845f0cd214dc6b58d6d1ae6149644383bb29ae079440f945902c21b6482593db0b7e3e2a16bc3c3088e004c1f081850b720b5c2f5851b191e35ac61385250ac622822f5d48305af17ac1f08185002633c410c82d68bd717ac2dc83e1030a004c22383c30a3735a46b586090a9a146c22f45eb8b72004c22383c30a3235a22eec75720211756123860f053e022410c867b0d0a303495791ef0e7a4f1a2dcc2290026130c30782470b7210f463b93931ae619ac6b645b980260f840c2822909861754613829f0b7233c22ead20b1ac5163629d8c82845308a42c645c98996526216bc0890026309c28182d68a4b004c2e44229845214922e6c3e123d91726a3c8d628453004c1148d708b8f10e49408e5e8b6b0f840448219109e5032114c5b50b4208a412391630026144a114c3e1045206122dcd4751ad116de04482928a3b023c8b64229802635a4114851d1ad516d600985b38cc235b2132c61304c916c630894708b4701d477045919ad635a40f28d728b1b004c6b8458b8cc235c22c4c6611a01161e17a89788a07022428145839c1a431c6ee45818ace40ba2bdc08d1e4115ce08f92a08a8b183c63b93c51c2914ce0468e208a5711cc62c4525802619746b7451d8026111c1e18d692606182c28dc8472536431c6ae4519898e528228bc0130581144e3318d7285af004c6b5806b006241820f4c4470f861f1c41687bd104a3a4487c93a51f8e0ba40f482d70ae61aa43f3450d8f864d7214cc2992215140e09e84fd211d118e1f08c51030a520c27f8e4d18ae118a280ce1b290613fc70e8c57218e377a277ce570cc63952276c487262908560798227241e0852275c25f0db24f6a26bc65d1c41132601794728987004c6b744bba5e6372225cd2f31ad112d638c87a6845308a4223854d08be21141e18a608967111c9818d10895b183c85244a78afe4a62094c087025245ca23ec08510e111d6094808722a910d624781e480ff01fc64d8e1087c70c8452c422f813208420f3c5550309020e867940c80275254009406b888e4e82009c1e7010601ac00984ad045e079c23e422f83ce020c0358e1b0027111c1f0801324be021426683e30fb63efc8aa8ed1030a08e408792ab108e2114a68883b10ae155422383c30cce37ac21a84cb2536444417a8e4d09ee181472c822f0e12095c8528e5a87c7497c257401388ea05e423e844707c210ec95681852556211c42b8555259204bc253801307c63772253c4472556211c42487bd0cce345c2538dea88fb0f8423e447588ea12be3338e2088eb111c1e183e1088247fc12692ad021e04bc0c284751bbd01ae04181e700d60f8402592ad0876387a256c6671c89129e3e9926f267111d62aa92ab0996201a1e5c43b00ce42dc1e584730c2a13d426282d88107079c0418475094339141e4c6671c85020e1e4844707c211d40418085099a51741229295030a43649558283108e15fc3e9882307a6000c33384919c224ce46f5408387920f340f3806b07c2012c09c80e5010601e4200916488eb497c1e4c06b07c25174025866708ea0f24722447580d60f84a2e804b030a0f2422392ab108e208c145806b07c2012c0c2844725563e7c68b442ba94a4a42145c58505150f260f3806b088e0f8422089f9030a012c1e4824d1a223e7c330866b265e391c7248e410c1e463c101c45904050f2603583e113f2012c0c2844725563e7c25083c88847107420c875b02c614d21ced3d326e10c8622c839c84cb137c16c41e780d60f842e8945d0095060673d90c71e31012e0c2818103ce099402583211ada169c1ff91f907ba11cc2aa84471ade4aac423920510ae42a46b0432180960614132818103ce0c846b643c784a24f0a1dfc6cb0126453c44f8ff127de119c9ac4321888e0c8495543a587224a4a190c84710ae208c1908d63074a15fc14543a5844215545f484231ac10c862238d6f2492358c38186891ac211e41d2404b8302079c6b6818504ca111c955818504ca15540c081e70c76111c1e18847108a212442b882d0f7a0c840258c2319e24bd49d180db0922013490284751ac1012e42487bd108a20b442388230aaa18ec678804b1ac50c86132818103ce111c0c280dd184e33c46b78c9f0c1e358c57d8e5f0e060c8423992a102423582132c1811ad2079e1e381e7088e0f0c0c2824504ca4a541df822b21b250d46f443bf810a21c420f8419252a043c10c82450aaa0efc1408c0d072a073485380d50856063a0e6c019007607340ed4265848a111c1e1826520be3bac9e78609108e4a6c0978de884cb155431d844704ca4aac42388451092208c41687bd1c3e012c68a4265a79e18ec304821b0aaa019c22383c3108e2114424884d10ae1fc4411927125364c1441687bd0fc61314132804b2746377c70e85b3248a11641a0841f094e193c186889e84cb099468544a78c76012c9d18e051bbe38742d9943b12562edc32944a1888e4aac42388570aaa2d0a1e3c3c71dd6390a1e3ce4303ce06141e38245252a0efc130808521b205146f28fdd1c1608f483443c7878e386a1dfc22109410e7626f861705b1079e2238185077e079c7758e530c1e47fc2d68e5f073a135a0f3c185077e079c7298e1f23fe4f3c0878847025e215c93c8de883cf155431d90dd1c424f3c423885703ce) (ReplayFast.packedGroup 6 0x400d80390432004c5f485950b4a0b84087811f0222485c1c3836085fb1cd434b82c505fa0da21c3cc530986377a1b0c10f102232ac44682fb16490b8610c806517d216545128001003600e4170866918a6146c71242e18432090c99581bf17d215fc14e8001003600e43348e1b1c4a08fc7c9855b226a0ecc84942cd9c3a0a562b3852480cb00041f08295059a0b8403282191c1e0b9c09181851632390a173c173023a044423b8ddd086e121c5e342e1859a043c14a8a250432000400983e104862fa417083e70b3603940c2811f00ca1db466c85b8859b0a5451280010036111c1f082e700ca31cc70780dd030a0b349af41599aee0562173c21900360004121932b037e08fc03887cb0f6649b4333866904ae036472b42e1890e0332155c24315ad0a5600d8013041b199c16040f18ad62a2206ec52102b10196333801a807b0a7409d80b0803700041f0806f0036037410c80f1055600f414a81850112039403283ff04190aae07880dd07c20aac86283ff240a169c8808e1107ba061423982e08547169c15142e1800239142aa823b06c10aae00d820d8cc2037472940f1800214cc06ec0f1273646c406e40f1848e086400d863b00de000400983e105ce17448fc85a1229a492434482930b6e465404b9389284a471c106808f24820a840c281c70b9e17fc2fe805705561b7c9c8827904c60e341c392a9229e508ca2182e101e22c4a173c2470432006c31d804700020f8458580dd246216b472f8439053a0a8414d8473090602bc37091e5030a0b9c08e811f0cc23bc2173c06f0002111c33082e704762cac5968b17165e1a745a542e79de232942b991e9233d037606e801a845b198416040dd8cc2145a01dc4c90001006e037800107c2006c046822d01ba00f401d857a807b086458c8487030a033408e8e108077043c10c806f19660b9c0c280890676443400b803d0076449a173c11d1c22090c17381c726550376087808d043201bc1f080dd052a061404480e5220a01941eb8be90bd50a560b9811f15d222ac66f852881bb0374788422d80de006c72c806f00360864000844707c208b414a83df086e2c647f28487030a166c2da40cd848603322dac06f18f643bc2ad845f108e438c038823b1c222ffc925422d80de006c1f08295045a061463d82cd843202248868800845b01bc00d8e45052a01bc00d82190002111c1e192a32556000c42390e300e21f4c63d823b1c222fa42cd85b9045a37aa14ac06f003614cc000401b803646c414a8219048e006c2d690cf241648c400083e1053a0cec2c88184852b006c8d88219003648c48fc937524160f841238b0b1cbe1b0423985ad219e10e40008447090602bc19d85d7030a3d7467592890ae5006e10c800107c216fc087801b052a4e6c2f68185023a04441668cb90bea3b92166c001059a0aa46148e72852b16fc00d810f043200042da8689052a3a2a2dac5bf0036091c00083e10be23c4c65c811f0b6a06122f8c10f043200041f085f10b2217b40c245f18002025c1f085d28037091c10c800100260f8430785f127364d9c2f68185003604745b0866b0a8917c600083e10baa061408f85f08ba7091c7eb821917d20a742e945f1821e091c10c84770d122fa414e8fd71c86174e2d592d908021b8401045bf8b7e174c9cd85f08beb091c2f9c149123117c60008e231caa0aa4335872b1cb9174e2df824700020f847118e471f32025c33581851cba0eec95345bf848e16fc9cd843d18ee46d42bf85d28bdb022407294c48ba7000400982c117ea19ac71245bf87c217540c280010ba6174434485ed0002111c7cc8e05047616fa2e9c3e10baa06141238219000217c470d8e4317ea4ddc2bf85d317d20774705915104762db22f8c2470432000422383e11f32387c955884721c601c411d8e0517d20a7499585ab25b200642008063161200822f6c0971c3508b694d822d231517ae70881231c8916fe6bb80708b730bfc86493ee85a7397c245848323d210e42d682d28b23047c08e8ef48b170bfc86442f78c1e09448bc42e7996604442618e788453120428540dd8246047c08c8e11030a037473c401b8c1e10f4173801a81bb0394a18404b8b6635c2000c04b002635c432e8013009635c40008d6f01ba091c8b1851282df19746d540dd8026198483640cf89124932025c00100960f8406790c523d9033e009816f1ad9012e02580cf02de19a428b88a5000208a40b980dd0026309c6b58d730a364cbc3048d61108e211411e87f1105a51546ae86ed248d033e025851502de0004273822902e6037400983e1184e35b445286691ae6164440f8561029e033c28d8d61047a162c85285ef083e498499b8bc7021e211c17b8d5c8b17098412f81691f86450c923451b848605245ff829d0e6a2b12261cbff27de0bfca28404b8096130a0b7c0130096146a066d32b02920a74a34404b800210f4009804b20da46d2025c0010026091c63b866b1ae5006e307843d00d2136c099908501260b64931816f019a030c9fe943100360c7c93593e080030f8411481730096004c000858a8a532fa49f782ff2455000611483e102e6012c00980010a37199c6b7400184520f840b9804b088e004c6b492ab108e208c2ad920b1ac612e423c8001079e174c29442d78cce36a2114c5eb0b72323c11483e1030a)))) (q (q (ReplayFast.packedGroup 6 0x2ae45528331062e2b7c4368abe8bd72a8c55b8331062e2b544368abc824b024c1ce82470ba602dc058840b1fc20fc400c80411a6a076a023c0471a1238342f5839d024a043c2b585f10bf701a40498a55007e0e7412384570c1e0a6c05480af063e4dd4911874b07d63fd49ed83868be300fc0ba80690126295410c844908ae183c60682472416078c2bf845f108e208c2f8847321d64b04074904b058a17e6949838504f117c661b83cf1dbd0496034809314aa115c3078c0d048e40d42e980b701623f846848457007e08647eb80e107e2015c5df404788ae091c023808b241638343078c0d073a40d4092810f0be117de447831e8beb0984949838504f917c62f5844908be211c871906b1ac117ae2a4853b1d310e9622b860f181a177c13083a48bbf4f6c167cb0f115904960498e0d01de174c05b80b10ad64d842058a83159a2adc56985490a761a8416781248ba7024c03482a105364fb4931926b161e0c7c31842b79ffa0ada0e9c86903a516fe1ce85be8b9f2dac5b9832316dd1736997931328f916fe033844123fa115c192860f049a4b3c6068c7721c2170c86f45b988e6110a1f1c4410c1e019c22c82d90642093460683e28887110c9b845b5913e4e04182458d82c61d6c29743e387c616322cac40b1159163631990152829161e0978a5c8af700c41fb4353a7da47f219cc70906a60e6c0a79149067111fe26a8697092e22b4238847f081515de11d8ba28ae7046426587d0840b132c08c82048a67052453d4529a8260fda290cc1f0a5a2ac46d6451da08a3f7c3d344e989d2359228dc161230d145e0cc82c48a07115c3078c0d0ffe058424d85c30c9a461c29a801d083a505439981d88a032c746b944ff9fba161a274c0971c2d0d8608d836089c7400c32844c9889238aa261c219039a539206fc29d0276037c60344638762091c5cc872d03ae4f1c23144b384c20ea413e446384a2183c5cc872d202e0dac1b2874d27b90d8626584790a9a08141b084f48887211c42b858c87c7183c22c884105b10f869ef941687bf442c04c8028876b1cb41da43878c6249048f5401b870e093486e91bd00350e1e0008d670002183c1ef93c50036482c1c343df80023824123920b07c2183c1c3801b080208ec21e8c7705ce531c5d342e184760b821c3c5d1070d0f1622c84e12526227c6ba43a38dde45ea1cec9e111090e1e6b380971c310d8642a8003258d0bde08d8d7885cf38e43698e3e85c34d7498d8ea283b30c841d140498a7a370a00dc001003638d201bc0971e09006e0ec80011c72186400d8001006e382409180011c12186400d80491c32343c5fa823b0bc246ca024c2470c32006c307800107c2086470c8bf50afe4654318938922a2193c28389a2806f186400d824b00020a741738e191a1e00bc01b82e1009237da0c3d151030d0b9e00083e10432174c5d48e18809304ec02487c110562b3a170c02f1355076630c801b000238d421c860f0b5a397c17b91790c5e11cc70482390e06048c03887c90fe645840ec84f88553094414e8af8854715a456641d99c6e132c0ec41ef80d205342bb417580d205d20f4c7932599006e0008e3b2416000400d41d9865a378a00dc2470035060e03484e305b100ee58d85df163d006e3078d6700ce497c220945d14ba38d470c8c5f1a1e46d49918df71926043c01685ab0b320f146f18e37099614fc42d40138572400c7fa40078cce07ba000c001000e46e401d801307c247b400d8e4500de006c003803b000216b472f84392362120c2458d2d047231a493f401b800e111c000802b0786006c01d801300020f840c1812303b2481489e8e108037006c11f8609221e413c27487c283b30f840038001005600ec00991a508c5060e00d8007800e00ec00985cc800f001c0ec406580d2060a003c84721c601940098001088e0f84688823f0c12001c9ae839d1a0a06148638d1283b3004c25940658026019468b418381262784121829d0b7252dc2cd92e280cb091c01d84391cbe16b44f08065043614748bb40658076004c1f083da807700ec000946300c900ee0008065247e0004032802b09fe019400090830076060c000823b1c0900ee0c18e2100ca0004841823920d6043c01d8447087a1cdc0ec87bd1092117c29b941c83b301940009083047241ac087804883070194223818300020234032800110460ba42bf90e3263608e401d843d24822f8429b94791f19060e3dd882f108e07649d240658026342c000808d0076000404b806500020aa4395801301bb19843358d5a80cb0004154872b087a004c30793931a3619ac68a403b8076019470d406b8cba3c4a032c00100ca00ac01d844707c2367c280818480cb004c685803b80020234000803900ca01ac08780370076221422383e1048e31a404b86610cd647447cf8e471c923e3429b823b1c162e6439683b30afe0dac3d48367282a457414b81d70ea61d340c194d3061606140ad904a80d70004978929f03d1019601d80131a21006ea458000802700041f0821900ca004c4e99205030a0a8c11c801b05ce01c200dc06500260f844e98e7d0309004e1f080dd030a039419d8017007a00c400a8a250002006c01c86190026314c83d806b1c3a19a432e85031c4a388c221856507c503761708001003600e422380dd1c090b860b98065144a) (ReplayFast.packedGroup 6 0xe7422b860f181a18dc05b81690b56011c704920b1f7612342da832f1cc605da0b4c247073a115c3078c0d0c6e011c704920b236a1ec4a1284211cc62c3c2fa8a55005205ac0b480c3074a10ac3ff93fd160a00ee0e4803b006f00dc6de404788ae183c606839d048e482c1bd85d5054616ac02381a5014602bc0eb80a9053617e458783ed863e102c3708a1b120612dc50441a5808e0a8c2d5837b08ae183c606839d048e40d40d282af04c212cc7fa85f92526068c0d581cb0ea61d6436e929d202a025451880b5005203b41f68afc834b011c151837b0baa115c3078c0d073a091c90590350c6e191c1db81a5161e187a323c247073a115c3078c0d008e18dc90582a30b560dec2ea90350312085c1058b0f1606187e05a8fbb0bbb03b40b34189873a115c140827903b606440d18019031205841778575a09607dea0980d282c34d540b3404785460dec22b860f181a0e74123920b0aea07440eb829b0bf22c3c31b80291462011c0b09293095a17720b0c39d08ae097c82581610659011e151837b0aea0744123839d08ae183c60681d70bf218dc14d8b0f005228c4905804707763bdc8088fbb0165011e151837b0aea0744123839d08ae183c60681d70bf218dc14d8b0f005228c4381920b0baa011c140827904be412c581832d268a10ac1d2819f07ee11cc58289f50c9a1eac080937b0c3e07da2bac5d508ae183c6068247241615d42a982610eb64a4a302c01f03b515d62ea84570c1e30341ce82472416154c13084b325260ea43a9889f0eb22c8494e90151c1a385404a85470162102c0d88bfa8aa70e7431b80b10816146e0218b0285470dec02384570c1e30341ce8247236a18c42108fe3054650942a9863714aa146c162455384c2058c9d34535841634d428dcb030a350e8e3a885650f550a8e123863106f6115c29a82a304c212cc2fb929303460784875875307450a8e29a8247284a46d4210863106f6175402384570c1e30341ce920b206a18dc5878a5506060b14581855301a61264205857521d60a840e493750d2e4c3437787190202419415181a90356432a2bac6b92825154e22b860f181a2c0c587810f0baa091c905814f032206540c98171074a0a0413e83f703fe072432690eb08e62c143d586050be215d42a385531b8a40dc78645758aea191c29d8e8d155e372a323ce8f1b9a15cc7ac4535848e18c422b920b031a17dc29a46458236360230fc449033a110c16f86050c3e117c2a38e8d022e372a30fc84710463aec70d4605a19638522fbc26125261d4c807453588ae482c1239425236a10841bd85d50c1e30341ce86370bea2954302403b8a6a00ea2f0cb570ee22d6a29ac5e50bc22d7a0c6d46503190fae22b864f07d614d2258c3a50432102a1bdc04708ae14847ee814d12d2183c606839d048e482c1bd86370c3e12c42fb803f04323f5c35685f5065a412c00f91288963091c1ce84570c1e3034290863712a62e0458782bf09361ffc06193fd074a105418f8b05127224bc25888f68c3f05ac30f4637802e008c0488d3503b60a6c162904b2251187e1ce85f71fae17d419e856b126517de1ce808b117617d4193829b21e20a021bdc4570a42011c0a689690c1e30341ce8247241646d4a1286312482108438185f714aa17d4162814f02d64f6c061841508e63eec8bd8c1f0a6e187c1bd8d691ac6419c63787d907a2000c6af90391ab90dee81b837b20ce386a1bdc7cd06f5187e4b48d61206e38122fbc0911fb117d652a832c8a43091c2fa85f90432022a196c2c5161e4d141f894490815063605892e303c602dc10c8fe102cf102c1f84047808e431c023816700d2115c3078c0d073a024c52a81250bee0e7422b860f181a01a40238167012629540928327206a482c12384e1078a043c19686290b5615fc0ed80190bf618e47dd941308e602ac2da805d229e053c0b28637072a09bc7e18b550c3e1914836818d20ee36146d285210fc6419a0c6c3cf104e1f840c68d89183a372a0c6c66b1b2615540c6464597ea386c71289830e122eb45ea8317179518de30f86278c862f6c47c8bc1062e2f4230fcd6117ea38122fdc093073a022c140827b0bf64cfc05a840b282622b22fdc4e108ae1d447e18fa502ca461a1e2c0930ba642247dd80b6824b024c12394250249059e1308167078904961768386808f011c2ea812486632fac4d088f30efa2fb2195c1d70c610c9e10b8b0f05b505760ae832717960c8c5f2432786620cac5de415d971a2eb41938b9e824b115c3078c0d073a091c90590350126049c09287b104c205742d583bf252505de123808b02ee17d453f8331062e2a344368a80808f011c22b860f181a0e7412390350c3e15ac31385fb0ba5189e22b8247043217e401f817500d2024c52a860f181a0e7431386388bf309842fc4627a416086481a839d08ae183c606824703c616ac9f68627021e01a41ae857f012618da31cd0eb2582425a31bc33d181a11cc7dd85b5229e053c3218637089230dc22f8847109a208c3f183cf031a3a9231bc6370c720632321c39517762f6a31cc7df0fc6208c83383cf1e1918de6c58bf51d4d189e04994ab016d187e034809314aa011c22b860f181a0e74123920b011617d430f8457048e022c2fa920b0c01187e14d8b0f063e0e1c302c40b0749180620585ea8be3)) (q (ReplayFast.packedGroup 6 0x18c49f187330e422c3c34b84970b29010e01d803d073a0104151842108ae183c6068251206a16ac05b83ad0116010c06487570d2e0a3c24b83271e3e193413d40c9981a3bcc1768258808700f401d839d0082482c2058042816f0e7402082a3083a108422b860f181a09440bb8323039634d406483470a59010620e84570c1e30341289035008218c49f187330e421a5c24b81990a5a16347dc40418c52481a01ec03d0076094402093f5206a115c307920b06da46d4991839d181a24342d5835b06aa1a5c32a826f016d0ade15b8f4d1d790cb62a5853d1d6d00f601d825100824fd42b4803b04aa00f2195c55f1d9e151c75f403da06a115c3078c0d073a01048da85ab06564c8c01d836d04a24fd401e810f065a1954130830b1ce10cb612892cd1ffe40ac2fc403d88ae183c606839d008246d401d836d253a09449fa920b012a0cb401e813b16f241945a4432d812a115c3078c0d073a482c12882a302ee0c8c69a801509321652191c4570c1e30341ce825105460c9c0bb42a9911240f40f14253a6ea1e9a0c6c3b106ca0e2c37d818c83e3115c130904b161e0d1c1f841d18f121ddc576418d87620f82020c03b031a04ec14e843904a240d422b860f181a010439987210c520f1ca1392e30d2e16542328fb70551010621c840b00760944318818d0276108420e84390082010e02185ab08ae183c60684390882108412882a3073a18dc193932b00320fc40bb83ad06460b1406381f70829063601d8251053a06341b48421083a10e4020903508ae183c31881d10b563bcc52a80951fe1063601d829d0872094422b86290319074622b860f181a00ec128829d06d60da41bf940108ae154c1d6816b0659010614e8457012604c49ac926314aa102c9ff93fd1cea0c8c8938c46807700ec020887b20de110403382530f9e4b3c22b803f034647f418c81f1253a07441a9846b00ae22b2020c3870b5600ec2208067206a115c3079323073a303418c8697202a0254020829b063e17dc587404180ce16ac220845726460c641ce90350c1e303434b91fd08d616b40b384570c1e3034129887b003201040ed8d3504da1d4c94943878f9e00ea187cb9d17160c3c5ca41f188ae00fc0d193ad005207c48fe435d867a38221a9c03f0b5616b404a80b508ce504c1ae83f1003e01640ed42d58f5a0b543d3432f88ae00fc0d18069275a0caa069c49901a5028e0519210816f025405b840b08ce235c1ae432b80d20d4a0c4c1890f161de45764125824a3eca191c0430bbd0c0e3d487ad0ea642ca17bc02f17910576832815c85cb227c9c08fdc85c30b84607878b17c90b863c287830efa2f8a150c76b0f062f9a0e4c0a7264905760e4815c84fb00bca0841c99afa1dcc607876f17c5068e367940e82bb057470a4193896a46b43d3419183220c5c55a419195660c8c55d4189958e1dc456541718f5a1d348d6416982d23822024c03f0091058622b81250eb60faa092c391071a1952048ce15012219146e540918246045c746404981224d1407093fd01a500ee22b8247009200ec2fc85f70655011e2058b7a8077012409285d5008e115c3078c0d073a091c905863702e20a8414d8b0f007602bc1f6839d08ae183c606829b161e482c12391b508420c0c0e4840b26ea4c3401b403b873a115c3078c0d00920a6c587920b024a05c412386370baa011c70490350ba602cc7ee816102d200ec18f85dd1462248438c86ef1282434201dc39d08ae183c606829b161e091c31b920b236a108401d802882d339fc17b8db8809304940238e0908ae091c024826109660ea49498753113e1d643ad8b21034606ac0b4901520ca05720b4c6310bc62be2024c1250baa091c02384570c1e30341ce920b206a18dc2a98127009216ac0b48171016a06240ff82171a6a0c9c5878a3102c217740fb87190dde053c0ca8a491b863d1c74185731a85062605a839d03b6062413d8019076e064c2ba417196f2146a0b4c553073a18dc0d481910346062405a82171a6a2c3c0fb4049824a482c12384570c1e30342ea8553024e043c1ce8637008e18c497181e3041634d429a8b0315f211cc35c816103ee06440ca819302e209f41fb864d0f56386470485f1206e0122092c4570c1e30341ce8247206a0a8c0b4814d00d2024c52a82e1015e02a4150829b27da2c3c18f8631070e04949ed91c90d2e1c64444856d0e950b860b4814d00d2024c52a810f0546011c70484570c1e30341ce8247241640d4197857f0b560c9c9f681db06ba0b9431c8fbb08e616d48a78643029e0e946d18f031d460b842a887c90fc250aa1d2cbf5079e36e46c388270aa242421bdcbf5079e36e46dd91891b0d0b960b48247073a115c3078c0d029a024c1518069065e0c9c0ed8019206a16ac9f6835d14aa482c04585fb050209ec1bd90eb05ca4cfc59f8b090ad60efc3d2437b848e0e7422b860f181a05a40a68093054601a419783272416076c00c90350bba482c7dd432f82d20534034809314aa0a8c1ce8247241650940f184b1070d01266dc80491b750a8e22b852082ef022c140416988ae14840238e0908ae183c606839d048e482c81a863702d205dc2e9829b1cc63f74587831f1462248448e831112460e9c3ca9041034b3bcc1964177848e0e7422b860f181a18dc05881771fae4b649104177848e) (q (ReplayFast.packedGroup 6 0x4963078419202d03a62b4815c803f30d46538cc11986007c66240e383562bf2028c3650c4e00ea01ec01d0036183c905824726464f1c3188441087a30342bf85990b56405c7ff80e304320a7c2b68061007a03a4075865322a2172c43081db057e1004028922281d7091c905801d04de130a074c2e11e5a031e7998db71e02007c79c403d91122d4401e80c681c7091c9e3801d0c1e18c480b80130ec21a34991843d241610142b48fad1f76419424e8bf117f212a45f940d38bd600ea063c3650075016631381d716f609e40fc802080af36cc04b8efc807b22245a88626807738246cb8ee91c1a3b7400fc02f20a5007600e801f00760a248a6403b88ae16f474e86ef0c1e3fd460685a1206a00ec3ff8751042617f48e586af244e300434b403b88ae183c2de8ff51d3a30342d091cd206a4b340f48b530f2a52a40b8821f0426126478f401fa492007630c8a990076007c192803d00ae115c38f8731003a135401f81a3206a1a5c240923a80af00ec21e9322809306a40da850e803f115c01e803f034600ec851843d206a183c123821918820a7c8da9323009209e40b585ab0e3e438434b801d003e412c07080d2803f007c86b403d88ae00ec01e8325002a068c00e843d206a46d4991839d0b561c7c23f403d807600f402b8049887a115c307824716d246d4606843318ee16ac1de82170091015e01e803b214610f481a84570c1e091c5b485bf236a4c8c1ce8c0d05ca31dc15185ab0e3e438404587610db6234c14088c50a8a075c0c8403d807a00ec021c43d236900f60218247007631dc01e4049a06a0ab416e90ef0c0a4f0201ec03d0b5a00ec21e84570c1e0ea41db9323073a2c3c38f92cd08164a7477988ad09320b1201ec247007a16ac2d6803b214640d422b804905760af415a90ef2782005420588ad093e1a3418485ad00ce10f463b85ab055e1b742fc932303ae015c2828b211c12151433584a280af102c4fa8545139e25fc18889ec809316b401d90a3007a010c2058c771f5a10f481a84570c1e4c8c1ce82e50e3e4384966929d002a22b424c8d35139e286c4f6895f14de1794749404388ae183c606403d96d200ee01e821900760f1c22b803d007e068c01d804900ae08640214057807a086402b84570c1e10cc02c4061856e0cac1968f431d71017670e8df302aa377a02cc03b04a201249fa803d215a16ac02b80e3206a0cbc22b803f034646a430783ad06da4c8c0b5890d06b6069202bc03d043200ec128804927ea038c01e84571f5a17e481a85ab065e017412890ad08ae00fc0d1860f00b21c849eb929d1de60b1424c83f1013200fc140816b00ae034a02ec29701d1010e128860f215a010c694801f2655016681a85ab065e0a7412881db06ca007c18586ff23f901262d5803d007e00ec210841d0c5241c402c804900ba15c406386e100bf0ecc16a405d8b56115c01f81a304a240d430783b51f5a03ac0308433019206d40d0805f00ba0fac16d82110eae0a92030c457007e068c03081d705b60d941b581a7032a06ac02f83eb02c208bc7f8406188ae00fc0d1812500c201740b0819b1f220fac2918198824b115c01f81a3035606c40cf836b06ce018c1f5831f1fe2058429180990a2d03ae10e8297075e03ac17740498c1e115c01d803d00b21754063812508660e5401f907108821074210857f034646a412882190766059c1378653252617143ab82c5253a126c04c852d063e11c40a784730092043c0dd81f19c4a2fd46b941bb888215fc0dd83a51c3106ee33584410581049601f907108821074128812482cf115c01f81a300c201740b093d909362bda092c457007e068c10c82790546412c24d94b30ffd031e01d803d007e41c43148457034646a412882b1055e4d6c14b83ad06ca0dac31c8131294d016607180c70c1e115c02c8433007a00fc83885ab034646a401d825104320a7431b932b25b20b1431c80e103ee50c40b540e38baa00f2064c0e300a24b647c840c780b20eb401d4059807601642b48e9b0ad5016601e821900b200ec01e80c9007e41c4220842108ae068c128828104f20a8c8258125018e031402b83f4824b094401f90710c52115c0d191a9053a49dca188637294e02d202cc0c9007600f4210803f08ae183c0b382db20b60fc41fb805900b604940dd416781ca2262064c629007a00fc01d8251052e0dac064856b03564fca064c03d007618a4128829706ca0abc15882b3007e41c422b81a3019200f401d8297043a3eb4074c0e905dd03263d483030df650c418540b7816e1e143c58aea816f2b1c3be8ac8808713745a0404191123f040f1403d807a00ec81a84570c1e482c1ce8c0d00820db48da929d0b56125c0ec801502cd010601e839d0086010422b860f181a482c01d8251206a02dc5cc863127c61ccc3908697092e15c4211840b059d02de210803d073a010c020803b0c5202dc06483b30ae1032615184570c1e30341ce82510c6e0c8a05bc39d2416094422b840b016e4a4c44581d7031902de1d884570c1e30341288261016e06ac0d8836b0a060a5c82540b785022e5c0e581f08087115c3078c0d00ce11048fe8321175646d2020c03b007a115c3078c0d073a482c81a804106da46d494e85ab092e076400a8594808300ec01e839d00820a8c22b860f181a482c12890350086) (ReplayFast.packedGroup 6 0x3834704853b1dd100868e390cf0b46040a00fc013003a183c1018619003600744c9803d0afe091c90580130e321cb4395870300864a9c10c827904c2097c436801f00764a740308401200607bc010816100bd01867948f351dfa36cc79784c7005e14ec0918bc88087186400d801d132600f42bf82472416004c396872b080a010c0e581d702da2f744368061013210a400f803b01a634d459080c5068e038c04540998c32006c00e8993007a004c396804302da2f740eb920b080a15fc123872b0c1e042c329406180260074021816d17ba075c90584050c32006c4c9803d0afe091c396872b0f22042c3284043803600749058057080a15fc1238619132600f4009872d0e5609e40bb900b04c2097c01d806110da400c9ba805e8027186400d801d132600f400988750086019c220887b23fe0d6c0d4920b24be46d413b84050afe02640b383bd031a0ac40104043a416186400d801d132600f4021843d002621d409291b50c32006c00e8993007a10040ae8056824b010c21e91b50c32006c00e8993007a010c38f8013121a183c80b842910ea027c0bd85ed024905ee30c8993080a015c03ad00b00422dec94e809500e9059e30785990b5618a40ec4043808611640098619003600744c9803d0c1e091c2198c0d02ce08642ea80eb074e194c8a881da82cf010c30c801b003a264c01e801310ea101402b815d261a09dc397415d8c1e16642d5862903b2286c2f285d912be05b450b40438026186400d801d132600f43078247008608642ea8125232a078c21983a6824b086412380130c32006c00e8993007a15fc04c92cd074e076c8a88651016603aa021c2470026186400d801d132600f4307840500ae010c8ca8125086609ac7f540438026186400d801d132600f404c92cd0086027e0b6826b0ca1010e00e860f0c32006c4c9803d002602649669017085216ac02b8405048e21d40b3802116f60ec415f81c503f6097c2d1873d03b6222c04f868d0391004e02180130f9d010e90580130086004c00d801d048e057410c938903c6454444489a300ad057600e8405048e004c30c801b132600f402b812513621394813867f0d16061c39e412583c6222498640cb8882515a009c619003600744c9803d0c1e16642d685ab0c52004c0ec8199019626c40b68219080a286c4f280568197186400d801d132600f431585990b56004c0cc85ad04f2097c200819080c3007400d8279053e097c202817a8027186400d801d132600f431585ad0026086413c825f08020182059cca7198233146488c35005e4ef2030c21924be16b40c840138b5a15fc00e801b0166063430c801b003a264c01e85ad080a02cc09289b102da018438f820b0c1e032c15d82bd0026011494e842902b901862b6806117ae2fdc5fc85d90f163cf2092c0b30b5a007420286190036264c01e862b0afe09e4130825f20060494436818d0042222402f8e06831b3ca46a08f351dfa11ec7584125803600745b4856d00c22dd471640b38166082c00e816d0c32006c4c9803d136216b44fc8057080a183c06582bb057a004c13080450852194416d86ef012a4a72065c01d02da4b34065410b84da034a065c65104da02de56985d915a102ce00d801d0b5a27e4202819480bf0c3c2e785db17a60c5c5e1403d803a183c01e845900be1d4480b818c80bf4c8c0c68421007a0074092875b0d9602cc3ab929d00be02dc31685990872116430780eb0ca6454443081db069e100491140b3a646063400e803d08b202dc08581250eae1b2c31685990882107420491cf0dc6006c0c8816704be222c13d81a9033a06bc29680ed019602ca085c60f048e09ac10591d50c6102de01e8459003a183c05b87510f521e9c80b8ef30c9e15849ba93110c5e172c210867f02162c245839332814f029c99840b7831a00742d68401016d06663078067088207620cac24704f2097c0c8cfad02f7008402b415d812a0b6a05bc03d08b2183c606817b003a16642d581d50396408c0eb816d202e004c96786530eae108469a826d06ae02dc1df815c816f227c31380b71c2905ee0bd818d848e18c20bdc2471f5a4b3c22091cf003a006c02b827904be00820b8c1c50c71026615c83850702138a01ec2470079017e10e81cb07be084201ec03d0c1e4f1c6068631003a4b3c092874d253a004c210809900be0ee4075910b0ca602f604a85a280bf007401e8631259e049402f889f0c1e4f1c60680990e9a4a740098441084215fc8bc8c77003600ec3138095053602f20b0c2e3012a02f6885831e80bf00f430793c7181a026414f82190c6200749678125088245e463b801b01b2193402f8797058210045ba833d017905761859276813300f430793c7181a18c400e92cf024a1d3494e801308821084a0a917918ee006c202816102ba227c04c81770f32059e202805701162a5204cc1cb1a6a075c1ab8099018a508c058415d8c1e4f1c60692cf08821084318857f282a45e463b801d00360ecc0bb81cb1a6a075c1ab8347013203141b58471021e022c2398ac314ee2a440ae817b1d41058600e803d0c624b3c0928161113e006c30791790882015c1dd84050afe31dc028803b26ea01620b0c01b003a183c01e9179259e110402b83bb080a4f1c31881250026118c0c694d304be4dd4010415d87aa0dec6d88c371b5d))))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc20580b6808f091c21e86330c22465439882a92362004c953810100ae3ddc05a40258082008c8d880370e621c7c1238013008e21d404881010816009413b93b1016d00962cc843d048e009454a900b111606a487782292539011e020802300b61cdc8d88037048e004c95380591c7e040402381d708163854187866104763762023c247254e46c400982790816009201bc041048e004c0288875018a46540418047019209dc01b840b0e5d032643a80c7006d0316020805110ea0ea401187310e6e1c7c1238013203e02440238e09018a09dc0eb8600818b00dc2058e090b32004c54a900b036a06a432f80d121de42246e081171d0102461d4808904320314306827a80a30104011843d048e004c80f92a700b2062402886330c22011c0488f77006e02d620584e48123032c01b4057a54e032c0ee840b2686015a028c013048e01649538737203e016c0238e0900a209e40eb8b210a0a432a028c01300b2102c028803680b71cdc38f8fe310da04b426d82bd2111011e00980468047091c0098041203e016c72f809122f21bc48bd83b1009238fc0098041203e016c72f80910b5a091c8bc86f10c2245ec1d88049232a490400083c71eee008c761917a80474f8c1a8834b25c6078401180b5020e0c2c15e90c8816b082c1c493db06160fdc0ad8ccd1a69020e0448219016a020a063c0fb134503161d483b70112031a02dc05b0026486471f405b8026010480f80c901c615a4123919510ea0ea41db83b1002603145248277033a06a40f191c72022077434285f51faa016a071c041019221d41d883450026407c80a86f3008e038c0d681a1036a04240b48a8b0ee22a3a071c0c5033a06a4084816901a317843c4877716c9032e13c92ef134503260208013203e091c02480599362354481040498ad2432a023c66b0cc6374404b8f1c808349240238c9b237e004c0208047087a091c31894150b5601245a8805908024d0405b805680b3011c21e82470082505402486310b324f1c1d483b71462004c02c840b016b0ea401f90a70346032202cce75161e032c1f992ef04f50106023843d240e004c12392a70c6218f431a85ad0b5602d420280411c2a1b6c068805902010346309830507124214a42404180820cc205ac047087a091c31a86310b5a004c31e9415278e4a9c90380410662385420580b504f2009408040b5a762075c1f78c090c4e4994096948480a309b4012404780a2011c43d81a923fd011e00980510ec6011c12386310b5a16ac9a08b5100b602d2063c2190192456205ac2470c6216b42bf80b51c7e000406340b58ad2031202dc277011210145bd805680a327e41238047240e18c42d692a7080a010400993410afe015c5bd81d701d21d9402886270002382202bc057000200da023c9f9048e011c8d4803f00264f1c31885ab0112502c83093b103ae016c05a4047848e4f1c31885ad008e102c73a40478c6216649e380470026034451883a90195034631885990b5a4f1c0098047076e0ea4587840b07e60fc4977905b04f60ea41db8a310c6216b49e3819d035217d2023c013008e1b24365833119ae33b43308cee808f091c02340b587ee416ca0980b48123478472f40478c6216ac2d692070026011c81e81d701220cc43b2862703da15a417040918c6215fc70a832903e1011e95386310b5616642d6801304f20e3c9778091055e1b7419880470201024600986310b3209e4977838f146216aca0a920701a20cc407185990b5a0f140488a9b0201038e0518a5504c5034e09d80e507cd034688a86dc8197072c10b8f771a6a0d1c78f40c583a22b843b88adc817b521417240258ba20092059cc650be5027e2c88ec480833eb402040998f0a0a8204ac17d05a501d61ff821480c31b3c076405f888e1322021c5990b6100f615c857880770f5c8b7402780d20d0200ec54d15dd004e90580128037472c7ce821f03c5004e009801b003a174486e84e880434a840c2401f9c1a30dc70440138c32006c00e8993007a004c38c872d0e56183c905801f00ce032c4fc925f07c615fc202818d004e01d443a8020804f482c00e801f24be101443d86190036264c01e80130e561cb41f1860f0196019c0e5816d04da2f740f586511a6a141c0f480428043006c00e801f24be482c30c8993007a004c395872d07c627e430780cb0afe063420291ff00ce091c38c827900ea402c130825f0f3a1e44013929d10da405c5ba842506ba017c05782e3012a11c482580d1063d007e1238619003600744c9803d0026183c00f879500424654327929322a209ac0ee40218026007c1dd8619003600744c9803d0f2a21d490587190c1e15fc1019017013e10a40bd80b30026186400d801d132600f43ca860f202e10a41dc83ab0e324a74075910b017a194200fc0130c1e091c00f9195236a10849058619003600744c9803d0e4a00ec25687510c9e45449c4840500ae00841368b070e5d00ee0098247003e46549058619003600744c9803d0e5a1cac381803b04324e248a88e9d0a0e268c0308eec8077004c3078247003e46546068619003600744c9803d236a1084905840500ae008401d84e50e5e454413686550ea607a469a8043818a0d1c57e403b8c1e186400d801d132600f4009872d0e3216d4123872b0f3a1e44949826d15462af45618acd0622) (ReplayFast.packedGroup 6 0x1fcc08f8c5b00ca0634703405780ae310c3338de9044619a46f7405789ce015c186805908ee0644835405780ae016408f8c4b16b90166333866900b1015e04581990cd2199c02b819b989e3054707405788ae139c2a6819b07f239d402b8acc833741ac871884717261f243f08dfd1c96024c09880db24ba31120ccc4e7184e357c6b0855502622a2433380571ad901666138d6d044635ca02bc2230ae1000e21d92ad073a015c02c805d000210ec03080031cb232040bbc24d16ed000e00980031c9a2e248589370800705e40098c7b0aaa03bc0bb885510b23e3c3de849100064a3a0bbc06708760c8422b811521a605dc1e5405980b2015a0bbc473247a44c202cc0591c0215540008e310cce05e472a8e1307f2104202cc39d02ee061402c8e6e82ef00040bb86671dd638b20bbc1150aaa132c1ce80590cce05e470785c910be1fcc4259303081e0bd411e87f480af0e7402b8177032f37b40098dea82ef32340ca801302ee37fa0cacc931cb105de21d80131c2231ec090927308e6122c24182eb186e3932030ce31002638ba02ecdff0026380202cc3f91f02164c586843b00ce1b5402c832100c1015e02b8ddb0aaa000402e84110cce37841fc8de880bb05e46ee4057848a265a00cc057003201740bb844b1bbe38140c0ca29260505de32e82551c41017632e8c931c41006600c8d0a809f0bd464e401980ba015ca2e804f1c4605dc00c402789c211640139245083e227c327405589c2422c02a943082ef11640008e170cce387c3348e2522ea009a02ac055055500660008e171be6377c2aa84cb022a182400c8e050b920bd411e8c9c8033116427381771c3e086c2de814528762fa490b80190b4a14a20bbc619095d04d60008e16809f013c02ece2300263882027c17700ba04d40c084491c0a013c6f94181826a139c7538e0d0aaa0914090823d0ad604bc5944135826a4c7c20e80b680bb377c3048e1d00ba11246f9811522121f745c44177825204fc6ef8e1d089238140b4c23d040d059e8718847275d05862248e251f16387202bc1671ac6342c0b481730116058410d80570c76197471082470b424ae41cc827a80af015c0ca416182ee0584711416982d2112c0c38e0482d300ac0b48195002645349248ead1dca0a443818123150e4c3c0c041959706381471081232106064687188470f921fcc0c6d3030313117487e418782463daa0b4ce1f00ae12ba0b3c39d1ac605a40b3817b1a15059e0b481730116061c69e80131a7619a43338166830f05a408f81730116090c69987c90fc2388c0bb821b05020e5487b417d8cce369a0bdc44b1b3d05a612184e702d2361490383b10e063b0c37a817b270605f46d38187002619846d5418785ae369a0b4cdf30486139c90383b10e063b0c37a817b270605f40b48d390cce34ec0098e9b085a34f20b4c1690896061c981417d848605f20c3c84721c64f446ef417b8002139c86393ef02f616e477d4169a40e090c1d88ec30dea139c9c1816902fb086c344920d01b21ce20bdc06927de024ca1882fb14aa0bcc5814169a40e1c0c0b48177802605b62578e1e82d300ac73d84cb02322a120b3cd3f213634e20b0c6611c3d057614e8fd726b2498c96c93fd058902de05b9358826f0dfc1c1942c824b1384976410d8f663e3c60d410b88921562084c0011df1041e1ff82210b4e4eac30191cb166a328a081c4491ad504063338e1e81f74b8406340ed8e7e0bfc39c40eb800238a2074c43722ce4cb2073c0e52679038e2b3810c81a3452c31240cb8a82533a064cb0f0b820fca063c0011ac9031626d8137210a02de93193b9286102d62268fec81670d846f54099800238ba048c37910a5023e09192bd032d020e26385390e1a13ca02dc7431d9101661fc85bd08ae464c36a40499eda47b2020c7411fb616bc85b4037a3860f5c21840258476413a011c0230026009471b402380822dfc009803700b2010402d802300923824041865f012e359a041c39b0a96370408e92f10f921f84a15814f02aa4c1a024c7670026152c02487450ade10f43b3824b0c7a1cdca0a93bf0a12304c35e877d01324a34608404984960122020c05b00b200dc04180230ece15b40478e35049a1d9c00984410c7a0f04704839b0a96131c090844510aa01043a2845117ce1ebc3208bb304de2b82047c05b00b200dc0418e091c6a023c1e081210e124262047c54b00263d146e084c702421c2417b408384aa016c02c80370082197c6b383c11c6a38e408f82a70e06426202dc0371c31016601180371bed014637b875d0df20b6201bc05900a22dfc01b40598046014400986631c02198c02c84490a8e117c42388571c8e4164709405984aa35c202bc0131c45014e12580b280a3198c00984d91c4501260098cd3016500de0098036808f039c6ae4041802638f201bc6631ae100963318e4e804703cc3b3801b93f2091c01185a104364534047801b256e009409e8ef71cd1009612385a1087a490495c813d1cd212040d8850a8037008c2d0821b011e0104123920d0b8e010401182470b42453400985d1004a006c0294025843648341d883a92032077477b81c504c609ec0d4848d2375006e01182470b42004c020901f00360122011c2470082004c011843d0e6246c401b8025055246543198611008e020c08080c704ee)) (q (ReplayFast.packedGroup 6 0x395c40f81e5029e44ac087818a82cf135421b84871fca05ec0a485110b361cd2012c39d00ae00ac0098157004a428463d8e4d18161124827823b02ce3842012c39d00ae055c85086670049059e5fe8723240d00961ce80570056009472541578026128202cc0071ac600de01b80c680a706346b74037873a004c02c8d6e800f001c00180371c46055c70d8c530cba014c71041578896358c6f98e05023a399201bc0071c4600dc0038d630cc2083a01bc39d0006001c7118e1b1ac6135c0158247256a086c8a692490b42381414887030e56471c987801b25fa377a012ce77221d001e001800701d600540008e311c5e19848ec8e2c802b00040124007800e000c1ce8015034e06d401b91b11cb100de7b6802b0896059c0ab844b005611540ce93d503461cdc8818fe5029200da0cec23b0339055e82781570395069e0d38c668353199c72a41a38346312c0188e96834f19743338f6d1ca900561ce8015034e12aa00acd691ade2d34850808b0029032e0af942e802b3f94243817b09aa10dc22a81ad171e16a42cb82c31d0e47a418d8697002a236c476871f035612a425b85090292237c45b85231d6642ba003c003000e47b407540258cba38c2003c003073a009400380cb0cba393a065c02b0216032a003c007034f19743338f6d1ba1001e0d39205000d069e08584ab0cba00ac77a8f5704820d7a012c025036a069c7b681d0834f092c9e293bf084e06a40a48b46804b06d40dd81c51eda3844015810b004a069c33085411ec907460b38e58838b2d3408581c5039713bc0e4c6610cd639720e2c02b02ae3dc43958157086e18c49e38635282a06a4288810f209906ee0dd8dd50cc23db46e741bb969a012a0d4c1a9090906d67228b4d0363391c3308e42835f1d944ed872d06cd055e29b872b02ae46ac5998485233906b624380ba835714441cf81a321dd06a61eb8e74834f15047b141a5881e013e08a84cb047a013a00cc1210236376a001c0030032007a0cfccf719e605a467f40118232132c008401f8002343200cc003003e0062008c60b04760bd40089402830f060402b81868303004c68b401f873a007c0c08d1900ae345c0c3c6671a29060e3338cfc8303004c68c40af95e607ca048c91f173216a48f4402184961cb4129836a803f197468b8b4d0cc23452001c019000602440bc839d0042024432e818315ce067c2aa818106fa02bc00f4181889638440c08dea815f115421d92c9048a16b472f8187015e4b8c0d1401f8896397c239845f003e30dc42291111bcd067e2258df10302376a0c3c24d0876019c22a82651312122c24191e924b618ca0c1cae70876324c097809324e637fc7088473024230dc726845509c20c4a048c65d012105ee241923c8123008404881830b6502460bd8021089602440c3819d8cc2383a048c44b169a02420c1cb4d1add05ee32e920502ce18ec33084ef0e5a46fa0b3c6611ca5024601585771c21008632e844b02ce05ec0108409239e0242010c001013235942cf824d23fe4f2c318810f08e61c0c010417b800205ec8d08d6482f72b9c6da416782f60e740c2816701224ebc42390e320d6048c000840927a2218c21c83db1dce165c23984830306431c7068cc50b15060e2d48439000218ec28a845b18b647a461b81830232218a0b3c09902ce420c11c859f087200041ce90290906122c62d927e81230004615405780ae02420c8c1191791024622b83f91cea02420c4c53b26e2283ca43405788b20fe436a85bd1cea126c24b83790c9e3fd43ab8213223217fa001c01900ae000c1ce8001032201840c48d711cb206745a68e54833b320472c800100c206747278b93108e438c8358123012a384a0cec54d005632048638ded099604649e88bc90f9a1c0c833866b08e63974814923d077615943d4874f24b506260098d6f033a0624729419d802631ec2a6819d1c9a2e4c42390e327a241ac6f5812300ca38420cec02b0026431c6f584cb02322f243818b1d1f55064600081911ae238c4015854d0cce39541fc819d1c9e1124a67419da18e37b42658119034219a47098e5d027647d20c8c39d033a199c0cf81910892017c0c48e4a81230fe41118090833f0644000854d0a2a00ac20686690342067c08c8bc90e062c7471981891cad067e0cf858283430904047419fa40a31cc0328de8833b000402c8d648337090c1f341998e061c1428040578006022c02b805d0aaa06646b88e591a66047c3e6906708e6397a0ccc555002635bc63a8c79005634cc08f87cb0f8e1f2487187b30f7a1f84423930301b635ec87b90bf081e062c005803500660e541b882d103fe0a0412e921c83130fe40c44191805608fc5d141898b7a169c10d85fe80af000c1ce8057099606246b88e01005604642aa8bc90e1a199c70992051ca906261ce800300ae132c00081891aca079c015811917921c347038667240a38b20c4c39d0006015c02c93d10f921fcc3e587b30f86046426580ef0116139c11f86690322053445e86670336062420b41919f1e0e7400180570996022c12188c7240a0a7454e86671cae37f41d98f6f18361554869938b1541013e0278406831b199c6b640578002015c6b88ded1c0238c42aa8d330f921fcc3338e5507f2320403293ab0806384a02bc00100ae35940c28de1000234cc87188470f92) (q (ReplayFast.packedGroup 6 0x9c6b78d6b277e35842e68046804f35ac6af81030cce35b410d802d265e211c41183d108e61fc474b800b019a358411e86090b9a08d4a4b8d5c804b0f340128d6f0026012c0118d730e564922012cd6b020618240008d65184e0f042a0845f108a50242098d5c803f0024001801f011a025c0098b910391007e00f800900060e746b780251abe004c1468d71005a4cd4423882307a211cc5c78512804b35bc0128013009500960638d6f002635bc2e88563087a309c01285a124924e4c12380c122c649fc38f84971261007e0018039031a000c01c801f0002359432e8d711abe022c004839d0b7a156c06d86691ae6158440f8751004e29e47e287aa804f207c0f28f8b17ba13aa00fc0090cba000c01c839d031a00e46b885630a4a19a46b940158c12013a004c01f002a000c1ce80090152004c016802727d63932013c013004e51746ff802d079a007412280130c76043c090811500f2384402a8196804f004ca3b8e4d000218ec03085bd08ae00b42a6801d004e043c02e8087255a016420f8ff500a502a6004801f002a000c1e080a9015e035c2c281091c95035e01690530cce392a057c00328ba00b47378013079a0074333810f024204548b98e0f00aa37a2054c001078202a40578e2b00be1462057c0a928ba00b422b85bd067a009c9f58dfa81535174054818503ce0914000802d08f2007489f8c6f0cd2048408a87031c66381c6f0829d076603fc84f40a988b2517401685bd01520074334810f1c0645d496440a98aaa009e89f9123020a009c9db4053883e106460685bd20fa193c12f8267160606f429381b68013007c00a80090005009e018934a80130004714845700263914016945d1bf20024720847b265e1524333857f108e212472188230f7a086c2de824507a22b940f1847307ee15ac7da80a901b62bd2004c0131c8a0f240098e4528ba37e4029840d048a00047148457005a086c2de855b01b602bc005803100120fdc24787f708e6009c0a29216804f382c013823d1bca0bd408990ed01f902be06d915d276e15fc3df90cf0bfa20fc9b54053800238a422b80131c8a00b43338e43043616f42ad93351d2e036c42388490062208c41e83f707a6123c2bf8648803f014c00a8003073a007c05740c3a6e24aac6fd40af82164afa00fc02d003e02bc72c89f91c02065412a837d003902be0d4945d1c0232040338245043619a472e80d7021e048408a92c91c2637b420e949101b2427c0499263018602ba06bc02d0039014e029801500060f047238e4101ae37e4997884518ce391430594091926379206bc65d028d014e00180150362055c1ce8c670002014c0168e4718d237e47148e4508aa110412686631c9211b42ad8681092e117c74b88470062208c1fb83f107a217a423980d682af319c0a3c9f91c89014e2258e46802b000c00a8013011a014a084c4490a310416016945a80a7000c0848105000600540098d6900a6004c6b780011aca116401685bd1abe12e42aa847901b610345e787f70c3a123c2bd915c820b000c08281099ad2040c95f41059ad2005400180131ade153423c913f033231ba035c2f50476306a012c2471ada41b410d92b922fe09ea00ac015000600b4012806b011a391c123810500ba155408f8d9f17ea10342bf8b110c61041601692bf0216431c1028dec80d70094001802d051a12ea012c00300fa000c6b4801f88964afa00ac00300720a34016865d0975001e21f8067062a185422b814125be158c82b878106b2125c0f240038006001c6854003800e007c003839d030e0e740038003002a3db403591b1004901ae7b686191aa63462012cd531aad005600a80131a92015c3338d46802b00546a48d4b169a48e200ac65d1a95001e0018007002a009409a839d00d6004c00082711e6101ae1ce800101d606cc3338e2c804b00540098007000600947108003000e00540128101000e0e740018015004a386c00985bd087e115c0338809028e46f40a5827304d23cdc0f58651085e185c2c7833524c2188c3c98104804b009403580131c8900961ce802500d710ec962402580ae0f2200ac0070006009400a810900d6055a00ac0eb000200540b38f3f1992074a0b3c0011c5e321c0b0c6611c5900960038003004a01ac70d8157828e47fc710406ba92a01aa02cc08722a5009601281b5028e3db48ff81d0804b00946338f6d00b2052c526865d1c2637b42e68e4e80b301ec0fe402588aa11846334007804a000400380131c42385c0ab800700b20094080802b0b7a37cc2ad823f221e413c3e587c70f661ef46bd8669001652fc0b041578006001c02c80251c36004c1ce816d00263884015910f21c6211c3348b93059a3892012c0590002001c0098003004a055c045818501d638bc11f855b00260004717802b0c76420c82787cb0f8e112402f87b30f7a35ec334800b006a38cc93687510ac21fe457041578006001c02c802501d6418c001800700b2009407580010056004c1ce8e2f0f8a004c0008e2f0cd22e4c71982951c550096009839d00ae00940ab818b1bfe394c0ce823b1c22059c726863f018a37aa0b3cc7b02cd067606d855b0056004c841904f0f8e11243de883d1c9a42fc33585e51cb610d4260418b80ae10dc3338dfd047e036c2ad802b2106413c3e387c9089220f43f08e4b0cd2) (ReplayFast.packedGroup 6 0x155427384c125561b4420693e705a9002600191a3009e006431d8008802f02241d8943f027603940b18017235d00760278019002618ec722801d0011013e02a9205000600644f0805500a6013c27382430432199c63980011c5a19a41fd803f08ae22b4a568e5720ea009c94b803a80a7000c333801900a64b8492a8e428077170c1d980d90c9a1eac01d82d480ab00dc00180190026015497080630cce4c84707800307f6048c38680710f961f24304887d0fe618942a6857f253213ea031c055003a000c00c92e10791015601b80030032014c00086671c0e38b411f8075030a079c0ac840d011d014e07580010006199c8628e2c80771c7424b856a802f005c14c403780064ea401b8018803b49540014019803a00ec000805323620062029c053003a3122029c003218a006200ec00324aa006600c801d0c32002400c801d0002000c8fc8160804300842b4404f8432090c069401d803a006401dc0011c61007632e80990033000c8d4805300320744001915f003a000c02980192352391200ec00300a600648d48dff00a6000c0278239003200ec02a824323522ba403887c7107a15540e883fb007e11541f8848f0039015600191a91add014e8d180028033006432e800322be06a201dc3fb010a3e0401d8b0c80331974723865d1c02013c11c80190cba090c04f80710f8e20f43338e550aaa169c02940198cba000c00c8d7080a7000c1fd8f8508420f7401f845507e2123c83a8219014e00a400e8fd4809f000c1fd803f08aa086491180270b4e4d0c0ed80ad06661084183402787f63cec1ee401fa08600a200ec3fb0442169c9d593690c0611cc25f401b8a9a156c6c4401987f600fc22a907500ce3e0458693b100c602ac05081cf20bd002600080608007000c00c801d0296013c004801b1a263444263801f004e345c1e0938f0185013e00480011a1a013c0048019003a34640138d170cd2199c68d8d1522ea3672027c65d004e002468b404389b601a4099809324c6295496188a31fce0b12013c01d04aa0062010c24b035e1cb428e8b988037006409f801a803f1124689401b80320024001839d004e01ec00f824b00361cdc2c093d50085006e00d8cf91a02431c043401b8256431c12583b1035e025c2e880210035009e00180090032009c03d801f02861cdc9ea824b0ebe010e08580790086211c7cd8cf08087198422f8d4f0a8e356a013c009000601ec0048003003e0064004800300a604ec344804f0b12092c017807d1a96315c8168ace803f02349198d0080330064a4a801d803a002403d8002803b000c004804319e100660048d110012000c01380190302528c68940198012007400c801f004e341c684809309c204bc935845907d204840c0870d151a01dc11e8b30804f002402a80191926007e00e80090006009c67c801f002601fa00fccf91a62349c00f8d4a804f0024001802700f733c4035c0130119009e00e80090006009c0218cf6804f000c0048cf1004e048485c402799ea00bc013401980123444004801d0032004c6838d1700d634142aa801480d7002468440198012341400480550012007403580191a12341c68c824d0996155422586612222215427b87030c62168468a406b803a00240018d11003201ec009806b011a33d203dc01900f501fe01c8d4880d701ac67980391a4101ae2aa806b19ee067c0d28cfe80d700bc978803925461f2c3e18e110f663e3c035407b80f601fc6798d23005e112c951407f8aaa01fc6808d37005e4bc417a823b25461f2c08687c280ff0f04225845f08de211a03dccf51a5634942ce8dda80ab535468b4019803234c469381131a3d006600c836f1a49010e03e8d18803b0024001801d00860154094807b011a33fc234812d0776159c26d924724c6450a03dc4db025a47cc03c801301b901e61e6809700f1015600e807b00123424021801d0012000c1ce8cf100aa0234123823b191215fc8b1801a80ab045c6824043803a13542b18055008604b40af80cb25fa056c04d889f04b214c429784272039015600e8009073a015464d807f000e530a02ac0090006015467b801300fa34da021c01d00f6000c021801d00120e7414381830ac61974680852508d1010e00e807b003a0024001839d0086023467f4043887a004c2b184d5079a04f462c921520ae120438f8fe3048e02bc2138455272602a458580430d2d02be123843d09aa41fc067939305b2102c4bf8927063a273a054c00118410076a2e801c80ab398467b401d8006002400e808d19e100764fc80030012007400990c700aa33e46808087844a33ea03cc0231a050156009809700aa19846a581231a6d0156978807d21c6352ca4d8d4e803b00240018013003a014e679807d1a450076009805300aa3404017801c80ab01f4678405385be046408d8cf6809f025c67e401d803a352a025c4790a9a132c1e0870d0236366c30d8bc4808f019c097935300f2107405f402782460072012c2f5047a306a00fc23b0929002600f8245003e46f40044007887e050482b92df0ac61354033845920fe0d6400385ee803f0024001801f004a023404b80130216009c023807d1c024cbc2a4884720a2438c11c92f11f36047439b8e12808f004c3308e4e804f0234009810b012e174407181ca804b007c00480031ad600946af847b0afe)))) (q (q (ReplayFast.packedGroup 6 0x181c03e8037018201840378093273e0bfc1fc80c32192106c2dd8f850832107c2be40c387f2049c049913307b24b0c5818419019103060918b62816f00fc00890c70096021c004805d00ca131c29c80611cbe048c23984f5230a217a008c0870012014c05b89d30086004400bc659003900460298087001202dc8d18037089e01541ce805d007e005c0088060816f00fc02a8027005602cc00e80b700c202fe32c9205008502de303811909961964386824100ea010c3e587c30f9221f4a3d87f30c4a00dc05b84f881730fe494c40b380420e7402e8e5f090647a48f140878012016c04680bf007e016c00480b9007e014c04390c700961144263805b004e182c05940bf801200fc02a81192172016a05cd2d1009d02de239857f228d02d603a8fa70b9102ce1e08837227d02be2a890ba815b182406840ab847e3dbc28640a9823a096a053c0f302760ec406f819b0372058c69a4025804a05a2050c7f510fe189204fc6b701d90276265811b25f5001e0a58006813302241dd80f3043209fc88683631001006e10c84590ea2006c04c409b85ea0182023c149019a0a7412183e709123f5c96c80e1008d010618c80408133193c8a885a3226e077a048c41f0c2e185486490b6811f09040478fa726b9023e08e8551185a129c854408781120a4c9a7407f826202da03ec3c3016901de7d8807680f7048419c40218b52122c814401782760ec404480170042039a03cc439012101de44491e1017101d6120807280df1964021400180020b9a031c00108a501860008e0880bf0004630405d8002318a02dc0011c3101560008de280a7000471e404f800237da025c0011c6d010e0008e38807f000471a403d8002317201bc0011c4d009e0008d0e803b000471d4019800238fa004c0011acd000e01b8219163217b2000c003007e0004031400380be0006013801d0ba2025c001801d001200f428a80431c36182c00c80011c2e0ff42b581888033007400c80130b6e000a01ec03d004e00fe98c801c807b002470e80011c2e00f470d804f003a006400183fd007e11541f985c10b760fc424b849b0012314c013844b0c3201bc0258fc30eaa064c36b85e723d21a5c5cc871909be381438080110602377a01ec003003a00240008e1707fa00fc62980190c3201bc01e804f8cc63892013c05b0086009c00e80190006497c6b58d6900a6110c3819248804f010c013855b00b6112c00e80190006497c1138d6900024aac6b2884908aa30bc41e83e501aa123c02a40278032000c92f8d5f0112009a021c01d00324e6c001401d80ea013c00c80130c320024711802f003a391c021942100b9010e0018037003a01d402780190012000c0098e471902388c200854d08f22d9c1658dec803b006402780750c32007402e804f003218640008061002632040048e2300de156c03b810b20aa117c23988470086438c5ec819680ef013c00c80090026388c5c881ca803b007400c8013039501d602780638032004c001925f1ae1017e00c80130012388a02dc0190012000c92f8d6280a711e46b4404f80320024001925f0459009e00c800300260a4c10c80268097000c11383fd007e006430c806f08aa0f941f9849b092e16ec7e182c50db2180c1a18192803b445c0014019803a023400c4047853a2ffc0a482fc8033000c00e80191ade011c122868f1c2243640598e44808f35bc04284cc807b11541f990e707e100760048e210033006401c8001003a0024001810125c21974711401d8012385a00cc003007a007400c808500b61334025800308fa10fc042851f009e011c714404f80060214122851f030a15240299295021e013c141857f152e37740aa9274808f000c042851f030a012c23e843f1c1603e40238de480b7517401e404b800611f421f80850a3e017c0048e1d1c82013c6f384cd00963832029c003010a147c0048134809f0a14001403d803a000c32e80fb1ae100ee098815c803b006400e818d000651743339295045600ec224800308fa10fc04283c1008e390ca228de88077000c23e843f252a02147a9805b00023cd401f90a70ad602ac56c402780120e5c001401d803200ec00e800300120214013945d067a15ac94a8245021e2a9422f884710ae386c01e8621041100f60048e1c804f00242248e1c803b1a3c00140198032000c042945d10e2107420c9295048a019c86c8219144a0b0c14180a3050209ec1c081cd214e027418f80ab02e1006e130803d17b90066027801d0032014c013801b0006031c22a92e107ca4da4146848f01aa4d2202ac4790979009e000802680a70024106404f8002000c0048da100764b840b7403b801205f200ec00100060074a238d64804f000c6d792e10955007600e80030112006410c803b0676009c01f8001001236cc278828b0a9a11e4637403b8002000c6d78037807e0cea013c009000604ec01382f32209009e5128016803b00246b1401980061a3c00180190012031c970820c8033000c34784a480130064009800313c2013c00e84e718f600246ff80011c5e0fec01f92e108ae22b47299075006e384410c89ff0486488c01385af161200ec72d80f50ab900de00180190026013c01b80091bfe0004717803f07f622b4247801d0aaa047c91180d504764d743e387c921c620f43f087f3108e063c1ca839b1cb6) (ReplayFast.packedGroup 6 0x4c11e801c802b018409085570036004c00e8705003e00540048d3300562f2412080b50f961f24262805510261f84049807a802b01841cd81210aae05cc00d8013003a1c143b384e7002a0154049812f16b22d142b684e1026e491499f833f0161005600d8013002a0072000c05300e2000400b404d8056420c0368241009a0182000c053003600c4004800700d200fc0388007009e174400f80db2362016c2058b9114ee00049a340718036014c01f803100860024038801d012e476402d407180a6006c0188009007e012630c804780860234024805a807743d401b4027824614e45b140118996009c004802b0321001e03e803b28ba002400381190006009c015805d09ce0044009801d220e1f2c3e187c90f663e3c3f980250a9e018400c9207076215941d187291612029a01dc03b28ba002400381190006009c01584e70022004c00e91070f961f0c3d98f8f004a4814030403ba8ba002400384e700b60a1c00e8013010d001e01f8007007e01c401f84d500762e3c8f993d508e6043c03090a1047609f402d403b807e00ec003c009008e0e74018800700a500ee01d801d00f201f6863805480f3428402d93d500c208ec2b184d5022e14ac13e403b807601ce32d8018807700ec038c01d214201be143805a80d3000c0454059a6ba3e9c96d4047806200ee0098052806301bc017d495007d00a6090855117dd007e00180268037139c008400d915e1fec59d400580aa013c01f8551009615ac0b581551525000e001801d0166016c001801d002600c4004803b00224de40028043001a000c00e824700760864018800900264e240f191631faa222411d85d702920182002c003000a0072006c031001200ec01780730f8e2094001801d048e0864009805304fa0ba4239857f078e4e2403081bf066e015405d8010800b004c9cd80108007001400187cb007600c40388008800b00c411f800880071ecc43e8609043200c4004823f000a00fc001806104862fa4995857f037e1894936870504ae0dd400c400390fa00c4004823f000a00fc304870d0c4a016402980030032199402181070035000e0188009047e000c00680430112006e3db805a801b000c2a8801500aa024c034857f0062002411f860900ba0e742e8858500b60244006847307ba0fec01b801b234e012a006c0030aa200ec0188009257a42a2002c7b3003e01544098609007608640188009000601741ce800d05760ae40238029296a012c03082f5000a08cc05480f704ae00640a78fc30ac21d5484683930a5e11548a283088053007c02a86090076086401880090006011ca5a802900c100363d9801f00aa182401d80310012000c03c800d02921354030804b005351f417a8004801b1ecc00f8055008e01e40a480610f66007c02a881310fa00ec10c80310012000c02e805f007a0e7403e8fdd05ea0014a028235015203dc025800d0382070c00c815102a6158407e84d109a60204014910b058e0a6c40592270cf215fc3858624805300c4004861900520294074808d00b502064eb817f139609d4467407d80c2015402e839d0146435c88584ff005101e63d9801f00aa204c01d8219006200240018609008e52d40308fdd05ea00145919405015203dc02580190ac22cf40bf946d04ea2a02023c21900ba0e740df81c7046a011c04d401f8062002402e839d00d2136c09992470126498c17891252216182411f801e807700c4004800300ba0e74088811d023e0154030803f09b6090c01d406f89ce016631d8010809b04442a18054806302142669295021e1a3c01f8085048a497c00e80610e1a04bc02a82830c1208f426582f50afe0282001c04f0006517400440038062010c027804d23ca0074001801101324d32001c04f0062000a026c031269e013a018c04f0ba2274c04b805a804334cc3e487e1015d00163eb87d50f661f2400292f68023004401081790042004401f805b08f209240a284cd00b20204042804f0832009c2a8913f005a036c3fb88271056123c3f987c121a643d49db804d00aa00dc01881ff07ee05d41f881f507422fa2010c011004200fc037801d08764ab4027855100c24b24097801500a901be21d839d00ba05da010c03f00b60184010802724be007494a945d025e013c02a85510029008623c913f104e1fcc010801d0e1a020c04e804b00aa431c958804e804311e412689f90b0e013c02a855121a50046043805d004200440328060802300fc0048011009e021c0298079003a01f4037808987fe023a03ec241009e047c2a88027185a4d74015857f0cb21f1c3e480430f7a1fcc87a90a9017200da03cc0b3010d0086043805300420224043805d012a00860088055007e132c0278551001201840a6802103420072010c053010e004403c803f0012013c08f802123f2010c12385ad043246a47eb8b0b0dc2175a03cc03f09960024027811f0aa2022c013802b1a662f243e387c90f7a1f843f990f51712434c01b804b08e601f403c8089817e007203cc17b08aa0e7402e843900f22d344c48571289e1dfc00c407d804e00ac01f80611cbe02d400e4011810e017401f80530022049c863804b0a72114403e80270112274c8d180e509fa010c01b81b723e2124c0a7883310ce4eca03ec0530022431c025803f098e14e40438009073a017401580b7003a)) (q (ReplayFast.packedGroup 5 0xe7402e88a0801b007c01585d1000a00fc04b915b00b63db401b4005801a008400b802500d2005427381310009003600b8009003e00940278d330f921f8408f90f70036004400c87510a2a009c01080170012007c012804f1a661f243f9811f00d20054121800d061a2ab454f83730dd60ddc45787fb101a0be4265829d153a0b249ab400d869a0d241a88aad153a2aac0068a50804f005c004801b002608fc00e4021804a005c004804f023e01a42738021009614fc0784021802e0024012804f023e01a445e80110032006c009801d0c76007c28a8751151e2f7c010814f231a22cc03180ab098a132c8458054804b005c004802d00b6001c02584c7002a017401287c90fe6019490380550e0614e4a0f40258036004c00e8017001208fc841801e802f005409f801b0026007400a80251b3a1074304924505e2107c00b805b0022006400f8249099a009c852825704da44fc41487b318e208da013c07f0029009600b805b009e01c400f401782f2005600d8013003a139c030870d002a009c02d8017004a019c21d82450052012c22c8041025e015405e82f5173500a6013805b004a2b9c02782450876019c00d8013003a182403080170e1a139c28a853f234e00dc22b80410ad62eb2012c01b002600740308015021e007c004802b220e1f2c3e187b31f1e009402a81270006006c009801d003e00240158015021e441c3e587b300c21f0c7c7802500aa005c304870d10fa18942bf87c70f7a009c02d80110032139c1ce805d009e0164048804b214a095c12f82310466002c0df82f1015a05d4092804302ca015c0224027804e013c00a801b0026007414381390011009e00f801b002600740148060802b006c009801d00c2007c00a804f004e00a402d402d80d6006a013c02708764b22013c01b00c2005c00a804f0242004c00e870d09ce007c00480691a66016445d8a8d0f961f0c02587b31f1e1164012804100aa1074612401580c20054003804b098e006c009801d28ba009c0044015803e00b4015805b15ce0022008c011002a517402740118076015400a804f000e012c29e80030036004c00e8705002100ee00a804f0076016c23a8009002a013c003804b098e007c015853d0036004c00e80c100c200ec02d805d00c900ee00a804f000e012c00d8013003a00ec41387f308f2328201dd13f003d005600f8003007600540bc805b028a1d9c00d801309ce0e7402e8d9d049e10740368071a1820152036c29d26b250c493193fd1a6a078c04f8ada8077006c009801d073a007c0048d3300561f1c3de86650072016c0218057007500563b3801b0026139c39f8014802f) (q (ReplayFast.packedGroup 4 0x2005c01508e6003c006801f0016014c01880090056012c2288005007e121c09e805b07820f44410801723e613148db4017800a00fc00a8487001e008c00c4015800a00fc007843d001a002c02980310012012c00191b1027a016ca60809700321744369874500ee102c50d80151809003e006800b00a600c4004801d00de002c029801d002e018400d8073000a00fc21b800d0ace4aec02a801f0016014c01880090056045c03a87c31f1e012c26784510c0e501c00782f501f9006e0028487007d005e002803f001a13b4005805300e6007200ac051203e0e7a006c005007e0054030800d018a0152006c01500c203bc00640158016014c02580310012005402a804f023a007c015860b23b90056002803f009e002c029803100120474034801f186204cc7f380db14e900360058053006201a402780090096001401f805502d6055408885328017002c00880088017002c00c8013003a001401f80030cca011a005c005007e002c2b38013003a0044004839d00ba00e4450805a80170044004800d009e007c002803f00260074021803900b601343e387bd0f961ecc31d803d00be182411f802b1af642fc00580350066080497b928504610046002802e801b001401f800d292a0022006c04b000a00fc009801d001a013c143805b0ace) (ReplayFast.packedGroup 2 0x402d8011001a0022000c0030016000422c8005007e1184002803f090e000c00580010026007426a8609000e013c00f800900d2013411f800f0f96006443e856101d1003e001800b0002004c00e8005007e2024004866500910036001800b00d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36012 : (runProg 6 (evenMask 217) (s36012,get4 s36012 0) p36012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h88 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z4544,Z1009,Z1009⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5780 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2698 u120 120),(R (R Z7080 u7 7) u71 71),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),Z3823,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z4756 u8 8),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u74 Z2150 74),(R (R Z6164 u7 7) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2933 121),(R Z7375 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z656,Z4080,Z656,Z656⟩,⟨Z1489,(R Z5018 u36 36),Z1489,Z1489⟩,⟨Z2367,Z6729,Z2367,Z2367⟩,⟨Z3155,Z7740,Z3155,Z3155⟩⟩,⟨⟨Z789,(R Z4332 u36 36),Z789,Z789⟩,⟨(R u91 Z1584 91),Z5405,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,Z6931,Z2547,Z2547⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1031 82),(R Z4588 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1893 101),Z5996,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2768 56),(R (R Z7134 u7 7) u71 71),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3868,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4802 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2220 u108 108),Z6512,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7444,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z687,Z4142,Z687,Z687⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2404,Z6776,Z2404,Z2404⟩,⟨Z3193,Z7766,Z3193,Z3193⟩⟩,⟨⟨Z813,Z4388,Z813,Z813⟩,⟨(R Z1630 u24 24),Z5462,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u82 Z2580 82),Z6992,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u101 Z1941 101),(R (R Z6106 u7 7) u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2810 56),(R (R Z7158 u7 7) u71 71),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3984 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R Z4846 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6572 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7475,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z712,Z4186,Z712,Z712⟩,⟨Z1528,(R Z5138 u36 36),Z1528,Z1528⟩,⟨(R u44 Z2440 44),Z6852,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3209,Z7795,Z3209,Z3209⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4448,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5606,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2630,(R Z7014 u104 104),Z2630,Z2630⟩,Z3359⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3750,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u88 Z1183 88),Z4690,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u57 Z2067 57),(R (R (R Z6139 u7 7) u71 71) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2865 56),Z7297,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4020 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1423 91),(R Z4888 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6676,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),Z7693,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z757,(R Z4276 u36 36),Z757,Z757⟩,⟨Z1546,Z5184,Z1546,Z1546⟩,⟨Z2464,(R (R Z6890 u7 7) u71 71),Z2464,Z2464⟩,⟨Z3260,Z7840,Z3260,Z3260⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4502,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨(R u56 Z2660 56),(R (R Z7059 u7 7) u71 71),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1015 u18 18) u24 24),(R Z4554 u36 36),(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5793,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7120 u7 7) u71 71) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u88 Z396 88),Z3833,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4761 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2162 74),Z6255,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2937 121),Z7385,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z668,Z4092,Z668,Z668⟩,⟨(R Z1498 u85 85),Z5029,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,(R (R Z6737 u7 7) u71 71),Z2376,Z2376⟩,⟨Z3174,(R Z7746 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R Z798 u8 8),Z4346,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z5432,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z6940,Z2562,Z2562⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3639,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1035,Z4598,Z1035,Z1035⟩,⟨(R u101 Z1897 101),Z6038,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2796,(R (R Z7139 u7 7) u71 71),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z497 74),Z3879,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1371 27),(R Z4810 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2226 44),(R Z6538 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),Z7449,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z699,(R Z4152 u36 36),Z699,Z699⟩,⟨Z1514,Z5095,Z1514,Z1514⟩,⟨Z2427,Z6790,Z2427,Z2427⟩,⟨Z3197,(R Z7772 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z817,Z4404,Z817,Z817⟩,⟨(R u88 Z1640 88),(R Z5471 u36 36),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2584,Z6998,Z2584,Z2584⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1135 88),Z4662,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1960 37),(R (R Z6111 u7 7) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2816 56),(R (R Z7162 u7 7) u71 71),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3992 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R Z4857 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z6596,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7479,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4206,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1532,(R Z5150 u36 36),Z1532,Z1532⟩,⟨Z2444,Z6871,Z2444,Z2444⟩,⟨Z3234,(R Z7809 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u82 Z911 82),Z4468,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5635,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2642,Z7025,Z2642,Z2642⟩,Z3376⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3756,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1230 88),Z4708,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u121 Z2100 121),(R (R Z6148 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2873 56),Z7304,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4028 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1428 91),(R Z4896 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2333,Z6692,Z2333,Z2333⟩,⟨(R u57 Z3112 57),Z7699,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4290,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1551,Z5265,Z1551,Z1551⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6895 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3265,Z7850,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z945 27),Z4510,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1789 u36 36),Z5746,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2676,(R (R Z7064 u7 7) u71 71),Z2676,Z2676⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1021 88),(R Z4564 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1882 37),Z5851,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2732 101),(R (R Z7125 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3854,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1307,(R (R Z4774 u8 8) u36 36),Z1307,Z1307⟩,⟨(R u44 Z2172 44),Z6316,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2942 121),Z7392,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z673,Z4104,Z673,Z673⟩,⟨Z1502,Z5065,Z1502,Z1502⟩,⟨Z2380,(R (R Z6742 u7 7) u71 71),Z2380,Z2380⟩,⟨Z3180,Z7756,Z3180,Z3180⟩⟩,⟨⟨Z805,Z4360,Z805,Z805⟩,⟨(R u91 Z1598 91),Z5441,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,Z6944,Z2568,Z2568⟩,Z3291⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4614,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z6062,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2801 u120 120),(R (R Z7143 u7 7) u71 71),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3883,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1380 91),(R Z4823 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2233 44),Z6556,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),Z7457,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4160,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1518,Z5100,Z1518,Z1518⟩,⟨Z2432,Z6833,Z2432,Z2432⟩,⟨Z3201,Z7784,Z3201,Z3201⟩⟩,⟨⟨Z821,Z4418,Z821,Z821⟩,⟨(R u88 Z1646 88),Z5507,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2588,Z7004,Z2588,Z2588⟩,Z3322⟩⟩,⟨⟨⟨Z172,Z3727,Z172,Z172⟩,⟨(R u82 Z1139 82),Z4670,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1972 37),(R (R Z6130 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),(R (R Z7166 u7 7) u71 71),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4004 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),(R Z6618 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,Z7483,Z3052,Z3052⟩⟩,⟨⟨Z725,Z4244,Z725,Z725⟩,⟨Z1536,Z5165,Z1536,Z1536⟩,⟨(R u44 Z2448 44),Z6877,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3245,(R Z7816 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 Z918 82),(R Z4476 u36 36),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5661,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2647,Z7032,Z2647,Z2647⟩,Z3441⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3780,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1238 88),Z4728,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2112,(R (R Z6155 u7 7) u71 71),Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z7350,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,(R Z4044 u8 8),Z621,Z621⟩,⟨Z1447,Z4914,Z1447,Z1447⟩,⟨Z2348,(R (R Z6713 u7 7) u71 71),Z2348,Z2348⟩,⟨(R u121 Z3136 121),Z7719,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4308,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1559 27),Z5350,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6899 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u91 Z971 91),Z4520,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,(R Z5754 u36 36),Z1813,Z1813⟩,⟨Z2683,(R (R Z7071 u7 7) u71 71),Z2683,Z2683⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u82 Z1027 82) 88),(R Z4572 u36 36),(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨(R u101 Z1889 101),(R (R Z5958 u7 7) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R (R (R Z7129 u7 7) u71 71) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1345 74),(R Z4794 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2211,Z6496,Z2211,Z2211⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨Z680,Z4126,Z680,Z680⟩,⟨Z1506,Z5081,Z1506,Z1506⟩,⟨Z2389,(R (R Z6746 u7 7) u71 71),Z2389,Z2389⟩,⟨Z3186,Z7761,Z3186,Z3186⟩⟩,⟨⟨Z809,Z4368,Z809,Z809⟩,⟨Z1618,Z5451,Z1618,Z1618⟩,⟨(R u82 Z2574 82),Z6986,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z4628,Z1095,Z1095⟩,⟨(R u101 Z1937 101),Z6080,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2805 u120 120),(R (R (R Z7148 u7 7) u71 71) u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z3976 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1387 91),(R Z4831 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2242 44),Z6564,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),(R Z7463 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4178,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1524,Z5127,Z1524,Z1524⟩,⟨(R u44 Z2436 44),Z6844,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,Z7790,Z3205,Z3205⟩⟩,⟨⟨Z826,(R Z4432 u36 36),Z826,Z826⟩,⟨(R u88 Z1650 88),Z5595,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2621,(R Z7010 u104 104),Z2621,Z2621⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3745,Z186,Z186⟩,⟨(R u21 Z1161 21),Z4682,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1998 101),(R (R Z6135 u7 7) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2860 56),(R (R Z7170 u7 7) u71 71),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z582,(R (R Z4012 u8 8) u36 36),Z582,Z582⟩,⟨(R u27 Z1403 27),(R Z4869 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6660,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z7487,Z3096,Z3096⟩⟩,⟨⟨Z740,Z4264,Z740,Z740⟩,⟨Z1541,Z5176,Z1541,Z1541⟩,⟨(R u44 Z2452 44),Z6882,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3252,Z7836,Z3252,Z3252⟩⟩,⟨⟨(R u82 Z927 82),Z4488,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1760 u66 66),(R Z5711 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u56 Z2652 56),Z7036,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3449⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3811,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4744 u8 8),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u44 Z2128 44),(R (R Z6159 u7 7) u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2929 57),Z7359,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4052,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1470,Z4984,Z1470,Z1470⟩,⟨(R Z2354 u38 38),Z6725,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),Z7735,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z781,Z4322,Z781,Z781⟩,⟨(R u27 Z1570 27),(R Z5377 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R Z6924 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z980 91),Z4530,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1847,(R Z5771 u36 36),Z1847,Z1847⟩,⟨Z2693,(R (R Z7076 u7 7) u71 71),Z2693,Z2693⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1011 u18 18) u24 24),Z4546,(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5786 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2699 u120 120),(R (R Z7081 u7 7) u71 71),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z390,Z3826,Z390,Z390⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4758 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2152 74),(R (R Z6166 u7 7) u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2934 121),(R Z7376 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,(R Z4082 u36 36),Z660,Z660⟩,⟨(R Z1494 u85 85),Z5021,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,Z6730,Z2368,Z2368⟩,⟨Z3158,(R Z7742 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z790,Z4334,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2552,Z6935,Z2552,Z2552⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1032 88),Z4592,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1894 101),(R (R Z6029 u7 7) u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,(R (R Z7135 u7 7) u71 71),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z491 74),Z3874,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1363 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),Z6518,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7445 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z691,Z4146,Z691,Z691⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨Z2414,Z6777,Z2414,Z2414⟩,⟨Z3194,Z7767,Z3194,Z3194⟩⟩,⟨⟨Z814,Z4392,Z814,Z814⟩,⟨(R Z1631 u24 24),(R Z5464 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2581,(R Z6993 u104 104),Z2581,Z2581⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u82 Z1132 82) 88),Z4650,(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,⟨(R Z1957 u104 104),(R (R Z6108 u7 7) u71 71),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2811 56),(R (R Z7159 u7 7) u71 71),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3988 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6580,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7476,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z713,Z4188,Z713,Z713⟩,⟨Z1529,Z5141,Z1529,Z1529⟩,⟨(R u44 Z2441 44),(R Z6862 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3210,(R Z7803 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4452,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5612 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R Z7015 u104 104),Z2632,Z2632⟩,Z3372⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3752,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4692,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u57 Z2070 57),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2867 56),(R Z7299 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z596,(R Z4022 u8 8),Z596,Z596⟩,⟨(R u91 Z1424 91),(R Z4889 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6677,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),Z7694,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z760,Z4280,Z760,Z760⟩,⟨Z1547,Z5190,Z1547,Z1547⟩,⟨Z2465,(R (R Z6891 u7 7) u71 71),Z2465,Z2465⟩,⟨Z3262,Z7843,Z3262,Z3262⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4504,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1786 u36 36),Z5735,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2662,(R (R (R Z7060 u7 7) u71 71) u104 104),Z2662,Z2662⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u82 Z1016 82) 88),(R Z4556 u36 36),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5799,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7122 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3835,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4765 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2163 74),Z6280,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),Z7386,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,Z4096,Z669,Z669⟩,⟨(R Z1499 u85 85),Z5033,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2377,(R (R Z6738 u7 7) u71 71),Z2377,Z2377⟩,⟨Z3176,(R Z7747 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R Z799 u8 8),Z4348,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R Z5433 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u18 18),Z6941,(R Z2563 u18 18),(R Z2563 u18 18)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),Z4600,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z6040,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,(R (R Z7140 u7 7) u71 71),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z498 74),Z3880,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1377 27),(R Z4811 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2227 44),Z6548,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),Z7450,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z700,Z4154,Z700,Z700⟩,⟨Z1515,Z5096,Z1515,Z1515⟩,⟨Z2429,Z6791,Z2429,Z2429⟩,⟨Z3198,(R Z7774 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z818,Z4410,Z818,Z818⟩,⟨(R u88 Z1641 88),Z5491,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u82 Z2585 82),Z6999,(R u82 Z2585 82),(R u82 Z2585 82)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3692,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1136 88),Z4664,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1961 37),(R (R Z6112 u7 7) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,(R (R Z7163 u7 7) u71 71),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z554 91),(R Z3996 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),(R Z4858 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z6598,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7480,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨Z1533,(R Z5155 u36 36),Z1533,Z1533⟩,⟨Z2445,Z6872,Z2445,Z2445⟩,⟨Z3236,(R Z7810 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u82 Z913 82),Z4470,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5636,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2644,Z7026,Z2644,Z2644⟩,Z3378⟩⟩,⟨⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u88 Z1232 88),Z4722,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2102 121),(R (R Z6150 u7 7) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2876 56),Z7343,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z608,(R Z4032 u8 8),Z608,Z608⟩,⟨(R u91 Z1429 91),(R Z4901 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,Z6696,Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7700,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4292,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1552,(R Z5317 u36 36),Z1552,Z1552⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6896 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u56 Z3266 56),Z7852,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u27 Z954 27),Z4512,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨Z2677,(R (R Z7065 u7 7) u71 71),Z2677,Z2677⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3603,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 Z1022 88),(R Z4566 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1883 37),Z5852,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2734 101),(R (R Z7126 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3858,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1330 u10 10),(R Z4777 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2175 44),Z6328,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2943 121),Z7394,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z674,Z4112,Z674,Z674⟩,⟨Z1503,Z5066,Z1503,Z1503⟩,⟨Z2381,(R (R Z6743 u7 7) u71 71),Z2381,Z2381⟩,⟨Z3181,Z7757,Z3181,Z3181⟩⟩,⟨⟨Z806,Z4362,Z806,Z806⟩,⟨Z1603,Z5443,Z1603,Z1603⟩,⟨Z2570,Z6945,Z2570,Z2570⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4616,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z6064,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2802 u120 120),(R (R Z7144 u7 7) u71 71),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3884,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1381 91),(R Z4826 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2235 44),Z6560,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),Z7458,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4162,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1519,(R Z5105 u36 36),Z1519,Z1519⟩,⟨Z2433,Z6834,Z2433,Z2433⟩,⟨Z3202,Z7786,Z3202,Z3202⟩⟩,⟨⟨Z822,Z4420,Z822,Z822⟩,⟨(R u88 Z1647 88),Z5571,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2594,Z7005,Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨Z176,Z3729,Z176,Z176⟩,⟨(R u82 Z1140 82),Z4672,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1983 u7 7),(R (R Z6132 u7 7) u71 71),(R Z1983 u7 7),(R Z1983 u7 7)⟩,⟨(R Z2855 u120 120),(R (R Z7167 u7 7) u71 71),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z560,(R Z4006 u8 8),Z560,Z560⟩,⟨(R u27 Z1400 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),(R Z6624 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u44 Z3069 44),Z7484,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z727,Z4250,Z727,Z727⟩,⟨Z1538,Z5169,Z1538,Z1538⟩,⟨Z2449,Z6878,Z2449,Z2449⟩,⟨Z3246,Z7833,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z920 82),Z4478,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5667 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2648 56),Z7033,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3784,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u88 Z1239 88),Z4732,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2117,(R (R Z6156 u7 7) u71 71),Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z7351,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z628,(R Z4046 u8 8),Z628,Z628⟩,⟨(R u21 Z1449 21),Z4945,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2350 u38 38),Z6715,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3137 121),Z7720,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨(R u27 Z1560 27),(R Z5363 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R (R Z6900 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩,⟨⟨(R u91 Z973 91),Z4524,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1814,(R Z5761 u36 36),Z1814,Z1814⟩,⟨Z2687,(R (R Z7072 u7 7) u71 71),Z2687,Z2687⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u82 Z1028 82) 88),(R Z4578 u36 36),(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u101 Z1890 101),(R (R Z5960 u7 7) u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2754 56),(R (R Z7131 u7 7) u71 71),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4796 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2214,Z6498,Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z7440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,⟨Z1507,Z5082,Z1507,Z1507⟩,⟨Z2392,(R (R Z6747 u7 7) u71 71),Z2392,Z2392⟩,⟨Z3187,Z7763,Z3187,Z3187⟩⟩,⟨⟨Z810,Z4372,Z810,Z810⟩,⟨Z1622,Z5452,Z1622,Z1622⟩,⟨(R u82 Z2577 82),Z6987,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),Z4632,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1938 101),Z6088,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,(R (R (R Z7149 u7 7) u71 71) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z512,(R Z3978 u8 8),Z512,Z512⟩,⟨(R u91 Z1388 91),(R Z4838 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6566,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2979 121),(R Z7465 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4180,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1525,(R Z5128 u36 36),Z1525,Z1525⟩,⟨Z2437,Z6845,Z2437,Z2437⟩,⟨Z3206,Z7791,Z3206,Z3206⟩⟩,⟨⟨Z828,Z4440,Z828,Z828⟩,⟨(R u88 Z1652 88),Z5596,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2623,(R Z7011 u104 104),Z2623,Z2623⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3746,Z187,Z187⟩,⟨(R u21 Z1163 21),Z4684,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6136 u7 7) u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u56 Z2861 56),(R (R Z7171 u7 7) u71 71),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4014 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1404 27),(R Z4884 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6661,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z7488,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z751,Z4268,Z751,Z751⟩,⟨Z1542,Z5177,Z1542,Z1542⟩,⟨(R u44 Z2453 44),Z6883,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3257,Z7837,Z3257,Z3257⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4490,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1761 u66 66),(R Z5714 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u56 Z2654 56),(R (R Z7053 u7 7) u71 71),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3456⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3813,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z4751 u8 8),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u44 Z2129 44),(R (R Z6160 u7 7) u71 71),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),Z7360,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4060,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1476,Z5005,Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z6726,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),Z7736,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4324,Z783,Z783⟩,⟨(R u27 Z1571 27),(R Z5379 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z6926,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3274⟩,⟨⟨(R u91 Z982 91),Z4532,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,(R Z5772 u36 36),Z1848,Z1848⟩,⟨(R Z2694 u120 120),(R (R Z7077 u7 7) u71 71),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1012 u18 18) u24 24),Z4548,(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨(R Z1867 u104 104),(R Z5787 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2700,(R (R Z7118 u7 7) u71 71),Z2700,Z2700⟩⟩,⟨⟨(R u88 Z391 88),Z3829,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4759 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R (R Z6168 u7 7) u71 71),Z2160,Z2160⟩,⟨(R u121 Z2935 121),Z7383,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z665,(R Z4084 u36 36),Z665,Z665⟩,⟨(R Z1495 u85 85),Z5022,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,(R (R Z6732 u7 7) u71 71),Z2371,Z2371⟩,⟨Z3172,(R Z7744 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z793,Z4336,Z793,Z793⟩,⟨(R u91 Z1586 91),Z5411,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2553,Z6936,Z2553,Z2553⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1033 88),Z4594,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1895 101),(R (R Z6030 u7 7) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2778 u38 38),(R (R Z7136 u7 7) u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z492 74),Z3875,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1364 27),(R Z4806 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,Z6520,Z2222,Z2222⟩,⟨(R u57 Z2952 57),Z7447,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4148,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨Z2415,Z6782,Z2415,Z2415⟩,⟨Z3195,(R Z7770 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z815,Z4398,Z815,Z815⟩,⟨(R Z1632 u24 24),(R Z5465 u36 36),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u82 Z2582 82),Z6995,(R u82 Z2582 82),(R u82 Z2582 82)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3689,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u88 (R u82 Z1133 82) 88),Z4652,(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨Z1958,(R (R Z6109 u7 7) u71 71),Z1958,Z1958⟩,⟨(R u56 Z2813 56),(R (R Z7160 u7 7) u71 71),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3990 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),(R Z4854 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z6584,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7477,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4192,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1530,Z5146,Z1530,Z1530⟩,⟨(R u44 Z2442 44),Z6869,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,(R Z7806 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4460,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5618,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,Z7022,Z2639,Z2639⟩,Z3373⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3753,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u88 Z1228 88),Z4700,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2093 121),(R (R Z6146 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2870 56),Z7301,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4024 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1426 91),(R Z4891 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6678,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7695,Z3105,Z3105⟩⟩,⟨⟨Z763,Z4284,Z763,Z763⟩,⟨Z1548,Z5191,Z1548,Z1548⟩,⟨Z2471,(R (R Z6892 u7 7) u71 71),Z2471,Z2471⟩,⟨Z3263,Z7846,Z3263,Z3263⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2665 56),(R (R Z7062 u7 7) u71 71),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1018 82),(R Z4560 u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1879 37),Z5820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7123 u7 7) u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3837,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4766 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2164 u108 108),Z6308,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2940 121),Z7387,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4098,Z670,Z670⟩,⟨Z1500,Z5036,Z1500,Z1500⟩,⟨Z2378,(R (R Z6739 u7 7) u71 71),Z2378,Z2378⟩,⟨Z3178,Z7754,Z3178,Z3178⟩⟩,⟨⟨(R Z801 u8 8),Z4352,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),Z5436,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2564 u18 18),Z6942,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1051 21),Z4604,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1899 101),Z6044,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2798,(R (R Z7141 u7 7) u71 71),Z2798,Z2798⟩⟩,⟨⟨(R u74 Z501 74),Z3881,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1378 91),(R Z4812 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2229 44),Z6552,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2956 57),Z7451,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,⟨Z1516,Z5097,Z1516,Z1516⟩,⟨Z2430,Z6829,Z2430,Z2430⟩,⟨Z3199,(R Z7775 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z819,Z4412,Z819,Z819⟩,⟨(R u88 Z1643 88),Z5492,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u82 Z2586 82),Z7000,(R u82 Z2586 82),(R u82 Z2586 82)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3696,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1137 88),Z4666,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1969 37),(R (R Z6126 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R (R Z7164 u7 7) u71 71),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),(R Z4000 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z6600,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7481,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z721,Z4230,Z721,Z721⟩,⟨Z1534,Z5158,Z1534,Z1534⟩,⟨(R u44 Z2446 44),Z6873,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,(R Z7811 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u82 Z914 82),Z4472,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨Z2645,Z7030,Z2645,Z2645⟩,Z3380⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3776,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1233 88),Z4724,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u121 Z2106 121),(R (R Z6153 u7 7) u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R Z2881 u24 24) 56),Z7347,(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4038 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1430 91),(R Z4902 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,Z6700,Z2342,Z2342⟩,⟨(R u57 Z3124 57),Z7701,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4296,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1554 27),Z5322,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R (R Z6897 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3267⟩,⟨⟨(R u91 Z964 91),(R Z4514 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,Z5751,Z1801,Z1801⟩,⟨Z2681,(R (R Z7066 u7 7) u71 71),Z2681,Z2681⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z4568 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z5854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R (R Z7127 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3859,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4789 u8 8) u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2179 44),Z6336,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2944 121),Z7434,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z675,Z4116,Z675,Z675⟩,⟨Z1504,Z5072,Z1504,Z1504⟩,⟨Z2382,(R (R Z6744 u7 7) u71 71),Z2382,Z2382⟩,⟨Z3182,Z7758,Z3182,Z3182⟩⟩,⟨⟨Z807,Z4364,Z807,Z807⟩,⟨Z1606,(R Z5444 u36 36),Z1606,Z1606⟩,⟨(R u82 Z2571 82),Z6982,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4620,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z6068,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2803 u120 120),(R (R (R Z7146 u7 7) u71 71) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3886,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1383 91),(R Z4827 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2236 44),Z6561,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2976 121),Z7460,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,Z4164,Z705,Z705⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨Z2434,Z6836,Z2434,Z2434⟩,⟨Z3203,Z7787,Z3203,Z3203⟩⟩,⟨⟨Z823,Z4424,Z823,Z823⟩,⟨Z1648,Z5587,Z1648,Z1648⟩,⟨Z2600,Z7006,Z2600,Z2600⟩,Z3339⟩⟩,⟨⟨⟨Z184,Z3742,Z184,Z184⟩,⟨Z1141,Z4674,Z1141,Z1141⟩,⟨(R u101 Z1995 101),(R (R Z6133 u7 7) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2856 u120 120),(R (R Z7168 u7 7) u71 71),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z565,(R Z4008 u8 8),Z565,Z565⟩,⟨(R u27 Z1401 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R Z6626 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,Z7485,Z3074,Z3074⟩⟩,⟨⟨Z728,Z4256,Z728,Z728⟩,⟨Z1539,Z5171,Z1539,Z1539⟩,⟨Z2450,Z6880,Z2450,Z2450⟩,⟨Z3247,Z7834,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z922 82),Z4484,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1737 u38 38),Z5691,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2649,Z7034,Z2649,Z2649⟩,Z3446⟩⟩,⟨⟨⟨Z287,Z3786,Z287,Z287⟩,⟨(R u88 Z1241 88),(R Z4733 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u44 Z2119 44),(R (R Z6157 u7 7) u71 71),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2923 57),Z7356,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z634,(R Z4048 u8 8),Z634,Z634⟩,⟨(R u21 Z1455 21),Z4959,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2351 u38 38),Z6716,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3138 121),Z7721,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z778,Z4316,Z778,Z778⟩,⟨(R u27 Z1564 27),(R Z5375 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2493 57),Z6917,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3271⟩,⟨⟨(R u91 Z977 91),Z4526,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,(R Z5765 u36 36),Z1815,Z1815⟩,⟨Z2688,(R (R Z7073 u7 7) u71 71),Z2688,Z2688⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1029 82),(R Z4580 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1891 101),Z5986,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2764 56),(R (R Z7132 u7 7) u71 71),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3864,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4800 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2217 u108 108),Z6500,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),Z7441,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z685,Z4130,Z685,Z685⟩,⟨Z1508,Z5083,Z1508,Z1508⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,⟨Z3188,Z7764,Z3188,Z3188⟩⟩,⟨⟨Z811,(R Z4382 u36 36),Z811,Z811⟩,⟨(R Z1628 u24 24),(R Z5454 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2578,Z6988,Z2578,Z2578⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z4640,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1939 101),Z6098,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2807 56),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3979 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6568,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R Z7467 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4182,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1526,Z5131,Z1526,Z1526⟩,⟨Z2438,Z6846,Z2438,Z2438⟩,⟨Z3207,Z7793,Z3207,Z3207⟩⟩,⟨⟨Z829,Z4444,Z829,Z829⟩,⟨Z1655,Z5601,Z1655,Z1655⟩,⟨Z2626,(R Z7012 u104 104),Z2626,Z2626⟩,Z3353⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3747,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1173 u7 7) u24 24),Z4686,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u56 Z2019 56),(R (R (R Z6137 u7 7) u71 71) u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2862 56),(R (R Z7172 u7 7) u71 71),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4016 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1421 91),(R Z4886 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6662,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z7688,Z3100,Z3100⟩⟩,⟨⟨Z753,Z4272,Z753,Z753⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨(R u44 Z2454 44),(R (R Z6885 u7 7) u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3258,Z7838,Z3258,Z3258⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4492,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1762 u66 66),(R Z5716 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2656,(R (R Z7057 u7 7) u71 71),Z2656,Z2656⟩,Z3469⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3816,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4753 u8 8),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u44 Z2131 44),(R (R Z6161 u7 7) u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2931 121),Z7366,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4064,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1477,(R Z5013 u36 36),Z1477,Z1477⟩,⟨Z2356,Z6727,Z2356,Z2356⟩,⟨(R u121 Z3149 121),Z7737,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,Z4328,Z784,Z784⟩,⟨(R u27 Z1572 27),(R Z5381 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z6927,Z2537,Z2537⟩,(R u56 Z3275 56)⟩,⟨⟨Z985,Z4536,Z985,Z985⟩,⟨Z1854,(R Z5774 u36 36),Z1854,Z1854⟩,⟨(R Z2695 u120 120),(R (R Z7078 u7 7) u71 71),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1014 u24 24),Z4552,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1868 u108 108),Z5789,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z7119 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4760 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2161 74),Z6249,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2936 121),Z7384,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z666,Z4088,Z666,Z666⟩,⟨Z1496,Z5026,Z1496,Z1496⟩,⟨Z2374,(R (R Z6733 u7 7) u71 71),Z2374,Z2374⟩,⟨Z3173,(R Z7745 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z796,Z4344,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5431,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,(R Z6938 u104 104),Z2558,Z2558⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1034 88),Z4596,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1896 101),(R (R Z6032 u7 7) u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R (R (R Z7137 u7 7) u71 71) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z495 74),Z3876,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1368 27),(R Z4808 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2224 44),Z6536,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7448,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4150 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1513,(R Z5092 u36 36),Z1513,Z1513⟩,⟨Z2418,Z6787,Z2418,Z2418⟩,⟨Z3196,(R Z7771 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z816,Z4400,Z816,Z816⟩,⟨(R u88 Z1634 88),(R Z5470 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u82 Z2583 82),Z6997,(R u82 Z2583 82),(R u82 Z2583 82)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R u88 (R u82 Z1134 82) 88),Z4656,(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R u37 Z1959 37),(R (R Z6110 u7 7) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2815 56),(R (R Z7161 u7 7) u71 71),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3991 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,(R Z4856 u8 8),Z1394,Z1394⟩,⟨(R u37 Z2278 37),Z6588,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7478,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4204,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1531,(R Z5148 u36 36),Z1531,Z1531⟩,⟨Z2443,Z6870,Z2443,Z2443⟩,⟨Z3233,(R Z7807 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4464,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5625,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2641,Z7023,Z2641,Z2641⟩,Z3375⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3754,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1229 88),Z4704,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2096 121),(R (R Z6147 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2871 56),Z7303,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4026 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1427 91),(R Z4895 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7696,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4288,Z766,Z766⟩,⟨Z1550,Z5192,Z1550,Z1550⟩,⟨Z2477,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2477,Z2477⟩,⟨Z3264,Z7849,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z941 27),Z4508,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1788 u36 36),Z5737,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2675,(R (R Z7063 u7 7) u71 71),Z2675,Z2675⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1019 82),(R Z4563 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1880 37),Z5850,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z7124 u7 7) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3841,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4767 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z6310,Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7391,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨Z1501,Z5039,Z1501,Z1501⟩,⟨Z2379,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2379,Z2379⟩,⟨Z3179,Z7755,Z3179,Z3179⟩⟩,⟨⟨(R Z803 u8 8),Z4358,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5440,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u18 18),Z6943,(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4612,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z6060,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2800 u120 120),(R (R Z7142 u7 7) u71 71),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3882,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1379 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2230 44),Z6554,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),Z7452,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4158,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1517,Z5099,Z1517,Z1517⟩,⟨Z2431,Z6830,Z2431,Z2431⟩,⟨Z3200,Z7783,Z3200,Z3200⟩⟩,⟨⟨Z820,Z4416,Z820,Z820⟩,⟨Z1644,Z5493,Z1644,Z1644⟩,⟨(R u82 Z2587 82),Z7003,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3726,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1138 82),Z4668,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1970 37),(R (R Z6128 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u120 120),(R (R Z7165 u7 7) u71 71),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4002 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R Z6616 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7482,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨Z1535,Z5162,Z1535,Z1535⟩,⟨(R u44 Z2447 44),Z6876,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,(R Z7814 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u82 Z916 82),(R Z4474 u36 36),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5660,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2646,Z7031,Z2646,Z2646⟩,Z3401⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3778,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1235 88),Z4726,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u121 Z2109 121),(R (R Z6154 u7 7) u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 (R Z2884 u24 24) 56),Z7349,(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩⟩,⟨⟨Z618,(R Z4040 u8 8),Z618,Z618⟩,⟨Z1446,Z4910,Z1446,Z1446⟩,⟨Z2345,Z6712,Z2345,Z2345⟩,⟨(R u121 Z3132 121),Z7702,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4304,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1558 27),(R Z5342 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6898 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3268⟩,⟨⟨(R u91 Z970 91),(R Z4516 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,Z5752,Z1812,Z1812⟩,⟨Z2682,(R (R Z7067 u7 7) u71 71),Z2682,Z2682⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u82 Z1026 82) 88),(R Z4570 u36 36),(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5872,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7128 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1344 82),(R Z4793 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2207,Z6494,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7435,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,⟨Z1505,Z5073,Z1505,Z1505⟩,⟨Z2388,(R (R Z6745 u7 7) u71 71),Z2388,Z2388⟩,⟨Z3184,Z7760,Z3184,Z3184⟩⟩,⟨⟨Z808,Z4366,Z808,Z808⟩,⟨Z1609,Z5447,Z1609,Z1609⟩,⟨Z2573,Z6983,Z2573,Z2573⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4624,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1936 101),(R Z6070 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R (R (R Z7147 u7 7) u71 71) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z3974 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1385 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2239 44),Z6562,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),(R Z7462 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4166,Z707,Z707⟩,⟨Z1521,Z5116,Z1521,Z1521⟩,⟨Z2435,Z6837,Z2435,Z2435⟩,⟨Z3204,Z7789,Z3204,Z3204⟩⟩,⟨⟨Z824,Z4428,Z824,Z824⟩,⟨(R u88 Z1649 88),Z5591,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2616,Z7008,Z2616,Z2616⟩,Z3341⟩⟩,⟨⟨⟨Z185,Z3743,Z185,Z185⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R (R Z6134 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2857 u120 120),(R (R Z7169 u7 7) u71 71),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z570,(R (R Z4010 u8 8) u36 36),Z570,Z570⟩,⟨(R u27 Z1402 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6628 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3089,Z7486,Z3089,Z3089⟩⟩,⟨⟨Z737,Z4260,Z737,Z737⟩,⟨Z1540,Z5175,Z1540,Z1540⟩,⟨Z2451,Z6881,Z2451,Z2451⟩,⟨Z3251,Z7835,Z3251,Z3251⟩⟩,⟨⟨(R u82 Z924 82),Z4486,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1752,(R Z5710 u36 36),Z1752,Z1752⟩,⟨Z2651,Z7035,Z2651,Z2651⟩,Z3447⟩⟩,⟨⟨⟨Z289,Z3787,Z289,Z289⟩,⟨(R u88 Z1244 88),(R (R Z4741 u8 8) u36 36),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2122,(R (R Z6158 u7 7) u71 71),Z2122,Z2122⟩,⟨(R u57 Z2925 57),Z7358,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4050,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1456 21),Z4972,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2353 u38 38),Z6720,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),Z7727,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z780,Z4320,Z780,Z780⟩,⟨(R u27 Z1566 27),(R Z5376 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z6921,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u91 Z979 91),Z4528,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,(R Z5769 u36 36),Z1817,Z1817⟩,⟨Z2689,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2689,Z2689⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1030 82),(R Z4584 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1892 101),Z5988,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2766 56),(R (R Z7133 u7 7) u71 71),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3866,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u82 Z1351 82),(R Z4801 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2219 u108 108),Z6510,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),Z7442,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,⟨Z1509,Z5085,Z1509,Z1509⟩,⟨Z2403,Z6773,Z2403,Z2403⟩,⟨Z3192,Z7765,Z3192,Z3192⟩⟩,⟨⟨Z812,(R Z4384 u36 36),Z812,Z812⟩,⟨Z1629,Z5457,Z1629,Z1629⟩,⟨Z2579,Z6989,Z2579,Z2579⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),Z4644,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1940 101),Z6100,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),(R (R (R Z7151 u7 7) u71 71) u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3980 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R Z4842 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2246 44),(R Z6570 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2981 121),Z7474,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4184,Z711,Z711⟩,⟨Z1527,Z5135,Z1527,Z1527⟩,⟨Z2439,Z6847,Z2439,Z2439⟩,⟨Z3208,Z7794,Z3208,Z3208⟩⟩,⟨⟨Z830,Z4446,Z830,Z830⟩,⟨Z1659,Z5605,Z1659,Z1659⟩,⟨Z2627,(R Z7013 u104 104),Z2627,Z2627⟩,Z3355⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3749,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u88 Z1181 88),Z4688,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6138 u7 7) u71 71) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2864 56),Z7296,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4018 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1422 91),(R Z4887 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6664,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z7691,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z754,(R Z4274 u36 36),Z754,Z754⟩,⟨Z1545,Z5180,Z1545,Z1545⟩,⟨Z2455,(R (R Z6886 u7 7) u71 71),Z2455,Z2455⟩,⟨Z3259,Z7839,Z3259,Z3259⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4496,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1763 u66 66),Z5718,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u56 Z2658 56),(R (R Z7058 u7 7) u71 71),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3470⟩⟩,⟨⟨⟨Z297,Z3817,Z297,Z297⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z4755 u8 8),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2148,(R (R Z6162 u7 7) u71 71),Z2148,Z2148⟩,⟨(R u121 Z2932 121),(R Z7371 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,⟨Z1483,(R Z5014 u36 36),Z1483,Z1483⟩,⟨Z2366,Z6728,Z2366,Z2366⟩,⟨(R u121 Z3150 121),Z7738,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z787,(R Z4330 u36 36),Z787,Z787⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6928,Z2541,Z2541⟩,Z3276⟩,⟨⟨Z989,Z4542,Z989,Z989⟩,⟨Z1860,(R Z5776 u36 36),Z1860,Z1860⟩,⟨(R Z2696 u120 120),(R (R Z7079 u7 7) u71 71),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36012 ok36012)
