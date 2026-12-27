import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s22178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150296715071022415900) (lf 57349) (lf 57349)) (node (lf 828759099802157192) (lf 90165322604580) (lf 828759099802157192) (lf 828759099802157192)) (lf 12544308438262509879316) (lf 141304358985967)) (node (node (lf 110512261177481) (lf 963857187447603230) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482931) (lf 8117261023746805940236) (lf 1482931) (lf 1482931)) (lf 12839492374438441811996) (lf 3162395)) (node (node (lf 5838675991) (lf 1008922871206674476) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 8707601874500905631764) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8121016361) (lf 3514795)) (node (node (lf 122606218076303) (lf 12013600776) (lf 122606218076303) (lf 122606218076303)) (node (lf 869299194305118384) (lf 122059079008326) (lf 869299194305118384) (lf 869299194305118384)) (lf 1859763) (lf 1008898685172187176))) (node (node (node (lf 872488965) (lf 837755296490553372) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 630578719991365640) (lf 7315234829) (lf 7315234829)) (lf 14430134471) (lf 8658083937)) (node (node (lf 1216014782356905990) (lf 1035920280117411880) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 9002857885867424759972) (lf 7231916387398939181068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139652943757470) (lf 3391797)) (node (node (lf 10268893321) (lf 9298276001523035996206) (lf 10268893321) (lf 10268893321)) (node (lf 35738221912093) (lf 108861986488346) (lf 35738221912093) (lf 35738221912093)) (lf 68726792429613) (lf 3473785)) (node (node (lf 55528357437477) (lf 16577101844) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504854511682) (lf 130857722298476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443416757) (lf 138548129792044))) (node (node (node (lf 13221666949) (lf 9297969746852769595420) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155279) (lf 122054918258696) (lf 105015240155279) (lf 105015240155279)) (lf 14430052505) (lf 141304224555201)) (node (node (lf 96766755192968) (lf 1035937876733116456) (lf 96766755192968) (lf 96766755192968)) (node (lf 2023615) (lf 8707854071681992327180) (lf 2023615) (lf 2023615)) (lf 1876069) (lf 3260741)) (node (node (lf 86871888846994) (lf 9150593972437638709312) (lf 86871888846994) (lf 86871888846994)) (node (lf 1135012671898730652) (lf 11006509092) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 8657952877) (lf 83572547747864)) (node (node (lf 1026919682161262724) (lf 1112511164086730778) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 745551) (lf 8781713118765142343716) (lf 745551) (lf 745551)) (lf 16980598971) (lf 1008911879311720512))) (node (node (node (lf 13356032135) (lf 9150548916650155622428) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 1152996279988125704) (lf 4362477613) (lf 4362477613)) (lf 6376104027) (lf 3227913)) (node (node (lf 83418980840616371656237060) (lf 9372080988917983051816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526441) (lf 738668409583337486) (lf 12953526441) (lf 12953526441)) (lf 1099004218327990436) (lf 3342673)) (node (node (lf 103914386186389) (lf 9150621005030519259220) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 108864268189756) (lf 12819325087) (lf 12819325087)) (lf 1007733) (lf 1134992877669023772)) (node (node (lf 3288670245) (lf 1466448) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 1071965570347958342) (lf 6375989319) (lf 6375989319)) (lf 141304224719037) (lf 1008923973939626070)))) (node (node (node (node (lf 286727) (lf 6862945485923151052828) (lf 286727) (lf 286727)) (node (lf 1342130966160048162) (lf 1071964475467087940) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14832804037) (lf 140204578824415)) (node (node (lf 7379454313395251101828) (lf 1144001175226777630) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1482805) (lf 107761535320076) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3490077)) (node (node (lf 10268893319) (lf 1117010363385823276) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 882786896194338836) (lf 35738222026797) (lf 35738222026797)) (lf 991273) (lf 3309933)) (node (node (lf 855771350710796430) (lf 16577036300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620096901296) (lf 14764703824) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8121131093) (lf 1134999474738790440))) (node (node (node (lf 2483134469) (lf 1008892084880769052) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 78074452492296) (lf 59926672416781) (lf 59926672416781)) (lf 122609976631495) (lf 70926889590849)) (node (node (lf 783713206245908614) (lf 900815594260381736) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 516147) (lf 8117414146134136815628) (lf 516147) (lf 516147)) (lf 70925010329681) (lf 3359035)) (node (node (lf 12416393353) (lf 9298023803242437673012) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 129752707727386) (lf 68723570810909) (lf 68723570810909)) (lf 1957999) (lf 3391869)) (node (node (lf 88255274414894044026257412) (lf 1062947928283119636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007083520135) (lf 8117360116132747804708) (lf 127007083520135) (lf 127007083520135)) (lf 2040055) (lf 864790094165835828))) (node (node (node (lf 1543577607) (lf 9150422815860589019164) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 738665111048454152) (lf 131404458745999) (lf 131404458745999)) (lf 15101239449) (lf 1157564759124213952)) (node (node (lf 10403094675) (lf 8486457129393218813992) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 81373390077966) (lf 4362543157) (lf 4362543157)) (lf 7315693605) (lf 3211591)) (node (node (lf 1286173) (lf 9372062987713613070400) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 130852890460196) (lf 4362592287) (lf 4362592287)) (lf 909393) (lf 85771571003420)) (node (node (lf 6912548903) (lf 16577232932) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1071953475720052784) (lf 876635) (lf 876635)) (lf 70926889492573) (lf 116561655496788))) (node (node (node (lf 1188972292462395396) (lf 9298167905236374257692) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106114751783057) (lf 78074720927756) (lf 106114751783057) (lf 106114751783057)) (lf 6376087579) (lf 3244301)) (node (node (lf 99516339658901) (lf 1116991671687872556) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 84672327663636) (lf 16711622825) (lf 16711622825)) (lf 7449927751) (lf 3408215)) (node (node (lf 103914386137229) (lf 9150621006130030886998) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 129754989428796) (lf 17114325151) (lf 17114325151)) (lf 2023669) (lf 963857191340261406)) (node (node (lf 97318121824421) (lf 14765416540) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 8781713149551467921500) (lf 6375989263) (lf 6375989263)) (lf 139104664527037) (lf 1117015862554853472)))) (node (node (node (node (lf 9518817198302440767492) (lf 8264898035527627112476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 135805524607056) (lf 3288703013) (lf 3288703013)) (lf 134704470204565) (lf 9445881521099733975230)) (node (node (lf 1155085) (lf 9150620975343705309214) (lf 1155085) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 122055186694156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 69825364418591) (lf 3457321)) (node (node (lf 10671546503) (lf 1117019159478976556) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 990873288056635412) (lf 33539064504349) (lf 33539064504349)) (lf 909419) (lf 3359091)) (node (node (lf 999903581552427150) (lf 12013649934) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459221260487139394) (lf 17180917840) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7852564533) (lf 102264245534764))) (node (node (node (lf 4630814725) (lf 1144000075715149852) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 84671522357256) (lf 59927477723149) (lf 59927477723149)) (lf 15101255893) (lf 8658034753)) (node (node (lf 95668115988614) (lf 8264952085320225423400) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564857) (lf 891789697402585100) (lf 1564857) (lf 1564857)) (lf 17248821471) (lf 3309885)) (node (node (lf 10404224882845128286226) (lf 1117002671233892410) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187765) (lf 882790194729222170) (lf 106115557187765) (lf 106115557187765)) (lf 8523735087) (lf 3359103)) (node (node (lf 99517145063557) (lf 12013748250) (lf 99517145063557) (lf 99517145063557)) (node (lf 126457260597382) (lf 891802891542118436) (lf 126457260597382) (lf 126457260597382)) (lf 13872528070710259515448) (lf 864793392700719162))) (node (node (node (lf 9597689991) (lf 1026930676673052700) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 882780299124572168) (lf 1450033) (lf 1450033)) (lf 16711950537) (lf 3195139)) (node (node (lf 14161240211) (lf 8486466136592473571368) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 103363622961166) (lf 8120705081) (lf 8120705081)) (lf 130307497681061) (lf 3195211)) (node (node (lf 51129237069837) (lf 1117009269243183188) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 108863462883376) (lf 8523341883) (lf 8523341883)) (lf 1056877) (lf 864776900026302492)) (node (node (lf 15503532199) (lf 12616958003) (lf 15503532199) (lf 15503532199)) (node (lf 1613965) (lf 1062957271447371844) (lf 1613965) (lf 1613965)) (lf 114852675792889672658419772) (lf 126457260146790))) (node (node (node (lf 92919001325703) (lf 9150620974244193681436) (lf 92919001325703) (lf 92919001325703)) (node (lf 105564995960976) (lf 8190993956846249820172) (lf 105564995960976) (lf 105564995960976)) (lf 68725987057749) (lf 3162383)) (node (node (lf 6641530511650192507012) (lf 1116994970222805036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 107762072190996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1108016365720846502) (lf 3195229)) (node (node (lf 990895282651873428) (lf 9298276029010826690656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705568816) (lf 13153992772) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2007219) (lf 1144001176435408926)) (node (node (lf 97318121808009) (lf 15838576691) (lf 97318121808009) (lf 97318121808009)) (lf 6107619411) (lf 9445872513900345000124) (lf 1117018061578109028)))) (node (node (node (node (lf 1204359) (lf 9297915703657241051164) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 1153042459476590643) (lf 3020201997) (lf 3020201997)) (lf 12618104422856248672278) (lf 70927023841401)) (node (node (lf 1206988891270258692) (lf 837761893560320040) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915996881045) (lf 7231862344203410636812) (lf 103915996881045) (lf 103915996881045)) (lf 139653010940118) (lf 3309867)) (node (node (lf 1253401) (lf 1117002670428586030) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 90170288537626) (lf 68723570860061) (lf 68723570860061)) (lf 59930565189677) (lf 3375481)) (node (node (lf 15235063971) (lf 990869989521514510) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 140752253354076) (lf 15369576645) (lf 15369576645)) (lf 16980549845) (lf 117657408553004))) (node (node (node (lf 13221568645) (lf 9297942725255005323292) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 107761266884616) (lf 7449468943) (lf 7449468943)) (lf 15101255881) (lf 141304358969569)) (node (node (lf 97316510998665) (lf 9297996775047603634216) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466535) (lf 999876089399083020) (lf 1466535) (lf 1466535)) (lf 15504023779) (lf 3547567)) (node (node (lf 87421711769747) (lf 9150593969139103825978) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557138589) (lf 96768029491236) (lf 106115557138589) (lf 106115557138589)) (lf 16040902830) (lf 3506559)) (node (node (lf 810740302977712260) (lf 846761396367941658) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 110514274869385) (lf 1071946878650286116) (lf 110514274869385) (lf 110514274869385)) (lf 8523849851) (lf 1116994971833925690))) (node (node (node (lf 10134610055) (lf 8412670146501176623132) (lf 10134610055) (lf 10134610055)) (node (lf 3288719401) (lf 891787498379329544) (lf 3288719401) (lf 3288719401)) (lf 1117015867253227720) (lf 3416479)) (node (node (lf 29139004497941) (lf 8486529186987256873000) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 120955809267726) (lf 12953526453) (lf 12953526453)) (lf 134705543946405) (lf 3178833)) (node (node (lf 51131384569877) (lf 1117018065336205412) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575599) (lf 129754184122416) (lf 12953575599) (lf 12953575599)) (lf 1056849) (lf 1008892088102420508)) (node (node (lf 15503581351) (lf 13288128563) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 9445723865418042146884) (lf 5436465223) (lf 5436465223)) (lf 141304224768221) (lf 1008922874427998292))) (node (node (node (lf 110511187370117) (lf 9372080982320913285148) (lf 110511187370117) (lf 110511187370117)) (node (lf 434227) (lf 81373255860236) (lf 434227) (lf 434227)) (lf 12839492374438441861204) (lf 3227925)) (node (node (lf 7822230220957683957892) (lf 125357748158508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001528610971) (lf 129752305074196) (lf 138001528610971) (lf 138001528610971)) (lf 8121016421) (lf 3211615)) (node (node (lf 52228882915343) (lf 9372081023002843512934) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171377) (lf 130855037943876) (lf 106115557171377) (lf 106115557171377)) (lf 2056419) (lf 864783497096069160)) (node (node (lf 828759099802173604) (lf 15973376110) (lf 828759099802173604) (lf 828759099802173604)) (lf 1744981) (lf 2089087) (lf 1144050654458658936))))) (node (node (node (node (node (lf 155653) (lf 9371657643955939688476) (lf 155653) (lf 155653)) (node (lf 3154485283) (lf 999889285216452644) (lf 3154485283) (lf 3154485283)) (lf 14832804051) (lf 141304358985951)) (node (node (lf 110512261243017) (lf 1008893184392396830) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 90169349013516) (lf 1532083) (lf 1532083)) (lf 139103053717661) (lf 3277083)) (node (node (lf 5838725143) (lf 1117009263874179116) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372998078618) (lf 7305703368091958116372) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 991333) (lf 3309929)) (node (node (lf 122608365592731) (lf 16577003528) (lf 122608365592731) (lf 122608365592731)) (node (lf 1153027620231151800) (lf 129755660517446) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9224480056518695862450) (lf 1026913083681701928))) (node (node (node (lf 2483101701) (lf 864776894657429532) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8117197971152999383048) (lf 26941055082509) (lf 26941055082509)) (lf 14967038151) (lf 8658083905)) (node (node (lf 1216014783430647814) (lf 1116985074618040360) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 8117360102938608271372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3506485)) (node (node (lf 101715094446217) (lf 9372080992216517935150) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311917) (lf 10335420442) (lf 68723839311917) (lf 68723839311917)) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 55528894341157) (lf 891794094777851924) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 140753327095916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 991351) (lf 139647641436204))) (node (node (node (lf 13221798021) (lf 7084387479601361141788) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 129751499767816) (lf 131404458762415) (lf 131404458762415)) (lf 16711868569) (lf 141303956119745)) (node (node (lf 96766755176584) (lf 1117002670025932840) (lf 96766755176584) (lf 96766755176584)) (node (lf 1368215) (lf 9445723834631716569100) (lf 1368215) (lf 1368215)) (lf 6778806341) (lf 3293509)) (node (node (lf 102265185861787) (lf 9298167925027583557696) (lf 102265185861787) (lf 102265185861787)) (node (lf 1135011022429913244) (lf 120957285662756) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7449976913) (lf 864774701003046936)) (node (node (lf 1026919682362613892) (lf 1071941381091909658) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 876623) (lf 882802289357127728) (lf 876623) (lf 876623)) (lf 17114816699) (lf 1116998270368809024))) (node (node (node (lf 7305658333200028598407) (lf 9371909845535072895004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 8191345235418162102280) (lf 4362477609) (lf 4362477609)) (lf 6241869907) (lf 3326217)) (node (node (lf 99516071190675) (lf 1116988373152940076) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 8191093037137563779086) (lf 12953526425) (lf 12953526425)) (lf 9003074083391570215076) (lf 3391829)) (node (node (lf 121506572230805) (lf 9298276022413756923988) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325179) (lf 12617121852) (lf 17114325179) (lf 17114325179)) (lf 958547) (lf 1144000076923781148)) (node (node (lf 2751766537) (lf 974928) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1153030364848586822) (lf 7449731143) (lf 7449731143)) (lf 141304224653533) (lf 1117010364996714582)))) (node (node (node (node (lf 286739) (lf 900812294920142876) (lf 286739) (lf 286739)) (node (lf 1342130966965370924) (lf 108863664291910) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14832803989) (lf 140204578824383)) (node (node (lf 7379454317793297612932) (lf 9297942726354516951070) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538661720085) (lf 108861046964236) (lf 33538661720085) (lf 33538661720085)) (lf 69825498701911) (lf 3195173)) (node (node (lf 14429659287) (lf 1144031961552699436) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 9445615752638705991700) (lf 35738222026781) (lf 35738222026781)) (lf 1621361843396968488) (lf 3211631)) (node (node (lf 999886538786652302) (lf 98415686582284) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 14898937936) (lf 565315) (lf 565315)) (lf 8121131061) (lf 1144006673993547816))) (node (node (node (lf 4630618117) (lf 1035913683047645212) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 639585919246123016) (lf 33538124849165) (lf 33538124849165)) (lf 118211661586583) (lf 8658067553)) (node (node (lf 86871083442310) (lf 7822203205952626606120) (lf 86871083442310) (lf 86871083442310)) (node (lf 417831) (lf 882782498147827724) (lf 417831) (lf 417831)) (lf 70925010313297) (lf 3391803)) (node (node (lf 828746454143238280) (lf 1026930678283665460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570745373) (lf 130852219371546) (lf 68723570745373) (lf 68723570745373)) (lf 7449960551) (lf 3416479)) (node (node (lf 99517145063587) (lf 1112518860265586708) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 8191147092427720228900) (lf 127008023044231) (lf 127008023044231)) (lf 2089207) (lf 109963243552820))) (node (node (node (lf 4764803079) (lf 9297996768450533867548) (lf 4764803079) (lf 4764803079)) (node (lf 855780697969049742) (lf 8117306057544056471560) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711852233) (lf 1157564758855778496)) (node (node (lf 14161191059) (lf 9150539916047970631720) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 84671925010446) (lf 3825639465) (lf 3825639465)) (lf 6778560549) (lf 3227975)) (node (node (lf 15944730714125) (lf 9372081002112122585152) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523358271) (lf 140748495257636) (lf 8523358271) (lf 8523358271)) (lf 909361) (lf 783712106733486108)) (node (node (lf 11342766243) (lf 11811577904) (lf 11342766243) (lf 11342766243)) (node (lf 1486246157188972610) (lf 8707854091473201627184) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 70926889492541) (lf 117661167124566))) (node (node (node (lf 1188972293469052934) (lf 9371954881531346681884) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751733905) (lf 6493893502061884063756) (lf 106114751733905) (lf 106114751733905)) (lf 1810525) (lf 3260685)) (node (node (lf 99516071190661) (lf 1135006070465789996) (lf 99516071190661) (lf 99516071190661)) (node (lf 9150449853405299277976) (lf 90169885884436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407143526599) (lf 3424599)) (node (node (lf 121508719730837) (lf 9298185957018279116896) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 130854501072956) (lf 1581121) (lf 1581121)) (lf 2056437) (lf 1008893187614048286)) (node (node (lf 92919941079177) (lf 16577691740) (lf 92919941079177) (lf 92919941079177)) (lf 7449731087) (lf 139104664395965) (lf 1135030261064368224)))) (node (node (node (node (lf 1106053) (lf 8412471988117571960860) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 135805658841168) (lf 3288702989) (lf 3288702989)) (lf 9003002017000365523092) (lf 9445881518900173848766)) (node (node (lf 147336437276676) (lf 9298194927933650157598) (lf 147336437276676) (lf 147336437276676)) (node (lf 103916265447589) (lf 129751768203276) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 3162411)) (node (node (lf 14429708439) (lf 1135043453861691436) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 999880487445594132) (lf 68723570860085) (lf 68723570860085)) (lf 1007723) (lf 3391859)) (node (node (lf 1335331) (lf 16577052686) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 122060555403356) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16980582645) (lf 105562780467244))) (node (node (node (lf 9463472261) (lf 900815593455075356) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 90169080578056) (lf 1433647) (lf 1433647)) (lf 14430150857) (lf 8657838145)) (node (node (lf 79724190736521) (lf 900822191330246696) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515687) (lf 8707754992490189996044) (lf 1515687) (lf 1515687)) (lf 17248821469) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 9150539925943575281722) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187741) (lf 9445615755937240875034) (lf 106115557187741) (lf 106115557187741)) (lf 110621361574202983892762670) (lf 3383707)) (node (node (lf 125906229469349) (lf 10335739930) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789254) (lf 990882084149657636) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17249018041) (lf 109963646206010))) (node (node (node (lf 10134560903) (lf 1035937875927810076) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 8117450172732132589576) (lf 26941189365801) (lf 26941189365801)) (lf 15101141145) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 9150548923247225389096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 107761669537806) (lf 3825541145) (lf 3825541145)) (lf 125909316706469) (lf 3260747)) (node (node (lf 51131384569883) (lf 1135023667752697940) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 11811815472) (lf 4228243487) (lf 4228243487)) (lf 893009) (lf 109961632940060)) (node (node (lf 11745419427) (lf 16577429564) (lf 11745419427) (lf 11745419427)) (node (lf 1941725) (lf 1153029265336959044) (lf 1941725) (lf 1941725)) (lf 114852675792889672658288700) (lf 136352864796792))) (node (node (node (lf 110511187370119) (lf 9298194926834138529820) (lf 110511187370119) (lf 110511187370119)) (node (lf 864788446912512144) (lf 8707502790911056789516) (lf 864788446912512144) (lf 864788446912512144)) (lf 53332555767837) (lf 3211535)) (node (node (lf 7822122132367603810436) (lf 1135009369000722476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105016045559963) (lf 108861583835156) (lf 105016045559963) (lf 105016045559963)) (lf 1108012517094375590) (lf 3277149)) (node (node (lf 990895282651873420) (lf 9372063005305799114848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421873) (lf 120959433146436) (lf 106115691421873) (lf 106115691421873)) (lf 2056439) (lf 92368640770088)) (node (node (lf 101716168319113) (lf 15839158380) (lf 101716168319113) (lf 101716168319113)) (lf 14295916691) (lf 9445872513899808129212) (lf 1117019161089736806)))) (node (node (node (node (lf 1335431) (lf 9371702679952213475356) (lf 1335431) (lf 1335431)) (node (lf 7315234853) (lf 1153057309192093790) (lf 7315234853) (lf 7315234853)) (lf 12618104419007622332438) (lf 8658083965)) (node (node (lf 10537279629) (lf 109962437427240) (lf 10537279629) (lf 10537279629)) (node (lf 134702859460773) (lf 738667310071709708) (lf 134702859460773) (lf 134702859460773)) (lf 123160269340830) (lf 3326251)) (node (node (lf 1261038683667218452) (lf 9150539919346505515054) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738221977645) (lf 96767358402586) (lf 35738221977645) (lf 35738221977645)) (lf 68726792478765) (lf 3408249)) (node (node (lf 15235080355) (lf 693635709898276884) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 129757271130206) (lf 15369674949) (lf 15369674949)) (lf 16980549813) (lf 123154966773804))) (node (node (node (lf 10000375941) (lf 9371729701549977747484) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 108860778528776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16711950551) (lf 141304358969537)) (node (node (lf 79724123619464) (lf 954873083440300072) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466519) (lf 1062926485121794060) (lf 1466519) (lf 1466519)) (lf 15369789603) (lf 3178821)) (node (node (lf 102815008792731) (lf 9150620990736868098106) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 103365099356196) (lf 139101174472885) (lf 139101174472885)) (lf 17047609518) (lf 3539327)) (node (node (lf 1026919682362613922) (lf 891797393312735258) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13490512009) (lf 1153011673150914596) (lf 13490512009) (lf 13490512009)) (lf 8389615675) (lf 1135009370343440442))) (node (node (node (lf 11208351879) (lf 9150539909450900865052) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 990866690986868744) (lf 4362477615) (lf 4362477615)) (lf 1117015867253227672) (lf 3383707)) (node (node (lf 46731190542357) (lf 9150611973642008690728) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 122055320911886) (lf 12416622761) (lf 12416622761)) (lf 1099008066820260036) (lf 3211601)) (node (node (lf 51131384569869) (lf 1135032463845720164) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 130853695766576) (lf 12953575583) (lf 12953575583)) (lf 1056817) (lf 1026906486611935260)) (node (node (lf 15503515783) (lf 13289021510) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 9445732872617296904260) (lf 6376005711) (lf 6376005711)) (lf 141304224768189) (lf 1117009265485086804))) (node (node (node (lf 110512261111941) (lf 756691601769955358) (lf 110512261111941) (lf 110512261111941)) (node (lf 483379) (lf 666609716033650700) (lf 483379) (lf 483379)) (lf 12839366271999406669852) (lf 3277077)) (node (node (lf 7822230220957885309060) (lf 126457259802668) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855787295844221082) (lf 130851816718356) (lf 855787295844221082) (lf 855787295844221082)) (lf 6913040425) (lf 3277151)) (node (node (lf 87421577519247) (lf 9372081032898448162936) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197728441) (lf 140750642741316) (lf 141300197728441) (lf 141300197728441)) (lf 2056403) (lf 109962438246440)) (node (node (lf 792726454291169416) (lf 16577839214) (lf 792726454291169416) (lf 792726454291169416)) (lf 51132995625029) (lf 115457138711704186634747966) (lf 6198817663272125448220))))) (node (node (node (node (node (lf 286725) (lf 756690502258327580) (lf 286725) (lf 286725)) (node (lf 3959808045) (lf 990895278289027123) (lf 3959808045) (lf 3959808045)) (lf 14295916693) (lf 141304358887647)) (node (node (lf 6198790635083801870468) (lf 1026907583170314270) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466531) (lf 96766418878476) (lf 1466531) (lf 1466531)) (lf 1135030266232471708) (lf 3293467)) (node (node (lf 10268893331) (lf 1135023662652096556) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 8117360107336654782484) (lf 1548349) (lf 1548349)) (lf 827433) (lf 3178861)) (node (node (lf 122606218043535) (lf 74772159815688) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151792) (lf 130855172161606) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 8389599349) (lf 1035920282936459304))) (node (node (node (lf 4630585349) (lf 109961632120860) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 8190984947447971807240) (lf 59926672416805) (lf 59926672416805)) (lf 14967038103) (lf 8658067577)) (node (node (lf 1216014783430770703) (lf 1134999473395957800) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002839869819446395028) (lf 8191147079233580695564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690051153) (lf 3359031)) (node (node (lf 10268876937) (lf 7084387492795500675124) (lf 10268876937) (lf 10268876937)) (node (lf 33538661785629) (lf 120956614574106) (lf 33538661785629) (lf 33538661785629)) (lf 16980484325) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 81369229582356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 140753461313646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1040503) (lf 1116988374764159022))) (node (node (node (lf 1105927) (lf 900822190524940316) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 130851011411976) (lf 131403519221903) (lf 131403519221903)) (lf 15101239497) (lf 1157564759124410592)) (node (node (lf 1812111379) (lf 1135017068535447592) (lf 1812111379) (lf 1812111379)) (node (lf 2023591) (lf 8707863078881247084556) (lf 2023591) (lf 2023591)) (lf 59930162520133) (lf 3342661)) (node (node (lf 102265051635858) (lf 9371954901322555981888) (lf 102265051635858) (lf 102265051635858)) (node (lf 1135012671898681500) (lf 122056797306916) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 7449976881) (lf 711654512695427100)) (node (node (lf 1368103) (lf 11006271524) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 891809488611885104) (lf 745539) (lf 745539)) (lf 139654890217658) (lf 1135012668878323776))) (node (node (node (lf 1122313) (lf 8412724189696705167388) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 9445723832432693313544) (lf 106114751783081) (lf 106114751783081)) (lf 8255152219) (lf 3178765)) (node (node (lf 99516339626131) (lf 837768490630152236) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711688377) (lf 882783597659455502) (lf 16711688377) (lf 16711688377)) (lf 1099008066820014244) (lf 3424597)) (node (node (lf 103914386186381) (lf 9372062998708729348180) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 120958896275516) (lf 12819226783) (lf 12819226783)) (lf 1007699) (lf 86871082631198)) (node (node (lf 3288670217) (lf 2023504) (lf 3288670217) (lf 3288670217)) (node (lf 5302181903) (lf 999920069864292432) (lf 5302181903) (lf 5302181903)) (lf 141304224653501) (lf 1144031962760986710)))) (node (node (node (node (lf 548883) (lf 7822176177757792567324) (lf 548883) (lf 548883)) (node (lf 1342130966965354530) (lf 120952453726259) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14295802005) (lf 140203773386943)) (node (node (lf 7379454317793767399558) (lf 1026930676807270430) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 93091568025198314593337380) (lf 9395896332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332690001951) (lf 3227941)) (node (node (lf 10671546515) (lf 1135030259721961516) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 891794095449096212) (lf 68723839311931) (lf 68723839311931)) (lf 7449976939) (lf 3285391)) (node (node (lf 999903581552459926) (lf 1112510063635562508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 15838576720) (lf 581699) (lf 581699)) (lf 8389566549) (lf 95667175669804))) (node (node (node (lf 2483200005) (lf 1116978477548273692) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 81372987424776) (lf 59927477723173) (lf 59927477723173)) (lf 122609976533143) (lf 8658067521)) (node (node (lf 95667176464518) (lf 9150368779262130241576) (lf 95667176464518) (lf 95667176464518)) (node (lf 93696104730989123072213014) (lf 8191237151226128269324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1585337444088922192) (lf 3522875)) (node (node (lf 1269787) (lf 9298023806540972556346) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919687724) (lf 140747824168986) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8523735143) (lf 3441021)) (node (node (lf 125905424130211) (lf 1071938082557026324) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200129735) (lf 882795692287361060) (lf 126458200129735) (lf 126458200129735)) (lf 2023655) (lf 1008905282241953844))) (node (node (node (lf 4764852231) (lf 954873082634993692) (lf 4764852231) (lf 4764852231)) (node (lf 1071953480082833550) (lf 8117360100739585015816) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14295834777) (lf 1157563659344150720)) (node (node (lf 10403111059) (lf 9298113868637915480104) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (lf 64328745918533) (lf 3342663)) (node (node (lf 51129237069845) (lf 1008922878186094676) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 103365904662576) (lf 4228341807) (lf 4228341807)) (lf 8657952849) (lf 810733704497758236)) (node (node (lf 11745435815) (lf 12013928496) (lf 11745435815) (lf 11745435815)) (node (lf 1810629) (lf 8781713131959281877052) (lf 1810629) (lf 1810629)) (lf 70926889361469) (lf 123158725263456))) (node (node (node (lf 1188972293469052932) (lf 9150611967044938924060) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 105564995961000) (lf 6936615359831718608908) (lf 105564995961000) (lf 105564995961000)) (lf 53332555817045) (lf 3293453)) (node (node (lf 117110136316053) (lf 864793387331960876) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 96766955749396) (lf 1531963) (lf 1531963)) (lf 131407143297191) (lf 3490135)) (node (node (lf 846763051944411276) (lf 9150621011627589025888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 70922862567473) (lf 140750105870396) (lf 70922862567473) (lf 70922862567473)) (lf 2007267) (lf 1116979578671136798)) (node (node (lf 97318121824393) (lf 14898937907) (lf 97318121824393) (lf 97318121824393)) (lf 184724396580942) (lf 139104127525053) (lf 1144037460319125600)))) (node (node (node (node (lf 1204357) (lf 8486258964412544385052) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 1112518865097424988) (lf 7315267629) (lf 7315267629)) (lf 1761367) (lf 9408965512754617893054)) (node (node (lf 147337511018500) (lf 9372080983420424912926) (lf 147337511018500) (lf 147337511018500)) (node (lf 103916265447573) (lf 130851279847436) (lf 103916265447573) (lf 103916265447573)) (lf 140202833862815) (lf 3195179)) (node (node (lf 14429642887) (lf 1144050653250650156) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 1153002877057892372) (lf 33539064438813) (lf 33539064438813)) (lf 1941613) (lf 3506547)) (node (node (lf 303139) (lf 846754799298174990) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 129757136912476) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712114405) (lf 13422952492))) (node (node (node (lf 10000343173) (lf 8486285986010308657180) (lf 10000343173) (lf 10000343173)) (node (lf 3288719375) (lf 96766150443016) (lf 3288719375) (lf 3288719375)) (lf 16711868629) (lf 141304359002361)) (node (node (lf 97316511015053) (lf 7822257249148155150376) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515671) (lf 8781541968785162420236) (lf 1515671) (lf 1515671)) (lf 140752589668572) (lf 3375425)) (node (node (lf 10404369013426501156891) (lf 9298113878533520130106) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472891) (lf 891797393983979546) (lf 139101174472891) (lf 139101174472891)) (lf 140203773452463) (lf 3408255)) (node (node (lf 125905424130181) (lf 16577151002) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121478) (lf 999889283538616356) (lf 126458200121478) (lf 126458200121478)) (lf 1153058410315284664) (lf 954865385248292922))) (node (node (node (lf 11208302727) (lf 1117002669220626460) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 8191237149027105013768) (lf 3288719405) (lf 3288719405)) (lf 16711950489) (lf 3252619)) (node (node (lf 1220629) (lf 9150593959243499175976) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 108861181181966) (lf 8120639529) (lf 8120639529)) (lf 134706081079461) (lf 3293515)) (node (node (lf 33537050976269) (lf 1135030264822464608) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 120958090969136) (lf 8523341871) (lf 8523341871)) (lf 892977) (lf 954848892573876252)) (node (node (lf 15503515811) (lf 13154803780) (lf 15503515811) (lf 15503515811)) (node (lf 1810573) (lf 8191345268403510935620) (lf 1810573) (lf 1810573)) (lf 114852565098911132447113276) (lf 138551888052348))) (node (node (node (lf 84122371432581) (lf 9298275991627431346204) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995911824) (lf 8781289767206029213708) (lf 105564995911824) (lf 105564995911824)) (lf 68725987057693) (lf 3244303)) (node (node (lf 7822230220957885309074) (lf 1144016568389681196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001528627387) (lf 9932767252) (lf 138001528627387) (lf 138001528627387)) (lf 1108016365720617126) (lf 3342685)) (node (node (lf 990895282651824268) (lf 9150621013826612281444) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197744829) (lf 122058944790596) (lf 141300197744829) (lf 141300197744829)) (lf 2023651) (lf 783718703803252776)) (node (node (lf 101716705222793) (lf 15838666860) (lf 101716705222793) (lf 101716705222793)) (lf 14430134419) (lf 9335178535360133824700) (lf 1135033559599251558)))) (node (node (node (node (lf 1335443) (lf 783712100156801052) (lf 1335443) (lf 1335443)) (node (lf 4094009357) (lf 76974940848136) (lf 4094009357) (lf 4094009357)) (lf 12618104422856248573974) (lf 70927023841377)) (node (node (lf 85771571798148) (lf 954855485616783400) (lf 85771571798148) (lf 85771571798148)) (node (lf 134702322458773) (lf 8117306059743079727116) (lf 134702322458773) (lf 134702322458773)) (lf 139653010940062) (lf 3359023)) (node (node (lf 84122774184073) (lf 9150593962542034059310) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 103364428267546) (lf 35738221977629) (lf 35738221977629)) (lf 8389501029) (lf 3424633)) (node (node (lf 1017911383462019235) (lf 9932529684) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026937276696404100) (lf 130856782774366) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16443547861) (lf 125353990062124))) (node (node (node (lf 11074117765) (lf 6862999529118679597084) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 9127460872) (lf 97318524477583) (lf 97318524477583)) (lf 15101255833) (lf 141304358772929)) (node (node (lf 792713258540826760) (lf 1008916278968844328) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564839) (lf 1152998479011381260) (lf 1564839) (lf 1564839)) (lf 15504007331) (lf 3195205)) (node (node (lf 102815008776339) (lf 9298276008120105762874) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971869) (lf 107763145932836) (lf 139100905971869) (lf 139100905971869)) (lf 139654017630382) (lf 9664225324)) (node (node (lf 1026913085091496068) (lf 84667764465690) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490495625) (lf 8707854084876131860516) (lf 13490495625) (lf 13490495625)) (lf 8523833403) (lf 109964048859200))) (node (node (node (lf 13355835527) (lf 9298113862040845713436) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 999873890375827464) (lf 35737416605737) (lf 35737416605737)) (lf 1117015867253129368) (lf 3178761)) (node (node (lf 46732801155093) (lf 9150620980841263448104) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 129751902421006) (lf 12416622745) (lf 12416622745)) (lf 1099008066820260004) (lf 3244369)) (node (node (lf 10478164998020038606868) (lf 1117019164847833190) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 140749300564016) (lf 17114341567) (lf 17114341567)) (lf 663601) (lf 1035913685866692636)) (node (node (lf 8486285992611741450374) (lf 16577511494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 990900775847329862) (lf 7449747535) (lf 7449747535)) (lf 139105067180221) (lf 1135023663994601556))) (node (node (node (lf 92919001391241) (lf 900812295054360606) (lf 92919001391241) (lf 92919001391241)) (node (lf 417827) (lf 84671790792716) (lf 417827) (lf 417827)) (lf 12839492374438441861148) (lf 3375385)) (node (node (lf 1237015) (lf 136352864600108) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 140747421515796) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 991335) (lf 3318163)) (node (node (lf 122606218076311) (lf 135805658841139) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197728433) (lf 13288210502) (lf 141300197728433) (lf 141300197728433)) (lf 2056371) (lf 954855489643642920)) (node (node (lf 828755251310133384) (lf 17180917811) (lf 828755251310133384) (lf 828755251310133384)) (lf 64327672045637) (lf 115457138711704186634616894) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 155655) (lf 6420223628153316507676) (lf 155655) (lf 155655)) (node (lf 1342104577880981538) (lf 107764152664132) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 117112149942421) (lf 141304358887615)) (node (node (lf 7379382255801213173892) (lf 1116979577059901470) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466515) (lf 103363488743436) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 3326235)) (node (node (lf 10671562903) (lf 1008923970718318636) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 8781442893991406600212) (lf 35738222026805) (lf 35738222026805)) (lf 8120999977) (lf 3244397)) (node (node (lf 122608365592719) (lf 12013633548) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231119024) (lf 140750776959046) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8121131109) (lf 1116985076229275688))) (node (node (node (lf 1409392645) (lf 954848888547016732) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 9445363544462503018504) (lf 33538393350157) (lf 33538393350157)) (lf 14430036119) (lf 70926889590881)) (node (node (lf 96217938927759) (lf 1144006672784916520) (lf 96217938927759) (lf 96217938927759)) (node (lf 466995) (lf 7231970430594467725324) (lf 466995) (lf 466995)) (lf 70925010329693) (lf 3424567)) (node (node (lf 12416393365) (lf 9297996781644673400884) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 122056126218266) (lf 68723570810925) (lf 68723570810925)) (lf 16913375460) (lf 3375485)) (node (node (lf 88255274414891845003001860) (lf 98416223453204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 792723699739787300) (lf 127008023060679) (lf 127008023060679)) (lf 974935) (lf 837768496401563700))) (node (node (node (lf 1006706695) (lf 8264979100320919928860) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 140746616209416) (lf 131403384938639) (lf 131403384938639)) (lf 16711950549) (lf 1157564759124410560)) (node (node (lf 10134659219) (lf 1144024267790204968) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361316282518) (lf 9445732841830971326476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7315693637) (lf 3162439)) (node (node (lf 102265185853586) (lf 9298276011418640646208) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564735) (lf 129753378816036) (lf 1564735) (lf 1564735)) (lf 1056879) (lf 756690508969213980)) (node (node (lf 3154452519) (lf 12013830180) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 1062946276331094064) (lf 876611) (lf 876611)) (lf 2072701) (lf 1144019868133081152))) (node (node (node (lf 1188963496369373188) (lf 9150593952646429409308) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524493969) (lf 9445732839631948070920) (lf 97318524493969) (lf 97318524493969)) (lf 6241869851) (lf 3195149)) (node (node (lf 117108525670547) (lf 864790088797028396) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416524441) (lf 8781650056275731136526) (lf 12416524441) (lf 12416524441)) (lf 1892455) (lf 3359063)) (node (node (lf 121508719730843) (lf 9372081013107238862932) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 122058407919676) (lf 17114325167) (lf 17114325167)) (lf 111830139851395718072385586) (lf 109961767157790)) (node (node (lf 89462576903014139050622984) (lf 14764703795) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7449862223) (lf 1153042459476590672) (lf 7449862223) (lf 7449862223)) (lf 141304224522429) (lf 1026943870007279712)))) (node (node (node (node (lf 548899) (lf 7895963154052764991516) (lf 548899) (lf 548899)) (node (lf 1342130966965370914) (lf 120958292295760) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 16443416725) (lf 9445881521099734106334)) (node (node (lf 7379454317793767399556) (lf 9298113863140357341214) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 93091568025198314593337364) (lf 120955675049996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 69825498701855) (lf 3309861)) (node (node (lf 14429642899) (lf 1144037459110920236) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 8781541973183208931348) (lf 33539064504365) (lf 33539064504365)) (lf 893035) (lf 3482023)) (node (node (lf 999903581552459918) (lf 9529876494) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 15972810832) (lf 1613893) (lf 1613893)) (lf 7852564565) (lf 98965710602284))) (node (node (node (lf 4630683653) (lf 1134992876326191132) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 666607517010395144) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 8658034785)) (node (node (lf 95668115996815) (lf 9297942731852075089960) (lf 95668115996815) (lf 95668115996815)) (node (lf 1515699) (lf 9445615748240659480588) (lf 1515699) (lf 1515699)) (lf 15101321437) (lf 3277117)) (node (node (lf 32437673631771) (lf 1008916280176803898) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714816837451367415836) (lf 8707709964190497603610) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 7449927727) (lf 3539325)) (node (node (lf 125906229436579) (lf 10335182874) (lf 125906229436579) (lf 125906229436579)) (node (lf 117661167575174) (lf 8117450188125295378468) (lf 117661167575174) (lf 117661167575174)) (lf 2023639) (lf 1135006071808557108))) (node (node (node (lf 4764917767) (lf 1008916278163537948) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176731410574) (lf 8117414143935113560072) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16711852185) (lf 3162371)) (node (node (lf 14161207443) (lf 9371900844932887904296) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 96766553096206) (lf 8120639541) (lf 8120639541)) (lf 59930162274341) (lf 3162443)) (node (node (lf 33537051025421) (lf 1026937276695609428) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 107763951239216) (lf 4228341791) (lf 4228341791)) (lf 7449747505) (lf 837755302262030364)) (node (node (lf 11342766215) (lf 11812134960) (lf 11342766215) (lf 11342766215)) (node (lf 1941701) (lf 990899676335702084) (lf 1941701) (lf 1941701)) (lf 68726792364093) (lf 125357748519012))) (node (node (node (lf 84122371432583) (lf 9298185919634883772444) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318457376912) (lf 7231763265011608305676) (lf 97318457376912) (lf 97318457376912)) (lf 51133398294557) (lf 3326221)) (node (node (lf 117110136348821) (lf 109963645501484) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124059) (lf 103364025614356) (lf 4094124059) (lf 4094124059)) (lf 1108016365720846534) (lf 3178845)) (node (node (lf 990878240020267148) (lf 9298194964217533874272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 108864805060676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2007251) (lf 1134993977180651550)) (node (node (lf 101716705222821) (lf 14899634270) (lf 101716705222821) (lf 101716705222821)) (lf 5839167571) (lf 9445872513900345131196) (lf 1035953268285292644)))) (node (node (node (node (lf 1335429) (lf 9150341751067296202780) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 1071977664975962163) (lf 4094009381) (lf 4094009381)) (lf 12618104422856248672326) (lf 2105473)) (node (node (lf 147337511141389) (lf 810740295393443880) (lf 147337511141389) (lf 147337511141389)) (node (lf 101716973625493) (lf 140746884644876) (lf 101716973625493) (lf 101716973625493)) (lf 140202699579551) (lf 3244331)) (node (node (lf 7895918115861830975622) (lf 1144052852273938476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 9445732846229017837588) (lf 68723570860077) (lf 68723570860077)) (lf 8389501035) (lf 3252619)) (node (node (lf 11208532131) (lf 78070694699022) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 130856648556636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712114357) (lf 116557896908844))) (node (node (node (lf 11074084997) (lf 9150368772665060474908) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 103363220307976) (lf 61026184060943) (lf 61026184060943)) (lf 14430150809) (lf 141304359002305)) (node (node (lf 97316511015049) (lf 9150422822457658785832) (lf 97316511015049) (lf 97316511015049)) (node (lf 2023609) (lf 990868890010124300) (lf 2023609) (lf 2023609)) (lf 1859683) (lf 3440961)) (node (node (lf 10404369013426366930962) (lf 8486511182484352008250) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 999883785980477466) (lf 139100906021045) (lf 139100906021045)) (lf 17047609574) (lf 3441023)) (node (node (lf 125906229436549) (lf 738675004706947098) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1062939679261327396) (lf 13490512069) (lf 13490512069)) (lf 2056315) (lf 1008908580776837178))) (node (node (node (lf 13355786375) (lf 1135017067730141212) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 9445615746041636225032) (lf 35737416622121) (lf 35737416622121)) (lf 16711753881) (lf 3318163)) (node (node (lf 46731190509587) (lf 9298167911833444024360) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120639513) (lf 9530114062) (lf 8120639513) (lf 8120639513)) (lf 130307497435301) (lf 3342667)) (node (node (lf 51129237020685) (lf 1035953272043389028) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575611) (lf 122057602613296) (lf 12953575611) (lf 12953575611)) (lf 8657936465) (lf 963856091828633628)) (node (node (lf 11745419399) (lf 16577495108) (lf 11745419399) (lf 11745419399)) (node (lf 1941645) (lf 8707854102468317904964) (lf 1941645) (lf 1941645)) (lf 141304224768237) (lf 139651399680126))) (node (node (node (lf 92919001325701) (lf 9372062967922403770396) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 9445372553860781031436) (lf 1466419) (lf 1466419)) (lf 68725718556701) (lf 3326223)) (node (node (lf 7822230218758660702340) (lf 1135012667535654956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001394393243) (lf 120956211920916) (lf 138001394393243) (lf 138001394393243)) (lf 843877) (lf 3162463)) (node (node (lf 1302559) (lf 9298276032309361573990) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 129755526299716) (lf 141300197744817) (lf 141300197744817)) (lf 2023603) (lf 837761899331797032)) (node (node (lf 6789194545579406164104) (lf 16577822828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117661972979858) (lf 9445872510601273245884) (lf 1135043455203901560)))) (node (node (node (node (lf 89070240841860) (lf 810733698323677212) (lf 89070240841860) (lf 89070240841860)) (node (lf 7315365933) (lf 6493884492663606050824) (lf 7315365933) (lf 7315365933)) (lf 14967038163) (lf 8658083961)) (node (node (lf 1171471) (lf 963862685005742120) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 8707601870102859120652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1144037465621446814) (lf 3440943)) (node (node (lf 10268893333) (lf 9298194936729743179822) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 107762474844186) (lf 68723839311925) (lf 68723839311925)) (lf 8389500973) (lf 3449251)) (node (node (lf 1351717) (lf 12013699092) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 140752387571806) (lf 1630279) (lf 1630279)) (lf 16443547829) (lf 136349106503724))) (node (node (node (lf 11074183301) (lf 7084360458003596869660) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 120955406614536) (lf 131403519221927) (lf 131403519221927)) (lf 16711868617) (lf 141304224751809)) (node (node (lf 96766755192972) (lf 1026930677478359080) (lf 96766755192972) (lf 96766755192972)) (node (lf 1564823) (lf 8191345237617185357836) (lf 1564823) (lf 1564823)) (lf 126459139874978) (lf 3227973)) (node (node (lf 837756402579759250) (lf 8412724209487914467392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1135012671898730676) (lf 108862657576996) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 909421) (lf 702645114417414168)) (node (node (lf 8412526037914533249156) (lf 999883785980239898) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514207752328) (lf 9445723847825856102436) (lf 110514207752328) (lf 110514207752328)) (lf 17114833147) (lf 963875883037933632))) (node (node (node (lf 13355901063) (lf 8265105201110486532124) (lf 13355901063) (lf 13355901063)) (node (lf 3288703017) (lf 1062924286098538504) (lf 3288703017) (lf 3288703017)) (lf 1117015867118911640) (lf 3211529)) (node (node (lf 83418980840616371454885892) (lf 9298194933431208296488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 130851414065166) (lf 16711622837) (lf 16711622837)) (lf 1062975421309026468) (lf 3260753)) (node (node (lf 86322065875085) (lf 1135043458961997944) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 107764756545596) (lf 12819325103) (lf 12819325103)) (lf 8657707057) (lf 1116978479159509020)) (node (node (lf 1384489) (lf 655411) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 1062958370958999622) (lf 5436465167) (lf 5436465167)) (lf 141304224719069) (lf 1144030863249358932))) (node (node (node (lf 110511187435657) (lf 9150341752166807830558) (lf 110511187435657) (lf 110511187435657)) (node (lf 417811) (lf 693631313797922828) (lf 417811) (lf 417811)) (lf 12839492372788973043740) (lf 3408153)) (node (node (lf 2080579607) (lf 138551887888428) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150620029082) (lf 738671708118220820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 843817) (lf 3490145)) (node (node (lf 105014032031887) (lf 9127223304) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197695665) (lf 120959567364166) (lf 141300197695665) (lf 141300197695665)) (lf 1859795) (lf 963862688898400296)) (node (node (lf 828759099802173576) (lf 17181892736) (lf 828759099802173576) (lf 828759099802173576)) (lf 51132995510293) (lf 115457101795695841518534718) (lf 8264852999531353325596))))))
set_option maxRecDepth 524288 in
private def p22178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca602e80b08e4b032407943638b860d8c17e472382f2315c00380a08e3f007407841ed83da07d4163471780ba02aa38ac0a300120822380c23517fd1bf611a80a28def014460f465580561952378c38b0de11b960a58c2c87270e2c1c9439787160e5a1c8c38b07210e561c58394882f169c20b44198b4e10622fec5a717e116c62d185b08837169c20d45a58b4a17f22ffc5a50bfd17ee2d285fa87430e341d043a5871a0e92146c27905190a4613c829087470e341d146b985063262356c6b90d591ace38f86e48d371acc34d46878d661a1a33bc6b30ced1b4639286d080231c94008468b8e4a1a2a376c7010dd91a2638086888dab1cac39446ab8e561aaa34ec7330d391ac637e86b08ca71c5c32946cb8e2e1b2a328c7230ca1193e391864e8da71c8c37b45678e2a159a1e5c6d307951b4636883ca8d9f1b541e546518d9e0f2a008c6510021194e32980108c9f193c0084bff87ca2ffa1aac35518e930862d68c4297d716b461042018b5a0802181c283060518562d586148c2716ac30940d3850e034a151c281054513ce2d684f289df16b4277470d8b5a2faa278c5ad09e113d62d684f4833b0a140ce442f8b5e10ba2bbc577190d1bee38686fa99c713b40ee4ce18776021a66fc29701e1337635e865e99a30e2c6684cdb847a309a66cc23d058d335e122853899ab00fc0de4cd3871a334611086f0999b014c6664ccf84420252666c055058d198e1108098811f1acc331408d811a004c0474ccb809632120e1c4b10c9506ee0e180170375332602d82470159331e0bd82c6998b05cc3a44cc3951a053c5914cc19712054c5914cbf803a03da65ec2e1070132ee5438cb996ca054458e4caf8cbe199e39286669953008465746f38de61c34360469399521a4a65bc051006a021265ac607049214ea17fc28306c20bfa659ccb302b6054c53e4cb3951e053c5924cb1851203da657c1e5181132b609b800b04191bc601584c70ca901b637886da80d701b4000806a9957037c33cc7170cf11a063408ca98e461aea375c71f0dd50bf614182fc994f014405980ac992318146484ca580a200cc05980889947004c00d81bc99430a5c1634c9f823203ca64ec60d093917d62b685790be9326e302853a9933170417e4c9785c60e0264ac4a708f9324e14b80f68d5f1c34357466f8d6619ba378c7250de13246258849c991f014405980aa991b03240a04c8b80420252644c5af0b561262643c2b90b0213c2629c14b18a5321601080688d071c3434145e1884612622edc5db0bc2160a641c40d01e532061438285003d31fe2d9864c98fb1b8437a83ed078211ea627c02b189d1c2637e870898f7010c1ce467f8b560d8c33f46118b56184263cc039077a0e7263bc2e903fd31d62dc85a50c3614c42fd4c73850203a416e82a285f70a0c17d4c71832a2fd2338c0670ce21c8c32e4c6f950a05445aa4c6d8cde143c35986d78dae0f2a635c6bd0db531a60158c67812a31961f68c638cde1acc37042fb86c20bea630c0950cd2317e03486618e2e198262ec43d09410bc613d812f05e1316e13d82f098b30ad415881888e631ccc3984c5788d205e40994c55989a025235ec7250d79314e0628093026631465fc8664989f024c1c98c4d8cde1acc3624c4b8d961c5c33a4c4997fa0282623c125010d1aa639986a8866f0cdc1804c4582a228c2621c1d109e519661ac8c4281b3036432c828e98870734132824a986716a46194c418846126a61fc5a905d230ca61ec3670a7130ee15e82b103fd16d62d482e90b691c762d485b48dcf1c74373428f84f20a3a307c5ab0b7e183a371c72b0dc51c86140833b05b2166c15146a58b5a1a9238ec7330e311ade35b870f8e3e1c72348c6910e1e1c8215fc28105b20a8a0c7c6a10e35062e0c582bf031d30e60a68a7c986f088457c4c358972136a388c5a90b2e0b7c2da465b8cb61c442b346a5897213ca350c72b0d4119fe2e186108cb31a8432c867f02350ab608d82ad0d4a19f2619c5930b6915f62be82c69863167c1524c2f94f230b60a88af698570a0c2d585c30b050a8614082a0854b0a041524c29824a022a127c7330dcd093612682bd049d309e0cb81dc8cf71c3433d45f785060bf42b982c6853f0a0414f45f38bee15ac2f943018506170418044e585060bea26fc5ad03aa12f4278438989be15b4272438587120ac41c24c258b3a136a611c2e703fd1c1e1bf8377058d1c0e21183ae8caf195c38146bf8e0e1a9e38b86be883b169c20e469f84760ab434f871f0d4d08060e884f483f707ec15982009843076425c84f0983f02ac0568089010e044c1b282e717dd3076391869298370e2c26380250729195604a86690caa1afc1ca4c1985b20e0a60bc66b182b1c343794c138716133c1ca4c118716133c0188394981f008c0f180688d33195c34c4c0d80620e2c1ca81a918171b0c347c6fd0d1d1a56392869497ef028c5fb869497eb00a45fa80949813012c0344c078062078426581a48e2710642b386e90e561c4a363c7230d8d301634587250cbd1a9639986a4980707c40444c018d261c8c3324bff809a028a5fec66517f71c8c3384bf98e461a025fbc7250ce52fd60d28bf38cd21a3638b868c8dff1c0437f4bf187de10625f7c5ad03a20b1a5f6c1ad036a007a46ec4f70a0a23725f5c1d109e1) (ReplayFast.packedGroup 6 0xe8a06ec73f0e9a03743aa48f387be0fb2476c179183d23ae0aa809291cf08ac04c45eb8bda17ac26d48c382d603d240fc5890b610c761908325062a2492183c31d0622207c183882286230c74185831111cd230670c88c309fa2302472c8f90a0623f218ec82111ca0c74476431f863e23dc475830711e50c7e18f88ed0626239a18fc30d063e239267bc02519ee38a2084c0ed1c4104160848105003d38a601280669c4f00ac04a4e2587be028a338c3df008e19c4051472397f22fec1f487229ab300ac6ac4e23821e007a710c5a10549387e086801e9c3b16e431485d30daa1cd270dc6a90e4d386628484ff12b9385e0158c55072538562d685ab0a6d384e02380689c2300fc0784655871619526e0c03f01ea03cc1408dc09c1f333404548bf917e14142848958917f230c28188be885f10bc1d3845e9893011c6244e0d82ee126a705c15108ce04ca704c6db1c0f1af46934e05884e2fba368c46107b61b42701c435075d380602683a4874701341d14dff8b9e11fa685c4671a1537f6379847e8deb1a1c37a4dfb87261bcc23d4d9182fe05ec6c8429582460a540784df98a1e08326fbc02702ae024a6fac04b074537ce0a88df18056024a6f7c3bb0116110c1d741d3803e32040e982c69bdb004c00d81c09bd716f462d4de98b1a11dc2e946b780ba02b2314c5b90bf513e602b83af087a021a19ec33d18e50dbe1b788c3118213e445f436f86de141c280895686df257427d895886930d2431482d10b621adc1b74de78b7e184264ac461192937160bc84691b8a02826f2c029045e02526f1c2390ce62ffa6f0c661193d36766ce8c8c8823016438344078822101a6efc15f191937766ed83ec8ca7194c33446e18cee1b826edc08f0dc13766302849e9b9337241d24dd784322cea6e8c3d91ba137560f1821917e9373e35c81469a9f0f640108d4f1b9d374e36586dc9b9f012c32f86c91b9d374602580930cca19a436386611b9f0e946e6c4ff1995372e2a98b629b9313ec6044c1380621a4c6094dc7817234426e2c6770dad370e0c08c8c834b06540d24c0583c630126e0c0c7058d36fe1ca86c30d8a1a3c04781a5001201a26dec0b51a2135fe1198d7e980b008c2648d5f180a06926ddc195180d36e60928cb6980f00c46034c0b9816069234fc34d0d3d36de0ef826e9a5f0f8c6974db5811e01a26d9ccd91b6306140554daf8972160a6d6c031099e0e5a6d5c04d07ca02826d4c6730d7a306a6d3c427075d327e012839300ce0fe464f4da5991e0d946534235846a082628782089ac305146b081409b470eec37bc05707621bdc1d74da180ae0eec3814d9f84722ffa603cd171816301a37fc6d30ddd159e37f85669b3b0d840a24d27805e349a6cdc6d50ba12fc605a8bf09b3330541e54d978cba1b1c6434d9583aa12f40ce4d9180a202dc66c81ed1b21364e0bb8c8c9b23048c65b4d8f825204841634cf597f233d26c6c3e70ca133660558cd90159362e16e82a29b13354c04c4d87824a361602880b718e9360e0c28187058d33661b28cd89b0300dc02880b7180535fe0bb80b09afb19a43538c1a9af706bc00f4d7983c601aa649c127192535de28882089aeb016402d82c6998f05fc66346e387de106420086e30dd135ce1b184a09ae3006c0df4d6f824e047c1634725824a1c92614c035185135b60b187249ad700dc043808b03e202fa6b4c11d058d359e03082c69acb032401a840b024a03ca6b1c36105f9107e20f83f697fb02845fe80929ac30d8435c4d5f83c630226aec04700cd356e01584c71ab3354c0494d57989a33926a8cd5117fd17060d5801e85ff170417f4c71844607846384d558056088c26580951aa731341ca4d518ce6353e33380949a6f00ac11a8d3717fd353607880f30b420a826a5c3a50466352627385389a8f0864678c511032a33c2697c5110da132a66978ca89a2b0f8c68a4d4588420fda6a1c3e90e55320e0208c829a83108469fc0cb07ed34f600e81bc99ab33541514c4b87ca13a411c80fb874a312c5ff40f581f6005407a4d3b991634e66578c849a6f19cc3338d3584260252699c02103c6345c66e8c849a5f197c3338d2e9a630d7c35c4d2f8426322a695cd2b012534b60ab83ff189d34ae334866100cd1c5633686650d322fec38a4d29848614ea693c3ff07251c063808d258ce6199c04b4d238cca0262690c64d0c9616fc30a46358c6a17c2399c3eb0e65321e1f18c869a3f119c09b4d1d885a045a68ac4cb1a29346e36386ba9a33109c08b4d1789960e5268ac39509d21aec36383a49a270eec04445998b3217c2683cd071a15344601e809c9a0300bc6804d0f8d320822686c6050931342e062814d026534261638111821a044400f451b8b3a104a28cc3ff005e146c28c847f0de63392683c68119c9341600c80869a0706541044d01898e339267fc233014533f602b801e99f710dc1d74cf98a1e1b4267bccdd07291c16328870499eb1bbc23d4cf38a0a01a2678c239041133be23086d699db065c00f4ceb88ce04d2203c4070b051cee356873a99d3055c013809899cf0f2423e44d989a613642c14ce587fe0e5a26ec4b909b9337e30286489933337c1634c8789d20e9263ac03703e20212621c021012530b62878650983f011c0504bf1848a02ba399c0470472028a395c0470145)) (q (ReplayFast.packedGroup 6 0x83c4bf865b1389266619f813b0689265e137827105c207f24cac05103da01ec70f492f93ce32ac4ce420f87a6083a3d3c395066b31ac6ea420f80d20cd43d3820f132e2654015815b0126199c36d866d0d621a6413d8279043a24bc70b832f078611c41f6497d898209de2e38526841f32ac0d0827b04fa00ac02880b704ee02b42888233041e1a643368095043a27423d3c02b140a266471f899b142d1a5e14c81ba866b01a413d827d00561a5c293897d034232ac4c78051016e09dc0568335046607c4288820f0d3219b404a821913890cd613d827904ea0cd419d87a692fb17944db8999143238fc2a68a168d2f01a413d827d005613044be8d570342263c02880b704ee02b42888233041e1a5c353839492fb26dc4cc85491c7e285a13bc0b700a202ac71f827712fa26b46c889c2981700c460546e787d23712309c02f1a0d183e2c586e6863b183c309413382a204ca188c31d0621300602b8dee941b00846e843498b0a0d2227cc3bb09f114660188d14801f0f2428c400d801e0032475c02f11d50a5601a82949403017c68e49d9871634b24dfc02f19c926f601b8e5293770f9470045a586a216924dcc3511bd5042616e8108867b166c19e49b787a628324d2ccd50375268e288892e80d30f4c034499b84f609f410e8511012a300410649858cda144472e406980d2279a497c27b04fa0874106468382c63592329c6830cd637c2327c6991bf109fe1fc80f905322742034c02b00d232ac0d089df134609fc32789bb1336015c3818125137e375436d86670d7a37c41c983950292056c1fc84cb01ea26e414c89b68c9f32ac4ce89df04fe268c034864f0ca637c433386db1baa276438189ec8ca7032401a827704f605240ad89d113b20a540928c29075e1c0c07983b1084e27b42188bef094a0bcc497464f80ae276213fc3df00560e2c13f827d009a193c32986bb0db226141c949a393be0f7c015838b04fe09f474f864f0ca61aec36c897f1c9a261623983ec8e4b04946b541a182a237cc6288d1e80d33a64034815102ae0524015838b04fe09f44ef81a11c1a0fe423988f30db6004402689a31d3600d439241a184fe09f435d864f009a3a72034c15102ae0524015838b04fe09f474f864f0cca197435d86d9012a38341ca847311e626944de89850192327c034803f0342280274cc38b1d32194c74fc04712fd3a6674c8e9d877627624d1c3bb13453a6e1dd89ba9a3f09fc13d8d1e9d330e2c026865384fe09f401586531be130f661e8536989300dc624470d89721c3274bc3bb185132ae015827f04f237dc1ff8caa9caf00fc72b4d578056355c6fb4cab82ae32ac3344e958716313a749c16319193a461ec8e4a980700dc6014e8f989a33a2746cd8f011534d60158d3499c3015c670468d8d1a1a5a745c0e3003d37561ed84a507d932866768ca08cb706542658dd48ba7196c39385d28de308a43784d7d804a08846be80949d1302d47304e8780ba390a6dbc2331b6d3a161c6846107c21942718c47b07b630547184c0b98160e52741c143028e03240ba4e8187d202826dacdb50d8938fe02880b71cc11b9e0808e3f0dce107273fc0c9027d33b60308cec87370e6c26d83d30825184e309867f06ba0d0273ecb1d02f22d9a65dc5bb0ba516866598cba82071234081428d8b4203b46c541a383460a3273dc70f0b6139e6127872697e706545f94e7786be092a73ac59b054105b6074816c9ce7086c5494e7184422d1a737c58b1c7d31260f881bc983b0d7c29d420b9892310a09bcc1d17f2082c10383c9001604da36ac6d50e352fce04a8bf3035104ce233813318a2025a736c4a3093116962de85a49cd70b6c2cf81b3054939a62608d589ccf14146ac42df85be0a8a6a5c2df0b2e0a82623c3e51a951abe04c832f0d5e19aa380c2130e01177e01a8c468b2b16542da45d98bbe1762732c05d003d396e21384ed058d23b61f488ec8bb317642c1435381861ada14fc2dd053d0ab62338e5a80db01b423e40ff8e56071c02380a10042019c07f83530559398e12286b69cc309140564e5f8036137c1d84d5f8046357a6cbc0570761351e25c84ee981319b434c8d468d0b00a41e3c21901290f160258d97181100361e2800d078e396c17786851cbb1a641064e5b85de054c09b4e5985b60a7a72bc299037139560b08dc29ca707ac0cb81b8826705440994e5189aa13442c14e4f80ba13ac1d84dc9804a1b6c36c86dd0d7a1b1c3308dc907290e8e1f283a29a9701345fd86c71a96028a367c1bd0376066414d85828797143c10f82ef07961b3c3418699026e002c6fc4e4d804a0e4a706c02b07250e8e3638bfb009a0e8c05084151c19392e02583a49c9308a404a4e47811e01aa722c42901a20fda721c3b70e0539061bc826c8bfb17942934103820617f271fc2cf0b6137760108ddc9acf017c6b34e3d858607fa71dc07d05ce04aa71cc15516d138a602383df0cca19a45fd8661014602840348e2901fe0d4c0e382ad85a60ab26eec04707be3774033445f824a117a71bc4cb1ab138d600e801701ed32fe01f8cbf038110061f784009c670d6c7154e318dbe0fb2717c35b031a0ad41c14c6598ca024a716c05d075d1b8e08186e29c570b8c1c14e2180fe22fa6b8c0131ae1063e0c782909ac705146b181409c3300c468b48f787ca) (q (ReplayFast.packedGroup 6 0x3b6c7708eb91aca2cba4c7cf251e02263c6274ee196d2056c5ca4c4f99a208745b4498f99a200ac1c58ee11ab2024c62784c10cd20fe4330898f14853b8614c803f19a200ac0a48a431dc2197c35e8deb872a0e4c26083f91bd53b6e0f88eda9e4b334456e4f238666051a790c3951e3f13042934dd7843a375a714c3d907d929960e981d7058d298e7148c42840708745b1401184060042523ca4714c612a45324f1d96da12a45b343c187820f0c6564f1b82b62b4278cc17d058d2b9e773853887bb0f745734ebf8a223afa78bcc8b005638a278ac1491cd13c4e10c82a69e2308644e44f0f972a05445944f0d84322ef2785c1251b213c2614c8e57003a3c1e09280f09e0b08645a54f0384322d0a780ccd106e308645a3427784ee0dc277fc6bb0d8a2fec0478db69dc300ac77081df1c253bf610c8b409b6f384c6db872a9df7011c70983df1b6e028a622cc45147d3be60f88e9780ae3a5a77bceeb04de09d41ac87071c553bd61ae853a9a7b34f45b14ee7847e3b9a758c2871d613bce0b08c8c9d7f00ac75f4ef186fa09d2777c9991ddb0c0c19f4db9816e36e2775c281050a06e2774c18101553b9e12182c69dcb0e541c984c107f23b92297cbff0a5e26ea772c03f053205ac6f54ee394322d0a16cc28105b13b8601586970532395c260801d072a38443628119011e357276fcd8319b701740f484ed19b53b762588d0c9db700fc14c86971cae00740cc8c2501f1059e0b38d1502813b661be826c9daf0df41384ce9899e1afa626cce9189a26fa76ac3e90ca13b4e2cf8d8a9da3015c1d94ecf9ace10b41da40e182320382766c5ab0a79021602b80849d97007400b80f89d930a5c6b34ec7991632bc6ae4ec58b5216ac3254e5b8c9a19242d986071ace0ebc72d83b09d833b042424ec39ace1c0a760c44f0c9914ce2fc85329d7f0fac75ec2390e2b1c5404a4ebb894a31a2691c4cf0a4504de177814f026e348a299c4e70a65364614c8d909c8f077c7234d8d8bce36326e1c1631b853ae60a78b689d6f0a240dd4eb58056131c1ca4dff87fe11846ff4e9f818e3a7a649c03f19253ace0cc801e9d630a0407b4dd989623762757c12511853ab621183b51d5714d424c42d985b20b1a605c4cb18153aa633486a71c31342e10987949337052c57c461388ce184a1f3c3e71335103e207829d01ed1bd675486f51a153aa623383ff029a11ea753c29701e9304e1198c129d373a6c6ea4ea585de20821e5c46707951c4e0f181a48d7f0e541fec6bf0a450db61b68b9087f70ff41fd8712883f101420f48c38816230a650c03f19413a8e2ae8a349d4313b41da4e9f8192063220fc0cb083d3a6674c865e9d3b017421183b49d371b6c74cc6bd1c313a3e30485c49bd703e4681c01d038115567298b530aaa3a3a609cc131a0515c66fa85708247048c6f54e8f9ca62e3272ec2111b75394e2a98e1e8d2b034c2bf84da84131a541044e4d85020a140df41c38c0a070a70fc55d16b12f365e6858182d202722b8c0851b1e0a0414285710b02136c0df4e01806a047406380f29bf3154c5494df583e607ac1634df382c205126f7c107058d37ae14b8e109af704346bd4d038a1e086c6814dd188ce054c1e54db1806e07cc6d84dc9803a06e2461c2991185371612487289943058c74980c901f205ec0bf8ca0830f09240c380b09b6703340a34db1852e06e26c9c7090a45364606481611c2136360b384849af70d8409e818c9aef057c73f4d3d82aa2bd2696c051006e320268fc241015e0d6c13846e58dca347c0ab8b249a3f1b945744d1d836e35ea68ac0151a79341e1408285038133960f78297037532e62658b40996702446598cb899ab1fbc27e87f09957056c5c44c1782ea08ec0b9447d8056054423e8c17013131ae02c8db088fb119c0a8847c98a306040588019028d30a602d8cd8973f16b42d7805d07692bde57b815b02ae2bba57bcb6502aa2bda533cb6b02b62e5a4c2c02b029e0bbc4c280988aef15dc04646819a4e1a046854a47894a12ac5334a199d1e349a50bca47095628fa502c495092e116a4fecba509522e724f6c4a509562e7a4f3c4cb132b065460546f78b5a0ed22bbc0b70d6e090438b8e3f00a207d437b807b07620ebc2bb811317dd1bde0fa80b70d6e090411e87171c7e014464086f7133a0ed42d684df132927464fc89fb1b1d272e5a18b97138b06546bb49c387c637d24dbc04b1b91268e1228c9a933711a4328498f853232fc0dd811903be01aa4bfc4610a223632497c04b190d1ad60f7827c8d5f3614094869d80a202dc6d9437188fa0f041f6432d85020a0c1a142ab850e0a0c0a242a9821a041c70842a7968609fe0a88b1884f305846c942278192058401f829901f10686015822680d3068426080690056272c113cd531a69068603485270b8e06841e9827b04f200ac4f389cb13a2089c0ad86ae8343149c4ef85e500d2272c2af89fc80d301a40d0898e84fb0a4c0dd423b8192051a107c59f0541081e2b5857909c106861288069054e0aac154827b04fa09e401589df0342274410e80950cda19a434c86b10d4e268c10383950476130434e85270ab21ad42e38371065906864ef820f12fe266c1e9830513ce24bc0d0803f135e03240b0827f1b86393419a89ec935b21242848808933b16bc08982c69337) (ReplayFast.packedGroup 6 0x11cc6ac411b82360b4e2a4853f0d39046e2a484e880cf008402583e3071a318404a86650cd2199c36386610db63a444e1806707da14ac08082d30ca2046c1f884890cfa093c20c44e9840e0e341cf852900f62a345b88021025200fc1df88e709d224bc47d86c9043a1af46978b6302ce3b940b08b8908ce2c8a094c129168125a635e816691cf08046a384df03791fbe06481728e3f008414c803f0096332c03381df02321c7c72b46af80761602103c549040e01ec1eb83d116e228f40fa8b8c840f15241038a8c8bdb03446ae42078a9201ec51e85490d5e33445c6892f0d92199c35e87ef1be2081c2f68d3c8fdf2bd46938b888d5f152435783cd16e11abe2a48af50a921abc0108b89125e055c36486670cc51abe2a48b710d3b0f3c5c646938d3a19a230ac1810935178e2f1852684cf02c413380aa82531854094807b1479185603d83c514a108ee0c0823a8ae303246f943c58046078c1e241f58096321c68d8c1a8253012c28c4121845e313205bc0950cd219846af407b9c7e04844fd8121173e277403d80b7024216b427483bd0fa101ee090807b13ad048603d80511c7e04a40908615141104862b8803900a202dc1de8089010e07d40908cd88ae304a471f807b16f104a609480510ae2185601c8c808ae301ec4ea44f5877a177a09cc02911cd04a602880b7027202b405b8051047a090401c83bd025104e62a4807b16e104a66c7808680f701ec6c38e3f02522d24018807b0c2a04a401a8693016e38fc09c81df09ea131c60886c30d1e153610d81a489eb06546058217179904a629f8128827336e403d41298d2613d45a3407b8a9a04a409c807b132915362a681391c7e2ee471f854d02721a4c2a98bc0827315344b4813902522d0209cc5530fdd04a601980511b02361464086af016e329c11e8d85191e041c6d28051006632040f88dc70d260e3c0c6813902ca3acc09485710ad20a8c26d81ba8fdf25a42a686930fde2c044d589a91b0a329c6d2823d1b1d1fbe4b480330a9a1a4c02887ef1b8e36046c283d519022724357c6af08a632224e4c149005e27223f7c693168d15363f7854d0c291fbe3f786931c7e2e823f7c61509ea15366098ca689eb18540198693016e38fc793823d0482153427a8549033e0e3c1c48bdf09d2132c3f7454d80a22e7c2a68c811b1d27265cd8b95094a0ffc2308dfa92d301ec546869300f6150c54948d191a214244b449c5806e3baa4cace3f15291a7635383968d270f5c30ac07b1c7e2a542a48a8c8b8f129454845958a922a522bbc1df1815153605b83bb0aed0c0e14f808c80f73c9403d8f270466334471f8371168e1a4c181447d93e627dc1634303968e27145d0420780561af4790407b840e02dc03d8f2703e200dc7758d85048208f471f83031de23c046c7854d13a10c0e0f880371dd63614120823d13a6363a103c07b1e4e090476d838f1c7e375c10381f504ca08644e389c90d3a1854181420780f63bf46eb80b71c7e3bc410343039dfa081e2a48559174901ee7938241047a08cc76d802b071e014405b8e3f1dc6077c0f881f500f6020c13289951e56279c50c83d313fe02ac65c899d025a185425a82070b8e30fc22d83f907261b0c34c89cb13da11f2103c527040e1654181845b068203bc19f46158bca17f410386150c92114432349e78d3a279c4e44a198122014476083d3015632e409681731432031c6a64f2b93ce271a760c9951d8202aa771cee31e4b36147938241047a38fc780854913a13b8e79382331c7e36e41e989ff9dc627fc349c6931c3128660c680aa93ff3b8c4e58a191e4915362a689fe9e5307c41374f27816e01440564ee39dc62baa78dc54917413b6e71f8d811db63c6a792c9c515f53c6e05b87949e0327944f08d8e9db73bf410c857c9d8332e476089e715d53b06015814b1d82026265cc9e71392271c6638b18932b2d0465c89949d8319a43538395099615f62a48b488ae715cc2be4eb990a613f442a4e39843a28da6f5cf1b15b1274e10e89d282cf0a640b3498f8ce619d435e8661041b33cc1ca4167807e37aa098c131026a002c1e4820c802300447928cd10056025433486a7072a19943638e3919a200444c7816703e20eec01b802b012a19a435383950982300445f4e399706363627b89ba989f3ae4594498f80223c940158cd1012a19a43538395012a19a43308b2f14850d8606b8d1482cf00ac04a86690d4e38645a340e183e2328c0dd8c7505120382008c98f00223c940b38c4f19a20d844ec8b9519a22e346ac8cd10056024c33286c70cce1b6c6c681f1006e23cc2ac84f7094626ec5d18b8306fa179c600864c9b1b132c5a3416799a2059c6b2ce3915f1059e668899b02920d845948f01171a07c401b8cd113e627dc4ec8b950056059c26083950a921a9c5d086dd11e615642518ba31b1a0df42f38ec10c9a19242d9844b0c0e383a1b0ccd115f1059e0f8803702ce312435a8d15032e051417b83610d9e26746aec40307ed00466688f250022290c01580930cd219846ac8b2f808e33ca008ccd1171a33444c78f25148600ac04883df01762be477f80108ce315645b6401187160e4c023801081af07bc0f482c68023035c06d86711aba004432f498f9e0233444c781f1165e35642608697189d13ee3a384fb0eb92cbe10e838f0292)))) (q (q (ReplayFast.packedGroup 6 0x7c416e812b01d2038c0f481ab03620e741db8453003e05140318d1f015e2224644818c802f07f446c801709820b74134807f1946218c09585ad039e200c26f8ef505b10b061d483be802f07f41608017007e3362160c1fd098206f40cb88dd1c560b0477b48dd89820a0438388db8b5a218a46cc4c1117d1f46405850710a90a86151856f01a507f616e82a10ada0a7c6a5820f11b2237416e829f1a96083c13581fd11b6020c3e8895792b213f44ab47d189ee1f4246dc2dd03fa01c446d48dd90c613cc45f83a911b736540e748d985ba0a7c07180eb1a96083c0e5886b90c6200e0ea88028bef0b741ab85f719d20a82431c8d911ba236c4ba485f85ba0a046b381ce9007076c0e747ff80423b1a2fbc35705ba38ac40187ff0d720d8c17e857310be17da3ecc47708ea1f6242fc4b10c8a110c24c480399d231ca147c2310b9e0a3a3ffccf106ae323427247fd8ffa1ffc42f849110d51ffe247848d10c51ff63ff87fd0916200a678c2dd06ae0a8c674c56b05f9339e3ee875908e21d523eec7610fba11cc3f54827905220bc238882699b30b74151812b0b3e31222fbc3570bee06446bd838100b601ec00f803f025517de0cb85f69973347410741cf81d63a2a0e5c1cf039532562dd83510c521cd410a8d9a81ff19a4330866517f603fa62bc157141920fe234883e8a2f119c62b84a519e911e623084a507fe349c35d86c11d0a305428b84788b93172464a4c4b809a312a4fcc3e513f132b60128d53191503ee02683e501f5329e1ef86bb0d4e2fec36386dd1b5623dc24683ec8ce30f644fc867099231d7c648875b0b0e16c20e5c1cb003d32463af8c91193f14243a34c918ebe3244737874c99230b6c2cf81b309fa1d4c3ae81d10d4a12e40fe83b909c1117e206845e92ff0e2c4bf4c8f8056056c6c44a4d96b20f5c5424a4b949a2ea40f28a4a949b07840f18a4c8e27008c3894c6596d20bbc5944c61871e314a44ac03119d1222e44585311129236e27f88da91b3142427e850311b1314e6298b4709962dda0facb8117362e745ba81f51481316e73e8ad098a7131c2648b3c987f0af415881f6982736ac3708e28979b1af46f04bc182ae1602580c157094a0f6c2c04927843633c2492c9f30125243e046808900aa363a124c2490161242e74c8e12920f16ec2e88e1b18b5222614082db058d21061ad8190907b20f41878327064a212a41ec841107a0cac4934841862e0c544204883864e0c5c49248819102241c4418491121d2206485888109162222485c48d091e242a54fc30906460c6c4934a99932a368a207c03f081d28661c68d2e897f134425f4a09819236724f0c69d13c11b3e72686ce841b1984353820c940f060464849ff8776177a4fcc04d0c0a03ee29d85370466139c07d49f38cca19a436386a7137613dc1ca44bf833213ac25f49ef816a1552208ce61199210424f4cc3d0495279e2188e2c93b7088475e49d7802a3412126c537049927561d1866493a7005400c80888d2718c434949478c3e188c30d89468d2718b44bd409980561a4c04c497390862ddc2648a989087131c2658a9e907f009c62946a382b237fa344cda1017512f60ea84bd09e50a3e04b866d0cd61c2460a8ce70a450576147815d0d121a8a188c177082a127c2468b66860f0c1c1888843107a0c2441f484386360c3c4214945928a274c4a0862312e5274e310863312912516318862f0c3e25124e8c03f053207024e6c44b1c05082610486729397088475f49c9815a0d9405549c782a2024a3bcc3f5021e034a34dc0471d01096e3bc825b0ee91a1e343869b1959271634e8a06938701741d849b187be1caa4d5c6c7137526a61428281007e06fa4cfc2131d7d265614282871cc9264603d8554930f086469d478589fa14243c2492f85720abc142892e930b011460746eb80861baa4c0c2510aa924be14081ff03711a762ae869c91f700cc2954737843a3afa375c2850502135c0e0469d91f61a744e6873713aa154c37547378e6e261c4e3802b0022386426586c51ab219bc0a483d3012a0aac7894737930e00ac4c883df050a0a0c140828700221cdc4c080bb008e3bfc4c783951b6e0284260865f02ee0704333814707a600fc37280928e6f07c44e2469d939a1cdc34e8987016a39842a489f88d3b1a744ea8c8119a227cc03d89810cb6271c01f899f13b20f4c4f44737939a01ec4c0869d13aa0a1c009804500ba276c08d89f9048a23ec4c3853909ce3a4436486cd0cce1af40478c4302921cdc64f899e8d3b1a7447dc3d70aa627ca34ec07b13020a041438987004223ec009804500ba276c497899f081a1a74758492f8e6e283247dc98700f626041428287003e0104021899f138e1cdc62186690cc223ec6af89da91f7261c1428287003e390c4f783db0082267c39b8581094a0f344f447378292052c15589b08dd70f3c4f9469d81f204640a48d2a8cfb181425886488bdb1cdc375841a8b03009c632452b850a0a1c67e400b8056087404c89850cca002c5fc82ac89d31034113441980ba2e7c0f481ef0831122606482f71be510666c1826687970fe41134207884217b2094ccc7058e0904058411b82360f442a4811b040e00ec05a83d70b020f541f1838d02522e245b18b8d1b7a05240af83cb1645046e03d811b0a9228f21f8cc691c2e) (q (ReplayFast.packedGroup 6 0xbc419887bb028a007462485548f7700dc06985c119463acc3dac3af0fc91e2e14c819d039d1dc605f806f01611dbe3b582a48deb05e437a476d8ef2034c1f984588ed700dc65180888a8b16a42d783771382286c209c54508251d8e62e84b48dc70b14614448d891a339a2fbc0ed025515162a285f7025e1d6431387608bef1eec31387b68a8b1dac313876e88271d7c3dc812f0ed90d3e39687270e1e1aa41a789b90ff21e2c14f87de869f1ee43bb829f0f690c663b0874f0ec60d4448342119546084454e42f1802e0cec29342c187e6104a01ec1430ef1005e16e8017007a0af41c042a1869e0bc20b6ce7b0e59026e18c8cba807b005c2fb82dd11a6151404d803d02da0a842cb8711054618fc22b812503fe0b02150c09b0542005c3b886e28583202c1608833104a094c5a6477185ba07e461185c180ee01c42e046e3813600f40b6854511a60b743b886e3041d1dc645f87710d22005c229864507091dc639080170ee20494611477191a6151404d82a1007a05b416e8e750e421b8c075869112de22446518eb28dc71a440d9896f097222422fac7550b121d7a054c0510151163e1298746862f212443a8317105915b62c4858d10e9141e39885a4807b0f5401e44719026140c40b433d8a0a21b214fc2d5103d00f601e833d07ae17cc31f85f5002e0a7c238854511a61a44448896e88e30b7403e81fe853f0b7473a833d1a210a363af85030eb500f600b803d07090806423882910d100f601e809b11aa08042a2835b0d22005c2fb829f18460a3422b845508860b0449b428d81aa0a342b684c10fa2114c22087710ffa141c42d880110ea21842c784708a0f161c283880d0ff62064238880e8adb0f442b6829d07ae1b8c2808c350fa1140628088548dc7114c322447188e21b8a2b6c28d05ba083c42c886f10261f4452584530fb10a7e092803d85ba026c100829f054604ac01e85970b3e15b404e88dd9c7622fa2b6c03d00fe0272100c0e902e1026e46a835b0d22005c2fb8143028e0cf463980e904020e142b685970b3e0a7c04d81750966191204dc0150136345404183850c8a13e4432cc21036120462528b528fcb13cc1b747d18fa221423eec1f5172513ee27d875a8fb311c43b8c86710ca141c408454591aa0d6c2fb8149028615120d8c1b112ad151600b869111a6123c2d0853b07a6215c3b887d91656151458d47d9829e2a142a28a948ee32d342a28b6a8ed32e545b481531651123e1eb8554891b05243ec87dc86ef0ddc246877109161da2246c48d091e1f9246ac2dd002e0e02469c01705ba0d641c048d18156092a09bc21d026d22f61ad818c83af0d640eb82d885430b7407182a090530c5c414487f80c23a820fec62503f9080616e820090bf065c0de4857989e2a4a429c11b147521361f5850d13b51ade35b87bb062a1e8235bc32b06321e42248ccc316c50dde3f687e109221daa188c5ab0c8907f643a862f10d107d6426885708e2213a00bc5f7051a0b7414081fd002e16a42cb871108ae11541518c7306ee1c1c31f848501c6035c0fa8d110622202c27f880310a507d60fe82dd002e165c15185a905021c4438383770bee115c221845518e618fc31d828d090a038c092880304d2035c613853d1ace016c4ae8145093e02ec1eb83d111a607d4160c857108a0c5c41241f599820b040fa88dc858333040fa84ff117907d60fa84a500c715245cb401785ba018c1608017054604ac2cf8e20802f25d4160826900c607f42fb80e301d221fc468807f0d6e25bc42f8017077d217e1e88311828a168200bc0eb10fe0b0403180e903fa09a44ba829d11a21adc4b780e310c6136c75980450bea15d40d7807f0882114c00b85f702320a04676885f12b21a44383835b1aee127c18884fd11a6237466089ed148e33dc5b948d39b962da235bc29d01d61adc61a81bd032e335426f46b781c603ac1db84bd037a1adc00f48d1917e230425c88030d22224629d84f090ff07f414e80e301d625d4160806305020f54448887f117e0f3461a487f850207f416080eb01c60f5443f4891918221fe1e689588623224427f88b71146234c43f831111a922464688891122224ec188896c92eb0b744ba82a30e42167c29349758582018c0fe828101d6038c4ba88bf118207f426880eb01c609a466c88030d49336666c8ced09e133662768cd58d2214ea4bac3d7079e25624b7c96f0a1213f440a496f902e13fc438495d86b61e924acc07f04d20efc05d8ced173e1ca43838e32926f127c3fe8b6691bb25bc18c89368a03202c280885291b30fdc3e7c5c50b051a462d5835d05b10b06160806304dd079e16a81e70d2216c2160c2c100c61fcc3c242c180c60b043f987cf10c51fce1ac85ad03b20b623e7c2c100c60b7414087cf0f0e13fc3f947cf8b5a3b9c5f542c18bee1ee4160879e8f4b05140c446b78972200c1d484f2858308143d2420181d204aa031c26b03fa07c414685f70366099403181ab002e080416e812b0f9e0b040e7420183fa09ac0d98cd5002f005c2fb826503fa07a40f8826b09820a3416e812b01c603a403182010d6e2364229844112b222240a285ab031223724acc35b06ba2376281875f0f3e1fa43f1876d0f720c4618a831091b3140c3e9420185ba099414083bf03622fbc77a8200836313dc281895c80c7) (ReplayFast.packedGroup 6 0x18245bf811b172d09361b78017067601dc07680e30886049419c848501d60b7424d8b93054a0f5c12683770d220bc40e5826e854b005c19c807500ee0a6419d80ed090a110c1b7849b1726167c26e8539054a11cc440863b06390a9603a801700ee0a6415244738ff61c3c54e437186ba18421b7c5a900ee038c07582dd03a50c661eb82a587a20e22126c0bb049a030a0e9c35903ae074a126c5a906e609a416c805b016101de03a8457002e0b746188e6b025601dc03787a305e20a941eb83d1194a1c442cf85a906ea0b6461a824d184d0bc61ae863b070d0a9600b807505ba30c47358457089e1154221812b00ee01bc3d18339067612142d48331017e0dc471684d10e220dd431d82d909320a94053814301821ff43ee42a5984e14ec277410990022a22060c6e510522a3a03bc1b71cd616a41408765121d01d603b844f00ee03b4084801705ba01d41b9812b036207c4226836e80eb01dc07682dd0256030400b833900ee042403a80ed05e20cc419d830505ba0a040d88691086e1124226876b0b820fcc069812d0932050c1ad8191198e0e1c30b82a50eb61d243b0875f0b0e148418c42a593ee1f543ca852108ea1f9a0d8c0370fb103060d882f101820a9410987e4854b01d403b844d0f29030600b833900ee042403a8d1103620bc419d8ac1154603043d0851d0f3903060d882f1042a2b0203cc6270f3501d603b80ed1c76042416e812b00ea217c6518d151d6601fc21b87b480ef005c03b807901820df413585688183005c19c80c100f20cec15281f588e607d2152c017054a01e414c81b105ba203c1c38643104e07ec45f4827824a0a92407c35b06ba0dd43b1476f86b60d74250450784d61f7a03bc2a501d6005c19c809d018201e41ce829900ee0bc419d897310a2253c23b895a81830a94075801700ee06c419c80c1013a2a3a060c1b105e22e54152812500ee06c417880c113de2a3a060c76f002e0a9414c807903620bc4060837d0a0e086c47c476f80f20a94075839d002e0a640d882f10ede203c5eb476f972a133c5a142a5802e0ce43b782dd0256207c0d88077151e1dbc00b833906760a9403c876f002e209c19d851f0fa9211e1b98b5c905330e453c4473905211dc23989549053254c23a894c904f1dbc03b82f1002e0ce416e812b1526207e019809c901f13245d7476f85ba04ac03a8e3b00f2005c2b48375101e16a42cb876f05b1203e71d8079117d15a638888be8aaf026c6f485b911e901de03c855700ee15a446e480196e6055c578456980ee005c14c856900fa09ac0fd456980f2155c45f43718186264405f422984420dc203bc07903620bc400b833906620cec16e881f10020a9403b812b087a03ac0718299073a1d4c2b48e7f12ba38b41b8822f167a334c59f4077802e0cec19c8801054a155c03c82f100ee04943a9815715da08a457c4569854e08bc78742a58f421d2423b879680ef049400b81b106720cc416e82a5002a01dc0a286e50fa102a61ad835901510a961408373101e0a942b481ed121d200603c88010f29207e03c8795002e0ce419d848d1001203e0f8876a900308840d882f1172918762dd82a11c36026a2abc2dd0aae04ac00b833b067201e42ab8455100212343ca8017053206c41788f0d045e1872400c0170f46155c04880c28f470df4388476f90be0a922abc5970b5201e400b82dd024a0a9401b855700fa217c16c876586ea1c422abc2dd0b2e049415285a9002e0a043b5871106ea37d203cc45700f1040e1a8852d1c3901e600b83390676114c2ab848d002e203c03c83390aae0274220845303620bc40818c7900f61d945608553156d1d960088b728207187400b82dd02560a640718339013a0dcc0d882f106620cec182828102061a4416c848b142a08bc4c64103813a1acc08188010e1f086c56046b38dc6257230ec01705ba04ac14c81b11685155e00b880f06e60b7403f826b0256236c43582d88a0f2ef45df85571765122e3cc87a10f221e6c30e876f0f461c9c245850682071e643d087910f3e1d243cb879b0eca16ec3138de91cf2040a200c70f0d660a7c20081fb113d204e47187f31221203e178855480f30b74075807902551fee3fd8801845e3c323fdc22117791f961108bca8f77209c3f287bb12191f9623b847512011876313861d12291eee23989048edf1e843c8879f0b0a32ea2bfc5ad10060b622b7c849040a20da14dce73150506c600b81b10f760ce419882dd0536005400c801d01c6115421e8453096612bc1d786cf0286034c2b7857f054a21940de46cf86b6210403d838685371eec21e81b10f760a6c2d485750ad20b142d682dd024a114c1528ed10b821f9214dc7bb05360d740d882dd0c7a0e1c407828103da1a44367807510be1fea367c2dd024a114c3b7429b802e06c43dd82dd0d9e165c14d8800901f005c14d82dd0f7606c42cb880188a612cc140880106e607b445f4801870e0af40fc88be8d9f005c19d87bb089206c419882dd0502236436787fb824a0a92367c5790afe00dc2e086ce8363005c3dd82dd08a604ac22a8281053212cc0d888be86df0b642d6836e83631f7c1b98bef03611f7e61f83868f77005c19c833b05ba1214076812b002e0ce419d8485021200dc3dd87d983d6217a3ddc01706720cec24280ed089a113c20184370212))) (q (ReplayFast.packedGroup 6 0x27421e845301aa1a4416c853d075a2624788898313ba279403389fa839326d40a589a0820709341e982dd00ea0c7400b8453067201c421e812b0392040c03b83310182050c46081d30d9e1fcc6d0853b1a8d11ce2398221172911ce0ab8c36849b0b7400b833900e20c7421e80750256072408184730182114c2cf833106760a0423b81d3028a034412685ad09721f3a23bc01706720cc40a1447380ea167c1e6847309b50a9611082a488e701d422980770972230218ec45306390d4625d81ce863b0b74038807706aa0d441c3835b06390d562d688c086a3005c1b9835105b10c7600b807505320c7403887630d220d46401824c863b0f341e9838885ab3c4c14d42c5840a22b2152c99b16510a860a180c0849b01dc46041c9903e02e41ea83870ede12d2081c077002e0ce410880170672040c2298832829b0cec19c8839038a07243488835107616b430c884705b1040e0818077002e0ce4198814c83ef15b42c2885c829b05341028848829b14241028808820701dc00b833902061152097c35904d20e1a081c44900ee07dc16e8017060a0cc403b844900e204bc081858d029a074c12686250a12226430e887a849b163403b801706620c1447885bb110e0a84356872f013615442ea41d386ba12543678611117a1224095414d8b1a01dc00b8331060a053447889150c360d4470e85310a5a204a0a6c62509a21c9c35487310a12229c44c85b908e60a8443d412f80ee005c19d88a50a12244a081c47703ed01c60e98103025e01c423b863d002e0df430b844900ee0cc418281f70a3e0934152814d09ba22d20a6c2c50b0a25940a689b912c21aac3f9873506aa246a162c90706a2259428488ce854b0544526424d84be095446588cf116a22ac2c287f3192a14b446441f789c622720b6c075024a39aa0a6c3510a5a26e439d862880e3005c1ba837d089201d419d82dd029a05b446681b31cd603ac07181cb05b207dc2ba80710f1505b600b83050676112430b812f029a0cc449a863d12ce0c7438c807702da258a0a6c01700ee0cc419d814d127a074c28488b883a7005c1be807505ba06cc73580eb01c60a920a6c63d002e0dd403b833b029a25ec0e982d90b5a13f44bc41d380ee005c19d897b00ea074c735850911c1074e16280170676245c16e80eb01c6074c1028922829b04bc081863d002e0dd41be861700ea0c141a885bd049a1c6416a85fb0e6a1aac4dc8151029a13bc29082d90a3a39ac07580e3039514862cf85751342262414c819a8a3b01dc22988c089df04bc081814d08d6005c1ba80750b3e12e42bf8c2f07ae0f4426d42d580ee005c19d85310a5a0b5414f89210fe625da16ac075002e0cec16e82d5123e237c0d981cd03ee01f43fa42d585021fcc5f788ae849b1aa439884ee82db0b5422985b10b1216144a9412f85020b7400b833900ee0dd4097882d0a120934402412f82da0a0416e8017060a0cec198833900ee112430b83750c7a04bc28e88790aae1c64290824d1031155e2de83510e6208142fd88390a5a1fcc439451d8b76147c2e8856d0b0a216a0b6c01706620ce403b812f02da077c28e8509040a084441b4521802e185c224807706720cec43a829f10b91476284882c82db1c9c398828105ba005c19d83310672185c1ba863d025e14740b68831100a0d443148bef0a5a20aa28ec81910f22fbc1a885bd0bf614b4439416d8e4e1cc400b83310672185c31e812f0a3a206c0b683510c521fcc29688148a3b0a0416e8017067201dc1ba824d97de114c75c412f88a62112081c077002e0ce4198824d025e040c4d642118fe625ba081c12f049a084400b837d0672040c3f984b30a3a05b61028806820704bc126863d0c2e112403b801706720cec182816d102e2054406881b10321624081416d825e18f430b844900ee005c19c833b060a14842b6885b02da2172290c50910e221d40818876825f04bc108801706fa12cc28ec25f16a913be00b833b060a0d442de82a1137216942fd812d090e22f444587f30a5a224a18ec5bd0d521cc415089b90b4a0c7444744dd8a1224ca0b6c0170c2e0c1416a858502da32ea097c24d0c7a185c2248077002e0cc419d8305025e232c46788b5119a0d442c28e1d0a5a14c446487f311550936108801706fa01d419c82dd036639ac07580e30966093403e84dc825f005c198833b060a04ba26ec81f03e911ce4dc85a5063b04b424388bc825f18f430b8453096222cc18e812d025e22f443e431d918e26e42de86ad0e5e37a446242118c7a005c30b844900ee01d419c833106760c141088e6b08a612cc18e8455018204b4239889d114a226426e88a688e711cc271c509120513762688e1b137111ce060812d11fe1344239850911e113462c6855688e71c9c35485091372245222ac82d06df1424402431d85ba08442588453002e01d47358c31036e04ac2cf833906620f5c1e8809d194a01bc4208d1d02861a52108c01700ea0a6418c84b3002e0a6407180eb06fa0b7410882a5824a09360e581f68423005c14c837d024a030c525877280ef115403b41f58422084c10c8ba883370f5c1e884e280ef005c19d833900ee03b422b81f50502005c19d80750b3e16a403b80ed01c6110c19c848508ae0cc416e824d06b6257416c8e2d00b6073c0cd8571117a107c2c1849905e2) (q (ReplayFast.packedGroup 6 0x9bc68f80d682db1d1c1318750829b16fc2f883d30bdd050e172871c827f0d94684412f86ca37ba08ac59705bd041608a8e22802f041400b412b81e603dc14c8172820714441f186d681ff087c0ca84cf0a1e304444a8c0d0d860c4c32740ed84323afa075c2390052086438a40e3931623ec505409b8c0a022625885e080f3112c222864c80ef051c0b74075928e1a4c4a5406f804202546578cca80cf08cc712405b808e0f7c04a80ff1a7501560238cf6807b12ac5b8401785ba005c03a803d00de04ac14c80550632030a02ac09b00b601bc135801706fa00f416e812b0532015403b807509820ce40338bbf04321154044807880cf005c01e82dd02560a6404d805b06fa03b4033833906763c143dd409b80b6005c01e82dd02560a64076805500ce01dc03a84c106720cec04481c500f23c4c3dd4079851231140108b4304322fca02dc017007a0b7409580d500ea148400b803d05ba04ac14c80750632016a039c4a71715016e00b8373007a01bc19d833900ea167c03b806705ba04ac076829900e601e404481c50f760b6402a82d50176016c1e781cf09761382044c03d05ba04ac00b83310ae101e61be8319152d01ce00b8055007a0b74095829900ea0c6454740719272081448e406f80aa00f40338077002e0ce4198833b05ba0a0409580eb01da038c04e807106fa0dcc24689eb0ae20b6403786b31502104c561406f85ba005c19d833900ee019c02a803d025601c41be80ed091a01bc14c8f0280df01bc5cc4071802e0ce401e82dd025603ac04e829901da035402a806700ee0cc419d848d03ea1e5c3a487a10f221e7c037858901361cb420084410f2901be3d080790f3d015601e8067002e0ce419d82dd0bee121201ec017007a019c03b833b0622005c182833b06620ce403a807700ce00f41ba807103a60a6403781af036e007c0d986170b3e0a04044844d00fe1104081848d025e0154096813f0b4614243c4877d0efe1ddc2c283ef04f616ec65d80730ba504fe0968617025e12343fb87b90fb61f8c13d85bb0b1a169c1f785d31bd201ce25b8073069d04be246812e8207005c19c833b00ce074c03a81af036e01bc00f8089077601fc01e837505b201dc1be81b31992351c226848500fe12340818b54825f1d543a387610bea1d7c3a78cbb0daa0a7a081c1030f0a1e1a081c50904be1e7a044c017007a0dd416e833b06620ce403a807700ce0df403881d3053201bc0db81af0366167c044876d01a2040c2bc814d017e029c0a141038eda0344044837d017e050c053812d060a0e6c30b81030a1222ec44d88c5115222cc2c4834d0a3e241a081c95111fa24644af89310a3e16341a6890681a72154284880a81532d5c4088b5480e703442c186030322050a037c2dd002e074c14c8075036e06cc038803d06ea019c03b833906620cec140801900e601bc66681450b5a0154280407180ea167c00b833905ba207c037807118620d440cd4071802e0ce440f806f07aa0f4403a859f05323474160801705320ce4198881f00de01d468e807f016600f41ba806700ee0cec22c87790286064424b8644807b019c03b8075002e0ce419882dd03a60a64054807f00de00f46e383871a3a0d6c08181430ef2116201ec0a9027e01ec00b83730662074c16e812f007a0a6403a81af02da019c19c833b01a616ac03884b90392121420483d3184907760158c55072d07260d785ab00e203040a280d1028605340c886091b42351a069c0a9027e01ec00b83730662074c16e812f00de01fc01e829900ea06bc0b6806700ee0ce419d80d30312257406883550b8a0532069cd1d028603040698403090905362cf82811b5e01c209fc0a905ba04bc1c3835b0ee1040e1f9810301a502a601e801703a60a640b6806700ee01d419c833106760c1468880a906b60d741b9814d003204fc060846b090a0f4c21b81c9054a122a0e4c0c108d6127c1bb848b158a0854552414d9a2206dc044844d090a0a82054c0170672074c688803d053201d40db816d00ce0cc419d828100aa05144e9844d090a12345cc8559171101560608485089a243c0e48988807b0b7400b81d300ea06dc0b6806706720cc419d8281007a10dc226814d015202244e9895d00aa04fc348849f0ffa07741b98545121d07761c3835916ae1d2c2c78748829b0b7400b81d3007a113421b807502da019c03b806f1a3a0cc409781b7035e0a642cf833905020fcc0698103070e01ec0a181911b42053403884b90b06126430488e6838b07140fe8866838b18bc3158874829b16b4280410386b6050a01ec2dd002e074c14c807500ce01dc19c83310206207c6e3807f00de0e1c22c8d1d06b600f2081c2dd002e074c0cf816d00ce01dc0ee812f00fe11642d7810306b60dcc3b84103825e019419c838705b209440e2884f06720cc4081833906760cc40fb814d0c5e079c126880483bb005c0b680770672084400b81d3033e05b4032806700ee0ce419d8252815301ec0548386829b0ce419d8839100e05340ee424d840a212c126880884a71d2c3a387610bea1d7c3ac874904a609360e381dd8c4e079a0e9c07505ba049461841038ade20b2038c28105b233340ee406780ea040c735812500ea040c73580e301d6072c16e81030502005c03a81b300e21f7c1b98bef04ca39ac07583390a0e) (ReplayFast.packedGroup 6 0x89c36386dd089e3a441f6855909fa11d45bd85e512bd16c62e885b90afe012c2d88df90aa600442a48d4f0ab2174c5d18245043a2da476c81df190a197c32e86bd0d8e14b427b8e908b6317442dc857f0b8215242d883d3009617b42f785f709fe13dc6428cdd0a5917de0258e910d921b3435e808f19e614b22f7c3d9151e15644db8a9707da171c4d189f914d117b65cb8a95141a156462b81510292299c5d28afb03920df42f28299019226640a045c18afe16e41e985c088b3181422c45e19b060dda2e8c3d507ae17442eac55316ed17462bf85b907ae17442ea85df8a92174a2eac55307b21a744fb8b950ab226dc5d18dd5173602b44fc8adc815b091405a80ac8ba7154c5d045d18aa62d1a2e0c3d916862cf42a48559136e2d245a58dd5168a27e44d18acc8b73394c1e985b91ca516f62a98b588b730f3c2dc45bb9baa2d5a2dcc57f07ae16a403280c307b215745428b4f077e28344db855902b60fb45ae8b4d08ea17943ea45b18042009454445ab8aba2d3a2d4c55d16a916962ae8b5a8b4733746af459f8d0207222cec54916f1165e2ae85938a922d6a2bfc553170615fc2c3c3cf16dd15fe2bf8b3f0b0e196c54545878b0e0f445b7458d9bb637522c3c5870b1215fc59f802303fa386456a86c51d12023c4c2457f80ca15fc1df858916de16345458cd1170600942c98ad501760a943ca852d043a15642608b610bfa2e1a2c9c5890b0e15fc5b7858d151633445c18065077e091466b853b097a164c5b08363043a23bc64582ef0cce072436d8c5107a62e046ea8b7e8b2733445c183d316fe2764579858f93a2074472b458d87ae15d22c4c55d16a1161e2a48b848aff0f3c2bac553170515c603d885314890ca605d874883a30744352432582f20fa40a88bfc841f0ca419287a083b70b6c0d9820e83ab07540ed801e86cf0d9c532456f98de0722226c0f9089a03c22b6c4a5182515a61ec8e291ba60e922b2c3630289158e1ae82e50c760e0a0e6c1cd0a7115866608b62846f08dc0158d508aaf196429d454586122d3218dc31b169914f62df85930c69147615a8e3c831f0b3c0c78e6e85af0b5c2d842bb85761472081c38d0205117e1de845e8a630c8c441452f8c461a4a296c02b07290bc617282f08a4312bc62043e38b260f8a28fcec51cb5147615a8ece8017053c005439b8b3a0e6a0e3c1c70d3d141e0bc81c88a03143c02686e689df0cec60c435986b23bd2275cd8f18e900f601e8b7289c70bbc09844e197f61b1c29744dd8ce62f3433a44db80562492268c035017212ee0af809c896f12146b1449f80ae125e1dd8d6a8917182c29d4485850e034472842a385660a8c4de4483993e1d7a23bc4a9172511762ac8b5c88b30764352853684b31dcc12c878c88ab0af430384f08883120c2cc441395e20554544440195ee100453c8159151d10261108b8c880736c400e812288032bdc543412f85c60d6409782c7021612821f9c55d16990f8e31f8142875b102424243a39ace0ed206cc2cd01b10dde6ba80b081b3162c06c41d98a6e076429d43738c0a343421f864a86ab00a4115809486a312f400f434f8cd21a9c75a434d894a11841ed824504c6124c0bb80b1008a0e946e98dd484c71bec131433987f20a6476589d0863b0eec2758d96863316bc2d683ac8297052c0e44313856a0ac40c842e785ce0ba422e431185620ad409d818c85bf00946df42d98b360a8a16ac2d50e3216c42b085630bda17ea16ac731049e17ec2b2841a858312fc6a08582854b1b1404786bb17f63bea150c4611da90a7e6868b6c853712ac5b24273894a118471842638dbe375210ac0d704e5083639986750042011c106421182c63a4c5048190840b08a414d41f78d761a9c1d186dd094638a20fac99303cf2e7c4ee41d39732276457e41c983922c8a0e7c9c90319018603084ed076107260e4855d163507260e4821515d1072659181c903ce2c7a0e4c1cf1642074c518807b1596072458c8e190d761b1c4dd84e717f607d428c8b2b17fe08cc29c41cf83922c640e98a311646015c1dd85df017229f4014855316520f3c58f84cb1c32356436281cf0cde07dc04a41c9840a07241088a7d03a628c403d8011042229f459181d3146207c41318b1d07a62c940e78173043a323c282880484c7085457481d314622c8c1088a7d03e21a5c2608d5904c6073a10ac29f042a2c7a14fc21114fa27641318b2484a701ec129426383a628c403d821114fa094e1e98010849b015c1dd8c028423084459142159646079e1e781e684230f5c0f341d383a6081659485531645074e0e983d714f907f60f1890a83a72c8c0e981e78aa62ca20e9c1c9164600840e980950cce1b6c2a48b2b07a62c942ac8dd503ce2cb44d18b2683a72c8c0e985491655074e0fe8b21164602440fb8b2503a6310c33386db0ab23754596809b164d07f65918091141a353c0e981f784420f4c59440b7805202da0fac04d00962b2c03d8a3083cf2b2c235802b012226bc4d989d91646073c53141d394fa074c1108f0e83a707240e7c0c114fa16840a4802b039e025433486a7072a059c2658b18839f2c9453e855d1636073c35386dd1baa2c9c6688f0f0b4215245958559165a0df42f2867c839f29f401580c10b4205240b38f1283930f3c58f419b8bba160a056c0ad00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc4ec8a2d069a28a42dc84db1c3205240b38a32869b0f4c51f89d9145a00ac66b824509ce14ec2fc834d1482268c72a8a17039238a463189c6836315540848013009e040c75183d30b5616a44ec855d15da06c409285591b222d742b785e51e3e35620d8cb3902f33864362866f0432389a0aac0cf1ca1013e0098109009e2a2451c8b770b5601ec569854916f20f4c5af821d16e6056c04b80fb988e1992027c0fb0212040c027854f02aa05e41e9807b005606c46f589f31c4e08740268b650ce22d9c2528ca70ad213dc29641b183e201ec26d8d591cce2b4426084f7043a06c462488a1033213ca0bcc15500f6094c1e9817884a7136c0fbc54915bd05e62a48a6682ab0f4c0848a37147e056c26d8d59145213042b882450a4e14ec71c83bf0a7a2392027ce1f07a601a41ec838d0aba273c5a68b5502b637c46ac8e950cca199c33786c70db638a46ea846d09ee130c36b83a50742144c02783fa8207004c549810307a604240098a1d151e01ec5348549152a11e42d18e290273311c36c4103802605e207dc0130212040c07d8155151228e459e8b5f082601ec09c8ad30cca199c5fd86c717fe08cc6f189bb1a922de20aac0fb0206004c084847303ee055412984fe82ab28cc59d8aeb00f605541c841f7821207da239ca1d152601ec53483d314f2100454783ff1a4e09cc35d84e1152211e454a40fb8b56040c009817908e603ec2af89911aca136c56e455f87a62bdc71b4473968e2bac4ec83d316850c0e72c830282f315745424103802604240818179151228e459e8b5f00f600a41158ad3012a19942a48c4716f105e62398103021205e41e9854f948601ec00844ff946e3aa41aa44738206004c0848473151228e459e8b5f16e601ec014822b02b62b4c09c86670db62dcc1ec8c671bc6375401e8b7909d32dd44fc8b7a88f327e454b8c4709561b647144473820604240bc81f788e611e403d84cb1c3235643628deb0cde329c0fb835516cd11e61ec8109146e28fc115815b18d2136c2528a17145229044d1857088e728cc59d8b4300f6056c1c8c4db159905e6009810302f22a0a12bce1918161aec27f89aa82f3004c0848a1d00f629a42e38e188207040c1e985548207004c07d81790206095c00981950722085c09285ab08e636ec5678a8502b6136a239c577196d0bee2d08cc484af06541c8821716aa301c5b94103802603ec0bc8195006a02fc0288391042e11cc05f8051006a06541c882170206032400f85970b56049412b815b05f5095e2d58d95017e095c17dcc071509095e74a83f90a6e14e40798363014e305a081c051039216840b982ef02062094410808105f613941af8357100a092440e882304ae2d6a239c0bf151e2d545ca8b730a9e19545cb855f09822e642938cb50d7211cc0648147003e029c6ca853888e7072465981731d490e465438b4d16be084c60341798aba2ce207dc013021228d451c8a331aaa2872036cdfd0721004e1ea83d107ae15d42f3856507ae004c03686af103e05940e485430baa05e42a9860280db01b41eb85d480db179c2b280130b3e11cc30883d70bee01b427484d10c3207c42b684790b9e087c3d085f304ea18dc07d447996ce11e4577456d83ee15b42e7821f0f4227e42f944e9982216c407f84e88c332bac23c8d2703ee2d12308c5e70aca004c2cf84730bee01b40e4817908ce0e341ef8dd119f22d9c33985b117fe2cec1198f2880db01b41eb84d115f2180c6538d2680db0f5c5b481c90ed2119c0bc806d0bf72e6c4fc8ba28bef0f5c2a1c553172911ce2f385650b3e004c2398b8507ae150c5c1447387ae17dc23986af103e05942ce81c902f2180c2a18b9d0bf62bea301caf9173617ee0fb8d2688e70f5c2398b770a862de2239c3d70bee17ec2a984730ce61af469384d115f117ee1eb85f7071a0f7c0e48f1b0a8637445b545f7972e150c5ca401380260f5c2f7c55315b915962f38013021228ec1e88a29147e28e42b286af145a16e46934565945215941eb8a428bdb04242e645e78b3e02e408483d70ba3154c5214565946e0e341ef8543148a37440e485b91a4e28b40af80c90aca03ea2e6c549148916e60fb8ca7148116c60fb8c108b3f15741eb85bc8adb2d7c6938aee891f1b846ea406d8b9a12ac03688f282f305e42b640138212123c03d801307aa28fa009c109091e01ec05a85711d12004c1eb8a4317e205dc1228a3b0b6228dc35783d1013a28b451c81650b3d16c6287817707b20e346e881c90302290423084a50da21be4249c4930bf214ea006c00d1ba1153e2a78b548aff139c66b41038a22119c1778687020504262a9810889d3329c5b343c58b5a3b32084c4e9021215fc2dc85b114d2357c1e2865d188e2a522dcc4e90b71171e0fb8ca7152116e62e381090b7215fc0258cd709ce3a44366808f181d171e084857f078a2a542d8c2191a9d168e2e38a8e89d30f440848023033e15fc1eb8b7718c2168c1ca4475804607f2239cba10236367c56e41098aa604241e68472875b179c1d6447388ea16c4084857f079e2a4c5068d4f1dc23c3c27484728b830f3c5d045b1821215fc23a8a831a9e0f3c73844fd8c6e379a23ac3d1021315fc1ec80650ba20efc2d88b3d151228346a78149044208745bb8b5f07a62dcc08481510e3e072432e86611b22) (ReplayFast.packedGroup 6 0x355454642958062073e1e78b70816701ec5a94031806202642ae807b167100c604c8031016600cc54c80128157073c055422b879e16aa018c09907a6004c1e78da100f616ac11580311a2e1b14353866f0dba34d42dd8b5484570cd454741d19cba2a1204cc3d30131064e0ce835481330f5c13b81d116820f3c5b8803117122b5c5468099039201bc0a886650e4636845c5409984ee015c0e883cf16e22d042658a8d1712355c57a83550326032401a8685052a19b45b1868f02b608ac0928098852b2d045b884cb171227844f280570432313457a803502c203241aa82951b2a0ed429b8539084e0d9a249c55d159d11761dd83ae83a30f5c0e843f1817e104a1e5c00717f907461e982771b420f2c0e883f08827015c4ff43f1959a2b6474d8ada879707441dfc3cf15a50d5601a856486a30f7c1fd41d184ee36841ef869d04ee07441a88355168600c42ae8d1716aa1a9c2ac86dd17320fb41be85e509460eec28f435586a209dc02b835515062d1401589d91baa2bac36d80350cce0eec0378d971b2a15921aac351066a080e1ef820286a30f3c59e8b7306a200a41ef83cf08262dd21a8c3cf151107460e88b4315062d1459d815b079e2cf41ec8df083a30f7c1a881d1150e2d9c5b282191d750746018835503a22a3a1aac031066a07460e88354866b00c454883351a2d0d461ef83cf16e62d7c5ba8a89094a085c0148c6684ef0144123c01316f906a62608276813300a404c81a907f232c2111c87f058d080e10c84cb07e107e62ae845c83a319a43538d1680a707c401b805309d5072e0e581f8837b373c29341a58a760d8c74141a18bae1804322405187a6014207dc6d3016d034e2538abc816f05dc053849280a301440d0406f938e0722028c3cf09e6069402882ad16e20ab40378b6302b603ec6f8406f988e00ac15686650d76271c70c8e0d03920f2c5a04051879e069428a84ff055a07445b1815b00a201bc069807b040606f45d680b714a106f604b86690d4e1984156802b1ab23864524804b19e5034e1568ae51c6e2b82037c2ad16c6278428a84ff073e088c1df80d315ca28ac6ac821d0a0a01ba069c03f048a335c70a853b097a034c0e08527037a0a742df85f1196a15dc02c80d68447145427f82ad073e01ec0f88ae51ab213042938c49097a14dc29e886280a30ab40288b5283a3069428a84ff00a207441118247055a0d445d68a51043202da1a8c2ad09d23864362808f1abe28f2123c2ad00f62b5a111c2ad073e088c66b8ad6844712f42c741d1855a2d4a0d2c51509fe15d415689d916e101461e7805107ae074415681a51a6e2f3a0d2c05107ae07441238d37055a2eb401482230349091e02883d703a20ab41238b6302b61c02123c05107ae074404f8251073e091c1df80bd1a15091e1568d370e02055c0a88b091e162cc20d0c2ad171101461e782ad0a2a13fc2b483cf055a2e241568ad70ada156c28a84ff055a084c5b88e151a5a014401b8cb50a2a13fc04882ad073e00ac4ec8e1703420fe426085fd16c62bd409285770466091c09b82a70a9e072414b80e5198e0d440eb85368aef32d429c8c9b01623a7c1a84575855a2bd22adc2ad0ab62e422b8c299197d15b628a84ff01220944061839f077e342a2b4cb411aaa2dc22b2c0c9003d06960f0804d07ca1bf433986750d161b2c6c681a48abf27a429c436d96c60db45a9454f807e03dc3f782a683ab1e0c281878680e701cc5c441d1855a2a32069c03f097a0744352826d037207542b180e501a5144e20f8e5089ff0ab45c684f3855a0f5c54644e9855a2d02270c0251b6a0e52036c3ff00d9136e15e86a51879134e55d85fd15790eb625983ac880f03244f080430532101c75984d31bd9130e6128eca89130bd42e24479890a3452203c489080e089a0b5ce5702d60a6476544739c0e1b22236c4b508b5104e25283fb8432319a1eccc631ba90f167048dd4869b1aec69342ad873e004a153cea71b8108ee72a823b030235ca0ebc0c9028e3bcc1b141d386d214ea029c01b00a6075c0dc4165824a03240b08c82827302e40b2881e8213090c6c740f3848a0f12027c0070559004e0278575009e004c1e98b7e8027013c2ba804f01e604e40848a3b006e07c40098a8b079e2dbc4ec8af3054e2d840ad821d1ab2399c26084f7194634541a888a08273013c2ba804f167e161c009804f02f22a2a081c3bd0072040a079c589009f013c07981d3069a154c12983cf079a2e5409c8dd50ab217ea1d0c3cf0ba50d361e7807b0bdd094e1e785de83a704242a98a43079e013a0d8c55d079e16f2081c40d024a31e404689d7036603da079c553009e15741e78b58809f154c08481030362013c2a78b76809f06c4084804f147201ec569854916f20f4c07941679e460502079c3d901e604e41f640f396e600f425284e8809f0f4c08181b1009e059c03d825302f203cc153834d0ab2074c2fe84c10a5a311c35d434d95b2276456442a783e21a5c2608d5902920d32079cb4301e62764575427993da2e62079c03500562b3426d8149054e156409280c9169603cc4fc83f9168a329c1c94253820606c4027816700f6094c0a483a107f615f470c85490d762e5c56f8bfb02a236ac13c81c887f707c41a643a18a920e465cb89d915f50d3601a8f0882cf00ac08485ed07a6)) (q (ReplayFast.packedGroup 6 0x80476981dd093e02ea100c527025a0b640f78d1483bb13540d982bf04e904b66b0852680ab00c40ba840100aa019c4f08023034200dc0f8812c834302ec19481a90e9a0c9c18787610d721d3a018c0231df200c2032c24300c904061b58a9f063d00c6011803f019233b402a80671c2a278405d81a9020205240d0802300ce02ec0d48e1513c20f3c25f803083430a7414b8c7301de359c16385651a3a06ac29381bd04ea044c27783e30c82116a018c023007e35bc07b803107f209cc5b98e95151d00c60ee8023007e03dc20783f9088a112c202858303fa068401889ed1d2a2afa0fec7ad0f360c9c18787eb0d721eda0eec7950f560c9c18787d50d721eca080c0c9007e278405980f901e2113421b83af0036017c06b81b880ab019c0118055146e015c0f8810102ea077424f8ed305ba34540fe41dd804600dc0f889e1025b26f40dc801d02820c4c1dd81ce8203008c02a8ef9146d019629d835d04d901565b381dd00ce014403280bb00aa10040ba87530eb212d421c844508a2114c30b87570eaa1d7c2fa873f07de0b5c0808719049e106a02ac02300ce019405d81a9079e2d9c0ee8e1513c203240968149040206f402a82039d9234720d4c2430a760d741384055807e032467681dd07b638540de84c107da06a436d81190cce310c553805514d908060a483db02ee0fb436d86d90cce2fec621869b14d907762528b64839f38540ae824303a505764ce8d67075d04b6064803f01aa2d9c09680b301f203c4224844f089a1d4c3e687ab0fa612942c582cf02b902ce0648297141235846b38d1d0a4d019e05985a102e6074403381858046091429d83630e520da466d89e1083218244d18185092a09b471585630d2228142cc81cf03ba2db2033c0b3004605cc0e885a1048a14ec1b1872906d2398c02e818d056a043403381fd060e07ec71741fd9a3a0b6429341fb860e09ac31b856303bb20f41b7831680cf2d9c0338b6483a30914394853b06d2008c66d8e1513c2074430485e10a2633920e8c03f06d2063408882a9035e06ac29384fd04d902ce01182450a760d8c394836919b601ec70a89e1079e0604663817b03de09b41bf8e2b0ac61a4425a8de7037613040e881fb007e0324078854f03ba05241fc8a4703fa0f6c0598a231ab2294a059c46101661bfc23d41fd944a07f452a41fb880205d40e78279040107760118cdb1c2a27841228729198e07bc136837f0a760da4715856302f61a440c084b503a206ec26083cf007e0324078854f02920fe40fd82730046336c70a89e1048a1ca466381ef04da0dfc0ee821d0ab22b0a0eec02319b638544f082450e52331c0f7853b02f609b434881bb09820f3c5b981dd151d07ee0fd8abf17aa07f610e81dc83f727b463e866f18862a420e8c2450e5214ec1b481811bce336c03d8e1516ce2db478e81cf0352019c52741a987b60fb463181a8839f10040ba81c4835300fc06480f10a9e05241fc827318862aa20d3c03d17a5056e1b18c1d05f903ee02e89c308720ed2050c3b71c5900c601e8b7a80470f5c0118b410062008c0e7403180462a3432d8031004628f2034c025131d008e1e980228093011c05081770a41008e0188023146601240118b428093008c5418013004601241e78b3c8093008c024802100d20f6c2528c6704262ce2034c0fb00d2026c0fc406993b201a45d58a0315c6084c78b40fb804203ec018835300ba108c1da80c30a6a3ba4037827f0cd6199c6ac8c150db639b40d440fb8aba2eaa024c021004601245a283db094a11846ea86db0db21b7435e86d30cc20e540598b2f159901260118021006201245668047131e03ea06cc047195a141469d4049934615645a540238062012451f80230092196c1e78b728093036401180310092080c1e78a3880930364024803114510366024802303c6036419a849281b3078c01180490052004c01880d91c2619745fd80fb936208cc29c84ed0176265a06cc049077e196c01140b780520d42047c6250fd1019e23084a507b6098c0594049809212941ed80fb004501260118013006201247518a41048a1ca401489a303020f3c03786690d4e38642ac8a568093008c03384ab0092196c115404999ae139c024808f13460f3c5bd408f879e2dd2033c023002600c4047802906a608cc0ca82191916319c033866c811f0f3c122872902ee335c27381e3005201245ba89a3030201bc332866917f219846428559000e382c599404983c600a470c84cb1a661b0c3628d59001201243478657011e056c0d3850b01b235e2011c023151d02ce02e82451cc202dc39440b1818612d43c040238046004c018836703c602c40fd80b303a2030c1db877a83a3157455040b383a202c612280b10a7615645488605152d019e1e18d0e8047019c0fe80230aba29aa011c1e300460f7c0238e13013215740fc865d01662a920fec03100ce157450f406780260d9c1e7806707f6008c0f181fd099629c416f84e1008a156453b821714da0df425883730e05019e5378295155a011c60785590cba2abc5fd806719350fee1b38dd50dba198401181e31c2629a21b3c031143903ee01483fa8163118425283db048a02640228dd51cc202c407d86d8866b011c4c34295808e0262059cbfb19fe326a04cc58d181d00c61eb8031168200c404c80b3052a) (q (ReplayFast.packedGroup 6 0x774074853b06be051a074c363182d02f605e8c3b01dd031e04280e9018e03940de817282db234429d40ef83aa142428287f081d300c404280c702e6008c0748e15052e03bc072829d007e33b4663852704960b042df853a81d30ae4074411d83b2092c29d4111885e116a063c023010a00c406180c70e2e044208acd6f01ed04460b980c9007e33b412581d70a75031e0118031010a05cc064803f19da03a470a8d6f018d03a615781ff1351031e011808502e600c4064803f19da031c125853b022214740c886090c0a03a2088c1bb0045031e70a8023010a05cc064803f19da04ec01884bf132a331c011854f02e60324061840f080a160c0dd82e10a4e175c0fc8b6306da1e4c3d4830f0f610216018808503ba37141f88031010a30ec0ee80c302220324063411181860504063c5a101671d6c2828746810b008c0428e1501663a5c14b82811ace00fc0d58df5023a031c0888d18816700c4042828100460a5c07880c3016503c628e81cd03fd02ce0118085052e0a0470a80310166031c06482c70b4213b427d40b3852e0e0414082630a4e02cc17d82ff0b421d3c3a8816d0a89021604280231c2a045401f80f103d607cc09182c7050e3c1a091c057039d03c601f8e4d037e00740cb80f1024635a208ace15004604540188cbd0351045601f8e4d022902160ee82b1057a008c018808500ae09241f841dd86d20d9429d4085807e07fc6b881bf003a3b2c04280f083a711141d741cd97de07320e7c0c7084e047415481168353008c01f80d50062067c06181a10b4203240788ced184506863a6875b0ea2164416482910d421c6c27b875d09da31dc3af8631192104560df801d032e08aa083cabd17ce2c546ab8bd281d3149c2208cbe806338544f08023097e04b408a817302ea032401f8ced006203bc074829d052e359c65c8527037a08644ce8d3f0b06175c388846c806304540838031029213041e7818596e204f66ac8a8c820f008c08a817302ea00fc0648ced029204b40188b631c2a27841e784bf0a4e33940dd81bd04320b1c0f881cf020e331c2a780bb081e101422283f90b0607f42eb80d31d2a069a069cab701a62ae208ac12d022a0612096c2430352074c3944115825a100401181a100ae01ec1388023034207c408a813c8343008c0fd852709aa06cc0ee82bf034107ee16c872103de068e13a81a184da091405d4185825a10040188b631c2a278401181a309aa06141518d8f004601ec24f4185825a10040188b6313c2008c0d08e63048a0614394853b06c60c1c10081fb0705080615a818d019a05120d1c9e10046149c10081bb060207c418381a104d6398a096ce1513c204b415e82b1048606a43948cc703a104b60118e1513c20b5c0968203004600fc4f08e1505ae03c422680611add04b601189e11c2a0b5c01f803116c604b46728cc303a2359c1318ced003e062408381cf054e0aa422581ab027905362028e50827b11c4284833c80cf00fc681813c8063068c6d081a30046053414a803102e6168403380bb03ba0684292875308460a6c3ac8451096209fa14dc4a305360a7a0d1c023029a135414a803100ce06a470a81a313c20a8c6c7849e84e33b4c24b41a3831605cc2d080230176077416e414d852a019c0d4803102e6168470a89e100460b3c0d1814d03e207bc06b80bb085a0aec25085350c0a0e0c138414d8046149c65181bb0e42166c6c58275017635ac166860502990b3629b83a70941068e24380230a4e06a40288c5903120b6407e842d020e06ec0f880bb065206843ab873f0eb61d3420e82cd0b221ba435081a2859f008c29381730b42062c16781f103de02ec16c82dd8e8a068462d42cf994606ec390859b1b1609d424b80ba852b00c40118067035213940b98e1513c20a5416b82dd059e100c13142dd8046278470a81a905ae31643d28d671a3a0aa216bc03f0032007406380d703720a5c1638ee719c50b3e4f080bb04c6034414b827505c6384214ac023007e019c0d4803102e638544f08ce50a4e359c14a8ced003e098c163818b039e267408382a9025606ac6d080bb04ea111468684ee852b031c1b04263807e33b40d241a9804606a403281f1017506961638d67084e35bc08b413d807e38446f680f9010b10dc22683ae806300c470a89e10046098c0ba82010a4a12dc30485c5010a04f4097c4230941021601189e104c605d41008067010a077468e8057017502160118031034a3854131817513c2080425b860903b205040be82c701a214ec292840100ce1a2413a870705ca04bc13f8037010909fe0d087610ebe18945b64201825a08040664263804600c40d28e1513c200fc0648ced0432080c01189e11c2a00c40d280c9007e33b410c80d100ce06e400d8da104c50406080831f0a6224a4187892c84c703244f080bb04ea09bc1318e2b01ee3ab4139c4450e05098e3028707025e05f4500424f819200fc67680b3045735bc07842198192339410c41a58486060c0d242199e3206f210bc559038307046ac8bdb17b22c0458541c1958e2abc5618a27004a1e9a03ac94700ea14bc312894881a307bc6b38bec80ab015425484a517b23564561405580aa2afc6ac8bd4819b385400a801d019a03440dc81c11ca207bc06b8ee7091501562558b17158e355c5ed403180ce008c018817500aa) (ReplayFast.packedGroup 6 0x18bc31087f880f31fa4284878080cb008c018801500ca149c26a84c1003a0f3c1eb807903460de41be8143096a020403f81410182071407440819c2a2784040887f1bde116a040ce1502260e9c573407f9e4605ba03cc061006201944f08e1507ae019c1bc81a280cf359c6d382c6803b00c4011803f097e385403385e90bba14944e88d07003a160c2108071880a0fda033ce150062019c0a48023053200fc1e783d70a4e130403f8071125e01e419983590352039472b8ced003635bc71a89cd088a05342e28601015501e61eb803100ce01c40618023007e24bc1e7807f0a4e1354260814901020a6419f808f0a3a30ec078818d0566049c059807903f20612059ce15053200fc07b82c10032170c0b6408f8062008c14c833f07ae019c038803f125e0f3c03f852709aa130470a8149097e039472b8ced0036023c4e680b300f202ae08580b0811f0a6471a82c105ea35ba038c3cf00fe008c018852709823854033814901020a6401f80d507ae067c2948251025a278416b8ced01a235bc72b81a31c6a006c199837906fa112c0a68433088a0b1c2e283a301fa045c29a818b013e02ac047850900e2042e085813d034d042e2ac8278811f042c047862f04f204f45e9408f91ae023c458410b858a22da055c0d5033e02ac28488f111d22424471827b0596169c0e340ab914a228c44b808f8c4a16140c7407f804600c42938e15053200fc030807f125e02ac1ac81a91cae006c1d7808f1c6a0b8c08582c6811f008c01880670a4e01fc01f892f015606a472b801b07620ebc19983d70186385421a814d0862171429a8601011e040612c80e784be09543ba40b181861fa428480b0811f0f5c0618b5d0152023c3f540cb8f3e14243b940ab8062019c01180810a4e01fc01f892f00c2135414c84bf067e02ac28e8c3b01e231dc61181010032032c07383af076230ac21786470969040601184d5007e0f5c25f8bed025602cc326867f0a6e0eac17340b3896a191c2028c2a815700c40118299067e0f5c03380810a4e01fc061803f125e018470a80e51cae006c1d780b30886042c055843d0c9a19fc73b853a81670a6401f83d7025610d40a682eb05ea109c2b9407f80c2008c70a83d7025a278416b80d11cae006c1d781a306f201fc163810b1a31019e01180310532019c1a18081007e12fc29380b309aa076467680cb1855019e01880230532149403340b39c2a00c40118299065a0d1408081a901650406018802305320d141a18357065a0b5c1bc81d103160692040c299007e364406481611de6089c504844d055610dc18c807f1c5a0c4a018c3d7006101f613c8b90806300c40808081080205d41dd87528063020402b81ab004601f401880bf1a5a07ac09180610117363c045412387760202045c057035600dc04583af035a04146fa410182020204011803106b20e040f98e9682030404040802300fa06cc74b410180460204080805700fa05cc1aa81ad1d2d040604080310826008c4de840302020a0c34e830716c50406011812300ae06ac16381eb017d02ce00a803f01f211347088061184606e400d8cfa810302040ba807d0a4a008c0408031016600fc49781a901ca0d6470a807d0406008c0408031016600fc49781a901ca33b40618359192e385403e81b901ee006c0a6817306b20e14300853b0b8a04ec46840e581ca0052059c081016605d2074c1c1020d031e03c851e816702040118031007e24bc05980e500460a5c70a807d1a3a03a46b340b38166149403e40b3816604040188023007e073c0408173019204ec38b815a816700c4063408180fa149401180b300fa135404082bf006207540d481cf03ae080410787af06561e3a100c74d0e920c9c3b041d7969a10040d04015802a37220d0c74904be1d1a040c07d0a4a02cc01881cf018e100404040b38062008c0d080b3052e0d641c040b380460684018803f125e02cc0e781d7066e031c100821906420c543d842198f220c2c3c942018e9e1d24184875083af008c018803f125e02cc0e781d7018e1adc3a78751061a1d820d0c031004600fc49781a1035206e400e801b1d96113467d8e10835330ec17080f08343008c018803f125e02cc0e785a105f61d443a68261063502ce70a8a09049d02160d486310c461fe2041cc7710fe10fc03040818ea21d84191874880fb02cc040808500fa0684041840102ea1d4a0d0c0b300ae008c01b807d1a25020603e8023010202ca0aec0dd034102ce03e80850062008c200817503aa1d6c0598c3b01e20ba4281875e810300dc670407f80c2057203ec081010a073c02b807f075e110c03e817508021f420fec0151a050756375869d138a262c4d389d9141d02060ea8031039e02fc02b8081075e365c01181f31a5a07ac70241fb8ef2007a0adcced028e0d8c0ad853b05f2092a0eac023039e00dc02b81d483d707746e241d786c6307427241d58776022a0e7c031018507360e689710c62250a0e6c62d0c5618944a041bf82fe09220d5c5af0ded03be25a80c301621f0412e879a810b0214209808500ae00c407781dd049202fa077c0850826008c01f8e15010a015c07781eb03e602041d784270a560b1a077ce970109031e1f98b62810b021406380ef01ca03a20d4c7c30c3e1f1a077c023007e00c40638c3b037e007404280e982e6)))) (q (q (ReplayFast.packedGroup 6 0x560118031002a17f400e8017003601541c384230edd006e0118031003a0f5c03f8015007a005c25f801b00a201c670a85270bd2066a028c42910fe07fc03c401b802a008c01882931bda0074159827d18460adc1eb807f007a005c25f819f0a4e17a42ee858308520ebc2228e450ae203040b780c302b9005601e801d002e0f5c0288359002a0e1c31e8088802b008c018801d00fe06a41ac803d002e0a4c17280150186006c0478167092a060408e401b8526005472b8c93003609ca028c02307ae149426a801700a2108c04d80230062007403f8017010621fc06181ff0e3a01c45ae807500ed020e0ee860d094101d643f8e15058e0e8c63585350239014600b809b07ae007406180310a4a008c1498345067e0ac41598e1500fe135426b84c1007a005c24384bf00a2108c03a8e5118560bdc08e816f1c5a35bc228807116ba020c13087410f3e1e64307878e81071efc3e187a90c1e1d0a03ac0c3083e05bc722844700e207e4083407180e218b431887f680e31f0c31287c4807b007400b8031004601c42fe803d00aa0e1c1ad8c9c80ab0b8413e403d87ae00740618023006201c42fe807500fe005c64484bf0a4e17a42ee8583085221fc24d81dd007a03c4163869702fa023a01ec0171912008c018801d07ae01fc03885270bd212fc2ee8583085221fc06185fd00ea0f3c28a827d1846116c1fc805516ba07e42698bd3007a385a03ac711010606ea02ac0550c6618bc3e1405580aa1fa2038c023006200741eb807f002e322426a807106b206a4042887f1a1a12640a186091ca2030c20f808f0c2a092c0808074811f03040b78482810b108c00b407187ae00742928023006201fc00b8c89084621fc24d849903ba18247778293035e06dc684401d8046005c4f083d700e2385401884bf003a149c35a85e90bba160c214887f025a359c1638273019e0fda00ec023002e27841eb80711c2a00c426a8525025a00741be83790286359c0478ec3084609cc229887f058e021430484951ca2033c68c408586f2385443f82c70a4a0f5c166853b021a05f413283f71ca23a3c19982a7016500760968e1513c2008c0d1801d03660b5c1a280cd02dd01c6018801700e20df42f28cde80e3008c018801713c204b470a84bf010a149c35a85e90bba30cc2c1842910fe126c1638d83021a05f405d8071018205bc1464085804600c400b89e1025a385425f84d5010a0de404780a9015618242c18485085203441d1853504dd02ae70a81d91e321272054c023002e385401889e1010a0de40478e63025a13540a180a905ae0344211826f1d560e8a054c9e1018205bc3af8c410a12062408680d10e8d023e4f0826901763b7c3944085804627840968e15034600740da81ad01ae0434082849a8103018418c806680ff0a1415782b903aa07fc72b407583f22d4a032c9ed08ed007670a89e1004604b406881a2802f008c01880170bba14942f2801d06760dc40dd81d90a760b8413281fe803b008c01880170bd214942f2806507ae00746f381eb025a02f202ac6310a0624fa00ec0171c2a00c429285dd0bd200741eb8023097e076402a81d50b0601d421080790a3a30ec4448ded075e11140fe83f680f3345465180aa80eb01540118031002e17a429285e500ca0f5c061808516ba01f43e082610f35019638885b50375015600b853b03b2385401885e50a4a17742f483d7004612fc02885290d6a090c12289e11866359c163858301fa10ac06783af07ee111405d808500fa1f043f487ed0fc20b441a582d4807b084c2694017803a008c01884bf1c2a149c26a805505020a4c0d781b7007a0cc41ac80171ace007c032807500f20e1a03ace1506fa050c25a83710af60e6c22d810f085e2b9a032ce1503b217140aa82c6807b008c018852700aa06dc0d781b305260a042608e15003a0f3c1eb806500ea01e433f87110682052425a821701d200f40e640798c02181c7288d67003e033c1fa822280ef096c12f825880eb0a0470a81d90a7604fc03a86490c8e114421d8067075e0d7c00c8077068101d625a8711128a2d74083827901dd0196011852700aa06cc1eb81a280ab008c01885270982385400e83cf07ae0c1403281d500aa06a461d80f1068a0cfc15982e9029201d42e18311018605bc38b84850abe2fb41d487670faa1ef41a487d280eb191c03a405580460f5c00e806503aa00c42938e15079e02041ac807f05e201541bd863d0c02394421083a30a6a030c03c80cb01ce02a202ac2f1098212d433f8343029202c40748055007b00f46ac80d280ff02041ac83d700ca030c0118031002a00740ea852709aa38540ec807f06f60b1c047864300ce109c22283f71ca2171417b833301670304241408f83aa0dec1638d67018600542938645139a019c213845707ee39442e282f70666030424680dd03422c1203fc0c3096a050c03f408187ae019406180230062005400e81d50a4e38541a2833f02de0bcc09d82f70e2e394408e867f0102359c04784210157074c1fb408f818e3512040cc7f0c720bac210844907ed01d603a80e880cb008c01885271c2a00741eb89e100ca07bc09680d101ae359c06680cf021a05bc728826706860d142e1855680cb008c018852709aa00741e783d700ca146c2bd81a306fa050c25a83710a7609a403fc07900fa) (q (ReplayFast.packedGroup 6 0x2cc4c885bd002216f40118079012e37e203cc5bd004602cc4c8855300f237e405c83d502721abc5ca881f03922be456e8013029203141ff8da10a2e2e6a03cc5bd004637e405c855316d202cc038802300262d1c1dd841307123184181807915f102ce2a9807116ed02a638384550c95026e0388b78813308b41ff81590135014e11f8052812f02e4126801280f30a2c49540718362094c00a802300f6154c56e802300f6004c1dc80990122015c0388d6b03e2094c03c80610aa6278400a8097015202f204bc253002a154c0118013013203442358b691dc2087404b86670db636846ea8b9a80e3008c0098253013203442358553002a2d1c6d08b9b00e202da058c6071a5102a601181091db101ae213806a8133094c00a83d11bf101ae0f6801a80d327443868e5680c7395c0b482990332130c0dd402380462604031402380d215740114069802a1732031c0230152008c2e6404f92fa11fa024c03b0975008e0118098806300f46f84023809e0f5402783d30092013c01889e100d2004c5cf805d0aa6018c0118b9b15262be42a48ba1048a336c3948177107e07240bd8207025207bc7208b9b15f20f6c5b48d6511d63a546ac85810cd20fe426084a3095219842828ba300d616cc08c811110c5008e2a98063004a2e6c2058023039211a42a48ba1048a1ca40bb80b11dca230c0b586c50232391a058c1c91526319442b865302690206177821f078101a6024804f006227840348013055a027c0fa8081071e02c42ef805d048a336c0c387290bc23a740c086b505260de461a84b90bd615ac77640b18026154c5498b691aca37c410e866d0cca1a645fc84af0846148430a817703923194098408180261064040840b02d502066e1801308320ab404f81f5039200fc012855315262da442b81371ab208cc260872919ca217c6c140698062018e2a98a930cb62d1a024c04f07aa013c018804900b6004400a8081017607dc00a8025008e01a460f82a502ee0e4c1ca84c10bc6018c0658e930a9227f457d80cf1bb9018e00a85491739016e2a98a93002a1652024c04f00620124008801503ee0f7c0238069183e05dc29080128093154c0248a73002a0332024c553009e00c4156854900b6011c1ef80690091016e55a801501a5013e027805b0162018a02dc0630a52016c037c5530165016e0378063002a013c01880470aa6016c0348e25046602f464d8af9078a2e6a02dc01501aa00ec0238b9b018237540e486db00b61b7206ac015008e0f7c009842300d2307c0bb8dd9017b15645d1407588ce30b2037c0dd00c7013c2a98549017901460f4885e809f00c44f0804f00a2037403180150022154c009805d173e2764012838f15f22e6c3d383d918a637c40378cdb00ea3b82031c01313c200c4027805101ba005400882450aa600941c78b9f0e523a740bb818109da3c3c0378d831ab219945fc84c10392314c67586b518c9014606a804f80a2154c01880250b2a018c4ec8f1b0a922bec009804f01b205245338b9d0cb637545a489690db503666f886670db637545ce404f93b22bec74e84df009e395406c404f93b22bec012806f0cd21a9c1ca84c1009e274470c8b48809f009403786690d4e0e5403786690cc219945fc81c916d6013c67940d994ce39a40c08e830e5234c429340518aa600c42a485950166011c06c8069136208cc2ac8ba501763b5c02840cf81b61602055c209014500c606780310155037600a854281ab00546fc40cf819e1672069c2ad156500c601880d1879a154c1e78b94819f00c42a983cd019d01e62d78078819f0f3c2a48be8819b152453a40cb8a0e1a6a063c0150aa9030e0a981c8806300c404c40c1891e23b204cc593002a16f2018c031013102a62a98015148502662a485d1002a291202fc51101d500c62a480a9074202a40188553002a004c02e8e891526004c00a8b9f00ba3a2402f83d91d0e2e6a02fc02108d6310c6fb806f15f2017c2038ee080bf0814645403181520f444f080bb0aa602cc2e08015152600844fb89f113ea004c02382ad08d6030457c803100be0c946ea809903921b6c5a384070cce3b84621405f876e0104206839d0f9201844fb8b9b1c86108c20f801900be1f2c1f78229082e324c26c86ed08fa16dc3048739068e17fc3eb40c195260084009804707be055c5e08b0117fa128c5cd8177188102f61eb8ba081672b7400a8ade816302d47318012805300a460483c680eb06fc03a40ab802a1752054c5d50a9200545bc409b8b9e133c6d6809b0d860f246c9409b9bfa36b2047cc2d0cca198a040c3db0101022e4cf8b0e800705440998003079502161d78e5f03f5020e1c683e51ba102061ef83dc80ef058c03b400d843e003203fc05708b901f661686ba80f316b41d94077991a2824700819080eb35bc6c840738d461bcc693406d82b201b2038c4a51729019e2ed851e80cb0dec1ba808080b7057c0648bcc80ab087427140238816008a028c21d16d500f6048856e802f0ae400b40318042016a011cb9f1941005e16186e2802b09dc1e98031002e005402b845d004600dc68384bf084201c200ec07d00ca01ca00dc05703560eec0308e8c802f008c00a8031002e00dc02b8c810a4a06ac1dd806100ce0ebc2108e510c16122200bc01500460ac4159803700ae32040d583bb0115) (ReplayFast.packedGroup 6 0x1474b8da1001a07c41c484c70326027c0c5819104422212007c10f048e0054006800f0026007c0184013801a001400a800f005600540068005002600b201bcd6d023e0842018cb591952068a015c13b005605bc0bc8d5a8057049401b8d91069e00c2009c0910d0600ac1f2804d006e3abc0c380131be212bc4ea401b884a006a01dc213007900c60158e49006100b6048819f0269004e0488191030e2ff2006c10f002a1554016815d00a604ec01d800507aa07240778c1b098e1b0c35d869917f2018c0b7801301020032031c04708ea138403180b28077001401d89e102be03246ef8177030605f4036817300e611d409e813f084621fc6b78c9880db00146ef817700ea01b412340758192057c01d8073808e13746d5405382ba00b4029813b019600141ea8da101721abc0b781c901de020c123405382ba001426880ca805b0054016815d07aa0e2c091813b00a603ba031c1df00c501261c58cee805b0054016815d0092155202fc2db03950126065800501720124357816f024604ec0e4811101dd00b61ea809f000a102c016818b03220584093815b0aaa05b4002805f01b23a5c1dd81f1108603fa02fc38b0a0100b61ea807702c1001600a810f027600140168551020218144fc808901c900160028d7d005a017c036c42300d9017e016805f1a4e1aec363824711ee1054036cedd0341017e0d780ee80671334262848108fe050c23284630acd00b6016838b000a00cc085810900a70fa4230807d183500ce091802d07d20e2c077846100fa349a016c1af1afa001600280ca8037181429d81d91dce1c1c2d981c2800b043c002801b0276007e378802280370014007c09f002100162aa801b035e00b400f813b001e03940028096801f0e24007803302de026c04c80db0aa227e405b4033898e04e40398246801f131c007816f013602642e780c108c201b2007c4c7017200cc04f81390316064404e8885029203bc4df8613001e1aec0758e8501d1007e00f816c805b06bc00d802d027603f401780b91a22052400d805f098e014c06a83ff137e1b0433d855101c21164068407387ca0e2c07789bf0d7601d40e4405393c202e401781f1098e0e5435d86c71376139c1378275187a3854029405f817234440f8805f02e23bc400e812301de1bd40e4405f805e04e40b784c700be01cc077405f8252173c287821f0d7d00b60b6810501b204b4017850f005a049c26383950d761b1c2a888f702aa105476e402d81b23a141a6401f80f2001406c401b8196043c09d801b003e00b401bc4c7004631c4059402d8036007c07e89e100fe109c210831d0776131c02b81ab034200b4059812101dd00b603084b30e0e176428f401f8036032c1cf80e3071200dc089805f021a0314264802d003e0654099401f8776018418e819d07aa007a01bc3890aaa04ec26381af0776018418e819d073e038c0ae801f80fe109c1dd8d9700c20c746d08057035600cc05c806b003e13e40438779088604e4054816f003a17cc095896a8037155406680cb00ae06ac0f8803713c2024404f83bb18020c7403f801b00c2365c6b58427087a02a4067c1a10275033606781ad0282045c083850f0366047421185511dba03320d9c38b054206c635d8d00835b093405c815c819f06b40d780cf017204b20d7c3d502b906b60d6824d019d06b612683d502c106560f081948257172c2e7812a82230fa4006409b813604420d4cc6d1915065611281950a9a1a3411a41a7832a086c60241a59a6a011c0f28d388007062400141a39472290c3788a3483431544078419f82da044c69b813c81ff0e2444640ab8992086c389409b81fe026a002c21b032a095a000c3eb047221341108005000202aa0cdc73702dd066600681c8829f133c6d6822d07f9019e762806680ab053c02a40178566005a0c6c3eb031906462838122831f267c087418d84722fdc4934013802615820c4c0130811038e00980e2830f004c2484185802634f20bcc013195505ce0098a1082df004c5b1416d80262aea0b5c013171d059e00989de82c7004c4f14161802628820aec0131519056e0098a7e82ab004c55e41538026284a0a6c01313c9050e00984ac8283004c52f413f80262eda09ec01317bd04ee0098b8c826b004c5e3413380262f0a098c013179104b60098ab68257004c5f3412980262f92093c0131571048e0098b8a823b004c52e411780262942089c01317a104460098bce821f004c5b8410d80262c22085c013162504260098b10820f004c5174105802629ea080c013162903f60098af481e3004c5c840ef80262e22075c013166d03a60098b3481cf004c5f040e580262c3206ec01314b1036e0098bb081b3004c55840d580262f72069c013178903460098be2819f004c52d40cd80262982065c013147903160098bac8183004c5da40bd80262e9a05bc013177502ce0098b408137004c5d9409780262bfa03cc013153501be0098bb880bf004c555405b80262b5a011cb5300271524011801300f6025a009c54900de157402d854900be01e400a80230026026c05b81f101663a5c1c840b780f200545ad40b387a601e204dc54900f2005404d407189823ada02fc05f00b605e403c80150af9017e02d83df00f200540388b7900be2cf202dc07907ae016a04bc079002a169203cc55d0046))) (q (ReplayFast.packedGroup 6 0x1c1c13a8d15014e06f2012c00102f636ca008c001047a090402e80fb076a109c008400f8012001c000810f00f6032c6be815c80130024003800f02ba0004110807b0196008404a866d0d1e02ac059400980020024012824500322784013805d014201840df84270e0e035c1364027800e05740008025001e281c03d80cb0042009c09480d507c2333c33286690d8e19846e68e4a804f000403d80cb0042281c00a8247024606241c683e108c231b404a400f801e0092004c001004a281c00a8007076e009c09d802904420022014c00100f600a40654009800201ec06580091916199436381e30182036c02583e10afe0e92004c00100f6032c1108c8b0cd2198466580db09920022014c0d9034e01e2013c001004a009c122801913c200a4015837f03de09b2015c001198e0dda014c04307320142013ccb5000100961e7801e800f0f5c003801f827614fc0b540078002006405a89e100f633241228007132d006600081e7023603cc0a94011858e1c1c2d98d20801308bc0108de517ea0024334400b8002091c02e8da108463a1c06583b5021e137c1eb815d0016003632d80b280170f5c0ae805d076a002c4ec80fc801705ac11d80690392002c0b74007848a3984057841100b205fc10a4005826e35fc02a400382ba052c07e400180b600040ae800307aa03ba001c00102ba00c401680050a1a000c00381c908ce0fac1c586510361000e00180fc800f001c08782d30059001e003816f000603f40ac802d07d600bc1ff800d02461184008813b12fe00aa008c4610716143400f400d800603f4003816f02ce058c00285cf090e0ffc0ac802d043e006469340078006001c016813907a203f408780cb008e00340088122801b00b4288823907d60032008cd270d7a0042001c00302de05a400386af01720f4401683eb021e032c0238025004e08e405189690ce5009e003800302de1abc05c80cb008e00b41eb813b031a02ca001c3d7005a0fac013813b0a1a00a4059800300630f4408740038b9e053c2378002805300b41eb80270276030c0a4800707d6371c1e880cb021e377c0bb8da9183d009e1eb802d07d604ec2e780270331000e1c587050005009e0af80c902760c1410f8d61105d003600680a2803f366435140118ce608e41f5872b0021006628686c30d821c2460a85410066148a002c00502750046288823907d619cc38580a31b3e029402280dd02ee108c1da8533025d00161eb8004800f00b42a58022800b00040ae4003845a348a000c001006e032a000c00302d6009c003800503e2000474b80fc800f091c0268011000e0fac00080fd0392049411c8d9102de05e410e8d250145004600281f100523a5c0088467048e28646f1401181de001e01480111d5e066c0034011879a00c40874007879a043a002c01f00220064048809f017e104c1c78005006a0134003403581ce152c0694007871e001401a80071aaa01ba01ac1310a3202f2008c091013e004402b83bb0e4a007e00c8001003e2bb2008c01100320e3c0028001006a34dc0454035871e00140008b0718962c0a008c019006a267c69b8010806b00d400c838f000a2d6c5a68737003100d609280191b220a64461803507f215c478a80f4806b385c01d8e94803f267c1c78005003d0066087809f012202fc00080fd024a00d408184f5077a103400c808d00be03da014c00101f9007e0008afa8023000c5c24007842608da000c02d000e00040c74007800605ac0118011000e009c000810f006e032c0f889cb02760f4c0778157003d0046000810f006e032c1f58011048e368409182390a22272c051813b0cee012401c4027805202ca008c001021e027c008802700730f4c0774037806e00040874037800608340b5403181da02ca000c3cf000100b6001816a800304ec001800102d500ae35d86ef009e0e5a013c473190d007e6f886690cf2009c1ff8d5700e2037a00ec16b0236091a004c00918bd000e0638003003727840a6801b01e200542a8813a8037006c76e4003803a064400f8123005607241f48015000500ae00283cd01dd007600f8015027627840a68005005a1034020809f019200dc077801d019600ac0a48179190603e40b78119053202cc11787fe8057007c04f8005005a005409d814d13c20104206803701de00740658021024603241f4820b012605dc33686650cd61ac45fd8c151a86172411980f11de605bc2e782310056091c1db8061028e0bb429d832f0c0e0a2408a402b803e027c002802d002a04ec0a689e10082103401b80ef003a032c09183e908c20084015401d819204946418149081a31e426083cd077a049402080c902ca03dc0b781db051e3a5c251801d08be16cc26d8e0e805b007c00a800501fa04ec0168149030a055c07783ad034100b6091801f01fa009c04f802d006203bc04880bb002a04ec23083e903121cf40474031879a0012016c0fd003e00141e680ef02ae005409d802713c2053409180391bee19ac60a85c901e200b4123807f0aaa02c4035402d8246005409d846107d200ae1c6808e803f05741e88004801b19dc0244005821e0034002801f002a050404f8011034a04d200fc00d000a35f40654005821e0014007401380ca019a007c01502750016002800d001e004c209809f012202fa009c515001e0eec030831d00ae) (q (ReplayFast.packedGroup 4 0x5ac2a58002800300042aa40038046000600080070392000c00e8247002a006c1c6812308d20f840008011027601ec00680ca8007000400181231d0e0022001c00502760f3c087800100f6032c008838b002a05ac00381c900420244288865b07ce02cc33286bb012614b470681490006061c2608338800b0004008807b019614540c48c8b000219ac60a866517f219b434c868f002201ec0658d7d021e0edc4e1805d000e07240a6802101560014059816f00860f3407781510b9203c40058e5f00d20212005c001014210841db89e1048a393c009800f004a136463d400980220244087801700120e7c00d800b0071005e000801b00390046008815d003e000405a80170032278412280ad00f6265a008c3d702b9001e0088015000e033a012c001088a279a008c00701e2151c0b5400f8c0214ea003c00707aa001c1e6810f001e0026000807b0012032a007c3d3000d00360c481a8801305746be813a800f000400381810962281c620801c800f001c0ae8009021e003c000807b001a032a007c001001e04ec00a801d0002001c004800f0276278400c810f00221ca40bd817f01ae09b476c837f0e0e05bc0cb8179004a15ac73489a4804b0bf423c8ced028a00fc0ba40118002278400a8241047a00442788beb0af217f417e802501ae) (ReplayFast.packedGroup 0 0x1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22178 : (runProg 6 (evenMask 217) (s22178,get4 s22178 0) p22178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h80 h85 h86 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u116 116),(R Z6369 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z2140 u44 44),Z3239⟩,⟨⟨Z186,(R Z5214 u86 86),Z186,Z186⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6926,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2355 u38 38),Z3441⟩,⟨⟨(R u27 Z522 27),(R Z5474 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1498 u85 85),Z7212,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u52 Z2656 52),Z3763⟩,⟨⟨Z765,(R (R Z5970 u16 16) u80 80),Z765,Z765⟩,⟨(R Z1653 u80 80),(R (R Z7456 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2943 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5090 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1105 21),(R Z6723 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2198 108),(R u56 Z3272 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5322 u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1355,Z6972,Z1355,Z1355⟩,(R (R Z2434 u103 103) u109 109),Z3564⟩,⟨⟨(R u108 Z600 108),Z5584,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1514,(R (R Z7298 u16 16) u80 80),Z1514,Z1514⟩,Z2771,Z3862⟩,⟨⟨Z896,(R (R Z6176 u16 16) u80 80),Z896,Z896⟩,⟨(R Z1786 u36 36),(R (R Z7486 u16 16) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2982 121),(R (R Z4811 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5125,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R (R Z6788 u16 16) u80 80),Z1182,Z1182⟩,(R u108 Z2258 108),Z3306⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z5377 u36 36),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1389 91),Z7024,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2541,Z3637⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5735,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1550 u86 86),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u56 Z2861 56),(R (R Z4736 u8 8) u86 86)⟩,⟨⟨(R Z934 u86 86),Z6276,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1879 37),Z7564,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3138 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5169,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1216 56),(R Z6862 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u37 Z2278 37),Z3353⟩,⟨⟨Z485,Z5417,Z485,Z485⟩,⟨(R u91 Z1425 91),(R Z7087 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2591 u116 116),Z3696⟩,⟨⟨Z703,Z5808,Z703,Z703⟩,⟨(R u91 Z1591 91),(R (R Z7435 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2915 57),(R Z4766 u8 8)⟩,⟨⟨(R u52 Z1002 52),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1969 37),(R Z7774 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3197,(R Z4876 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5076,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6562,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u108 Z2154 108),Z3251⟩,⟨⟨Z190,(R Z5221 u86 86),Z190,Z190⟩,⟨Z1307,(R (R Z6936 u16 16) u80 80),Z1307,Z1307⟩,Z2383,Z3456⟩,⟨⟨(R u91 Z546 91),(R Z5485 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1502,(R Z7249 u104 104),Z1502,Z1502⟩,(R u56 (R u52 Z2665 52) 56),Z3816⟩,⟨⟨(R Z771 u80 80),(R (R Z6044 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1658 u80 80),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u57 Z2949 57),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5095 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z6733 u16 16) u80 80),Z1111,Z1111⟩,Z2207,Z3277⟩,⟨⟨(R Z347 u69 69),(R Z5330 u36 36),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1367 27),Z6986,(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2443,Z3589⟩,⟨⟨(R u108 Z611 108),Z5606,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1519,(R (R Z7304 u16 16) u80 80),Z1519,Z1519⟩,Z2806,Z3874⟩,⟨⟨Z908,Z6222,Z908,Z908⟩,⟨Z1801,Z7506,Z1801,Z1801⟩,(R u121 (R u91 Z3029 91) 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5135,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,(R Z6798 u104 104),Z1194,Z1194⟩,(R u108 Z2262 108),(R Z3314 u120 120)⟩,⟨⟨(R u65 Z437 65),Z5385,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1395 27),(R (R Z7038 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2554 52),Z3644⟩,⟨⟨Z671,Z5751,Z671,Z671⟩,⟨(R u27 Z1559 27),(R (R Z7409 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 (R u52 Z2865 52) 56),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨(R u27 Z945 27),(R (R Z6296 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R Z7665 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3172,(R (R Z4859 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5176,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1235,(R (R Z6886 u16 16) u80 80),Z1235,Z1235⟩,(R u37 Z2291 37),Z3375⟩,⟨⟨Z497,(R Z5440 u86 86),Z497,Z497⟩,⟨(R u91 Z1429 91),(R (R Z7173 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2600 52),Z3718⟩,⟨⟨Z714,Z5829,Z714,Z714⟩,⟨(R u91 Z1598 91),(R (R Z7441 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2930 121),(R Z4776 u8 8)⟩,⟨⟨Z1016,(R (R Z6326 u16 16) u80 80),Z1016,Z1016⟩,⟨(R u37 Z1973 37),Z7840,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3202,(R Z4886 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1096 21),(R Z6620 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2163,Z3260⟩,⟨⟨Z247,Z5304,Z247,Z247⟩,⟨Z1331,(R (R Z6941 u16 16) u80 80),Z1331,Z1331⟩,Z2401,Z3512⟩,⟨⟨(R u91 Z555 91),(R Z5500 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1506,(R Z7266 u104 104),Z1506,Z1506⟩,(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨⟨(R Z775 u80 80),(R (R Z6110 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7467 u16 16) u80 80) u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u57 Z2955 57),(R (R Z4801 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5101 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z6764 u16 16) u80 80),Z1115,Z1115⟩,(R u108 Z2250 108),(R u56 Z3282 56)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5345,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1379 91),(R Z7001 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2467 108),Z3603⟩,⟨⟨(R Z639 u5 5),(R Z5669 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1527,(R Z7354 u104 104),Z1527,Z1527⟩,(R u56 Z2815 56),Z3880⟩,⟨⟨Z923,(R (R Z6234 u16 16) u80 80),Z923,Z923⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7531 u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z3075 u44 44),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5151 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z6840 u104 104),Z1201,Z1201⟩,(R u108 Z2266 108),Z3319⟩,⟨⟨(R u65 Z450 65),Z5392,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R Z7071 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2574,Z3663⟩,⟨⟨Z680,(R Z5758 u36 36),Z680,Z680⟩,⟨(R u27 Z1566 27),(R (R Z7425 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 (R u52 Z2870 52) 56),(R Z4757 u8 8)⟩,⟨⟨(R u91 Z971 91),(R (R Z6305 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 (R u101 Z1938 101) 102),(R Z7745 u104 104),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,Z3180,(R (R Z4863 u8 8) u36 36)⟩⟩,⟨⟨⟨Z175,Z5184,Z175,Z175⟩,⟨(R (R Z1251 u86 86) u120 120),Z6896,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,Z2341,Z3382⟩,⟨⟨Z506,(R Z5451 u86 86),Z506,Z506⟩,⟨Z1470,(R (R Z7192 u16 16) u80 80),Z1470,Z1470⟩,(R Z2642 u116 116),Z3743⟩,⟨⟨(R Z720 u80 80),Z5850,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1631 u16 16),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u121 Z2934 121),(R Z4783 u8 8)⟩,⟨⟨Z1027,(R (R Z6337 u16 16) u80 80),Z1027,Z1027⟩,(R u57 Z2076 57),Z3207,(R Z4891 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1101 21),Z6669,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2193 u44 44),Z3265⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z5315 u86 86),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1350,Z6949,Z1350,Z1350⟩,(R (R Z2429 u103 103) u109 109),Z3524⟩,⟨⟨Z565,(R Z5548 u36 36),Z565,Z565⟩,⟨Z1510,(R (R Z7293 u16 16) u80 80),Z1510,Z1510⟩,Z2760,Z3858⟩,⟨⟨(R u65 Z866 65),Z6145,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u102 Z1750 102),(R (R Z7478 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2978 121),(R (R Z4805 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5113,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),(R (R Z6783 u16 16) u80 80),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2254 108),Z3296⟩,⟨⟨Z391,Z5361,Z391,Z391⟩,⟨(R u91 Z1384 91),(R Z7011 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2516 121),Z3620⟩,⟨⟨Z645,Z5690,Z645,Z645⟩,⟨Z1538,(R (R Z7399 u16 16) u80 80),Z1538,Z1538⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3885⟩,⟨⟨(R Z930 u86 86),Z6249,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1848,(R Z7544 u104 104),Z1848,Z1848⟩,(R u57 Z3106 57),(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5159,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1208 56),(R Z6848 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2270 108),Z3331⟩,⟨⟨Z471,Z5403,Z471,Z471⟩,⟨(R u91 Z1421 91),(R (R Z7076 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2587,Z3689⟩,⟨⟨Z690,(R Z5776 u36 36),Z690,Z690⟩,⟨(R u91 Z1584 91),(R (R Z7431 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 (R u52 Z2876 52) 56),(R Z4761 u8 8)⟩,⟨⟨(R u91 Z980 91),(R (R Z6313 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),Z7758,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3187,(R Z4869 u8 8)⟩⟩,⟨⟨⟨Z182,Z5192,Z182,Z182⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6902 u16 16) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2350 u38 38),Z3415⟩,⟨⟨Z510,(R (R Z5467 u36 36) u86 86),Z510,Z510⟩,⟨Z1489,(R (R Z7199 u16 16) u80 80),Z1489,Z1489⟩,(R u52 Z2649 52),Z3752⟩,⟨⟨Z739,Z5868,Z739,Z739⟩,⟨Z1643,(R (R Z7451 u16 16) u80 80),Z1643,Z1643⟩,(R u121 Z2939 121),(R Z4788 u8 8)⟩,⟨⟨(R Z1037 u116 116),(R (R Z6342 u16 16) u80 80),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2117,Z3211,(R Z4902 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5072,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1043 21),Z6383,(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R u108 Z2144 108),Z3240⟩,⟨⟨Z187,(R Z5215 u86 86),Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6932 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2374,Z3446⟩,⟨⟨(R u27 Z531 27),(R Z5478 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1499 u85 85),Z7229,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u56 (R u52 Z2658 52) 56),Z3799⟩,⟨⟨Z766,(R (R Z5972 u16 16) u80 80),Z766,Z766⟩,⟨(R Z1655 u80 80),(R (R Z7458 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2945 121),(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5091 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z6725,Z1107,Z1107⟩,(R u108 Z2201 108),(R u56 Z3273 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5324 u86 86),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1356,Z6976,Z1356,Z1356⟩,Z2435,Z3569⟩,⟨⟨Z605,Z5586,Z605,Z605⟩,⟨Z1515,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1515,Z1515⟩,(R Z2778 u38 38),Z3866⟩,⟨⟨Z901,Z6197,Z901,Z901⟩,⟨(R Z1787 u36 36),(R (R Z7487 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4812 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5127,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R (R Z6790 u16 16) u80 80),Z1183,Z1183⟩,(R u108 Z2259 108),Z3309⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5379 u36 36),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1390 91),Z7026,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2544 52),Z3639⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5736,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1551 u86 86),(R (R Z7405 u16 16) u80 80),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u56 Z2862 56),(R Z4740 u8 8)⟩,⟨⟨(R Z935 u86 86),Z6285,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1880 37),(R Z7644 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3144 121),(R Z4856 u8 8)⟩⟩,⟨⟨⟨Z139,Z5171,Z139,Z139⟩,⟨(R u56 Z1219 56),Z6869,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u37 Z2281 37),Z3359⟩,⟨⟨Z488,(R Z5428 u86 86),Z488,Z488⟩,⟨(R u91 Z1426 91),Z7090,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2592,Z3708⟩,⟨⟨Z704,Z5814,Z704,Z704⟩,⟨(R u91 Z1592 91),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2917 57),(R Z4767 u8 8)⟩,⟨⟨(R u52 Z1005 52),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1970 37),(R Z7775 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3198,(R Z4880 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5078 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6570 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2156 108),Z3252⟩,⟨⟨Z191,Z5233,Z191,Z191⟩,⟨Z1324,(R (R Z6937 u16 16) u80 80),Z1324,Z1324⟩,Z2388,Z3489⟩,⟨⟨(R u91 Z548 91),(R Z5487 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,Z7256,Z1503,Z1503⟩,(R u52 (R Z2671 u36 36) 52),Z3820⟩,⟨⟨(R Z772 u80 80),(R Z6070 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2950 57),(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5097 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z6740 u104 104),Z1112,Z1112⟩,Z2211,(R u56 Z3278 56)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5331,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u27 Z1368 27),(R Z6993 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2449,Z3591⟩,⟨⟨(R Z612 u80 80),(R Z5611 u36 36),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1520,(R (R Z7305 u16 16) u80 80),Z1520,Z1520⟩,(R u56 Z2807 56),Z3875⟩,⟨⟨Z911,Z6224,Z911,Z911⟩,⟨Z1811,Z7507,Z1811,Z1811⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u85 85),Z6800,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2263 108),(R Z3315 u120 120)⟩,⟨⟨(R u65 Z441 65),Z5387,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1396 27),(R (R Z7053 u16 16) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2557 52),Z3645⟩,⟨⟨Z676,Z5752,Z676,Z676⟩,⟨(R u27 Z1560 27),(R (R Z7410 u16 16) u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 (R u52 Z2866 52) 56),(R Z4754 u8 8)⟩,⟨⟨(R u91 Z964 91),(R (R Z6301 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7675,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3173,(R (R Z4860 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5177,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1244,Z6889,Z1244,Z1244⟩,Z2329,Z3376⟩,⟨⟨Z499,(R Z5441 u86 86),Z499,Z499⟩,⟨Z1446,(R (R Z7188 u16 16) u80 80),Z1446,Z1446⟩,Z2632,Z3719⟩,⟨⟨Z716,Z5841,Z716,Z716⟩,⟨Z1606,(R (R Z7442 u16 16) u80 80),Z1606,Z1606⟩,(R u121 Z2931 121),(R Z4777 u8 8)⟩,⟨⟨Z1018,(R (R Z6328 u16 16) u80 80),Z1018,Z1018⟩,(R u37 Z1974 37),Z3203,(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1098 21),(R Z6624 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2168,Z3262⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5305,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1344,(R (R Z6943 u16 16) u80 80),Z1344,Z1344⟩,Z2406,Z3517⟩,⟨⟨(R u91 Z557 91),(R Z5506 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R Z7267 u104 104),Z1507,Z1507⟩,(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨⟨Z830,(R (R Z6112 u16 16) u80 80),Z830,Z830⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7474 u16 16) u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2973 121),(R (R Z4802 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5105 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z6779 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2251 108),(R u56 Z3284 56)⟩,⟨⟨Z380,(R Z5353 u36 36),Z380,Z380⟩,⟨(R u91 Z1380 91),Z7006,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2473 108),Z3613⟩,⟨⟨(R Z640 u5 5),Z5677,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1529,Z7361,Z1529,Z1529⟩,Z2832,Z3881⟩,⟨⟨Z924,(R (R Z6235 u16 16) u80 80),Z924,Z924⟩,⟨(R Z1815 u97 97),(R Z7540 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u108 Z3097 108),(R (R Z4839 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5152 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z6842,Z1202,Z1202⟩,(R u108 Z2267 108),Z3321⟩,⟨⟨Z455,Z5394,Z455,Z455⟩,⟨(R u27 Z1402 27),(R (R Z7072 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2577,Z3666⟩,⟨⟨Z681,(R Z5759 u36 36),Z681,Z681⟩,⟨(R u27 Z1570 27),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 (R u52 Z2871 52) 56),(R (R Z4758 u8 8) u36 36)⟩,⟨⟨(R u91 Z973 91),(R (R Z6308 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u102 (R u101 Z1939 101) 102),(R Z7747 u104 104),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,Z3181,(R (R Z4865 u8 8) u36 36)⟩⟩,⟨⟨⟨Z176,Z5185,Z176,Z176⟩,⟨(R Z1252 u120 120),Z6898,(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2342,Z3384⟩,⟨⟨Z507,(R Z5452 u86 86),Z507,Z507⟩,⟨Z1476,(R (R Z7193 u16 16) u80 80),Z1476,Z1476⟩,(R Z2644 u116 116),Z3746⟩,⟨⟨(R Z721 u80 80),Z5851,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1634,(R (R Z7447 u16 16) u80 80),Z1634,Z1634⟩,(R u121 Z2935 121),(R (R Z4784 u8 8) u86 86)⟩,⟨⟨Z1029,(R (R Z6338 u16 16) u80 80),Z1029,Z1029⟩,(R u121 Z2100 121),Z3208,(R Z4895 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1102 21),Z6688,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2194 u44 44),(R u56 Z3266 56)⟩,⟨⟨(R u102 Z288 102),(R (R Z5317 u36 36) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1351,(R Z6951 u104 104),Z1351,Z1351⟩,(R (R Z2430 u103 103) u109 109),Z3525⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5556,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1511,(R (R Z7295 u16 16) u80 80),Z1511,Z1511⟩,Z2762,Z3859⟩,⟨⟨(R u65 Z872 65),Z6169,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u102 Z1755 102),(R (R Z7480 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2979 121),(R (R Z4806 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1173,(R (R Z6784 u16 16) u80 80),Z1173,Z1173⟩,(R u108 Z2255 108),Z3297⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5373 u36 36),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R Z7013 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2523 121),Z3632⟩,⟨⟨Z647,Z5699,Z647,Z647⟩,⟨Z1539,(R (R Z7400 u16 16) u80 80),Z1539,Z1539⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3886⟩,⟨⟨(R Z931 u86 86),Z6257,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u108 Z1853 108),(R Z7545 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3112 57),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5162,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1210 56),(R Z6857 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2272 108),Z3341⟩,⟨⟨Z472,Z5405,Z472,Z472⟩,⟨(R u91 Z1422 91),(R (R Z7077 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2588 u116 116),Z3690⟩,⟨⟨Z691,(R Z5777 u36 36),Z691,Z691⟩,⟨(R u91 Z1585 91),(R (R Z7432 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 (R u52 Z2877 52) 56),(R Z4762 u8 8)⟩,⟨⟨(R u91 Z982 91),(R (R Z6314 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),Z7762,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3188,(R Z4873 u8 8)⟩⟩,⟨⟨⟨Z183,(R Z5193 u86 86),Z183,Z183⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6909 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2351 u38 38),Z3417⟩,⟨⟨Z511,(R (R Z5468 u36 36) u86 86),Z511,Z511⟩,⟨(R Z1494 u85 85),(R (R Z7200 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u52 Z2651 52),Z3754⟩,⟨⟨Z761,Z5872,Z761,Z761⟩,⟨Z1645,(R (R Z7452 u16 16) u80 80),Z1645,Z1645⟩,(R u121 Z2940 121),(R (R Z4789 u8 8) u36 36)⟩,⟨⟨(R Z1038 u116 116),(R (R Z6344 u16 16) u80 80),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2122,Z3233,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5073 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1044 21),Z6509,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 Z2147 108),Z3245⟩,⟨⟨Z188,(R Z5216 u86 86),Z188,Z188⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6934 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2378 u109 109),Z3447⟩,⟨⟨(R u91 Z541 91),(R Z5479 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,Z7232,Z1500,Z1500⟩,(R u56 (R u52 Z2660 52) 56),Z3810⟩,⟨⟨Z768,(R Z5997 u104 104),Z768,Z768⟩,⟨(R Z1656 u80 80),(R (R Z7459 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u57 Z2947 57),(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5092 u36 36) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z6726,Z1108,Z1108⟩,(R u108 Z2203 108),(R u56 Z3275 56)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5325 u86 86),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1357,Z6977,Z1357,Z1357⟩,Z2437,Z3572⟩,⟨⟨(R u108 Z606 108),Z5587,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1517,(R (R Z7301 u16 16) u80 80),Z1517,Z1517⟩,(R u102 Z2796 102),Z3868⟩,⟨⟨Z906,(R Z6201 u104 104),Z906,Z906⟩,⟨(R Z1788 u36 36),(R (R Z7488 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4823 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z5128 u36 36),Z88,Z88⟩,⟨Z1184,(R (R Z6791 u16 16) u80 80),Z1184,Z1184⟩,(R u108 Z2260 108),(R Z3311 u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z5380 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1391 91),Z7028,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2547,Z3641⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5737,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1552 u86 86),(R (R Z7406 u16 16) u80 80),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u56 Z2863 56),(R Z4751 u8 8)⟩,⟨⟨Z936,(R (R Z6293 u16 16) u80 80),Z936,Z936⟩,⟨(R u37 Z1882 37),(R Z7652 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z3155 u109 109) u117 117),(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z141,Z5172,Z141,Z141⟩,⟨Z1232,Z6873,Z1232,Z1232⟩,(R u37 Z2284 37),Z3372⟩,⟨⟨Z491,(R Z5431 u86 86),Z491,Z491⟩,⟨(R u91 Z1427 91),(R Z7129 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2593 u116 116),Z3710⟩,⟨⟨Z705,Z5815,Z705,Z705⟩,⟨(R u91 Z1596 91),(R (R Z7438 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2924 57),(R (R Z4769 u8 8) u86 86)⟩,⟨⟨(R u52 Z1008 52),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1971 37),(R Z7803 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3199,(R Z4882 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5079,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6605 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2158 108),Z3257⟩,⟨⟨Z192,(R Z5271 u36 36),Z192,Z192⟩,⟨Z1329,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1329,Z1329⟩,Z2389,Z3491⟩,⟨⟨(R u91 Z550 91),(R Z5492 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,(R Z7257 u104 104),Z1504,Z1504⟩,(R u37 Z2703 37),Z3823⟩,⟨⟨(R Z773 u80 80),Z6080,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2952 57),(R (R Z4799 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5099 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R (R Z6749 u16 16) u80 80),Z1113,Z1113⟩,Z2214,(R u56 Z3279 56)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5337,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u27 Z1377 27),Z6996,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2460 u16 16) u44 44),Z3596⟩,⟨⟨Z618,Z5661,Z618,Z618⟩,⟨Z1522,(R (R Z7306 u16 16) u80 80),Z1522,Z1522⟩,(R u56 Z2811 56),Z3876⟩,⟨⟨Z913,Z6225,Z913,Z913⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7523 u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5148 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1197 u85 85),Z6823,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2264 108),(R Z3316 u120 120)⟩,⟨⟨(R u65 Z443 65),Z5388,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1397 27),(R (R Z7068 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2558,Z3651⟩,⟨⟨Z678,(R Z5754 u36 36),Z678,Z678⟩,⟨(R u27 Z1564 27),(R (R Z7423 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u56 Z2867 56),(R Z4755 u8 8)⟩,⟨⟨(R u91 Z967 91),(R (R Z6302 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7730,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,Z3174,(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5180,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6890,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,Z2330,Z3378⟩,⟨⟨Z501,(R Z5443 u86 86),Z501,Z501⟩,⟨Z1447,(R (R Z7190 u16 16) u80 80),Z1447,Z1447⟩,Z2639,Z3722⟩,⟨⟨(R Z718 u80 80),Z5844,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1621,(R (R Z7443 u16 16) u80 80),Z1621,Z1621⟩,(R u121 Z2932 121),(R Z4781 u8 8)⟩,⟨⟨Z1021,(R (R Z6329 u16 16) u80 80),Z1021,Z1021⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3204,(R Z4888 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5083,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1099 21),Z6664,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2170,Z3263⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5312,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1345,(R (R Z6944 u16 16) u80 80),Z1345,Z1345⟩,Z2418,Z3519⟩,⟨⟨(R u91 Z558 91),(R Z5507 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1508,(R Z7271 u104 104),Z1508,Z1508⟩,Z2753,Z3840⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6125,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7476 u16 16) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2974 121),(R (R (R Z4803 u8 8) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5110,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1151 21),(R (R Z6781 u16 16) u80 80),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2252 108),Z3291⟩,⟨⟨Z382,Z5354,Z382,Z382⟩,⟨(R u91 Z1381 91),Z7007,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2485 u80 80) u104 104),Z3614⟩,⟨⟨(R Z642 u5 5),Z5678,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1530,(R Z7362 u104 104),Z1530,Z1530⟩,Z2850,Z3882⟩,⟨⟨Z925,(R (R Z6236 u16 16) u80 80),Z925,Z925⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7541 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z3100 u116 116),(R Z4840 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5154 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1205 56),Z6843,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u108 Z2268 108),Z3322⟩,⟨⟨Z459,Z5400,Z459,Z459⟩,⟨(R u27 Z1403 27),(R (R Z7073 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2585,Z3668⟩,⟨⟨Z688,(R Z5772 u36 36),Z688,Z688⟩,⟨(R u27 Z1571 27),(R (R Z7428 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 (R u52 Z2872 52) 56),(R Z4759 u8 8)⟩,⟨⟨(R u91 Z977 91),(R (R Z6310 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7754,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z3183,(R (R Z4866 u8 8) u36 36)⟩⟩,⟨⟨⟨Z178,Z5190,Z178,Z178⟩,⟨(R (R Z1253 u86 86) u120 120),Z6899,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,Z2345,Z3385⟩,⟨⟨Z508,(R Z5453 u86 86),Z508,Z508⟩,⟨Z1477,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1477,Z1477⟩,(R Z2645 u116 116),Z3749⟩,⟨⟨(R Z723 u80 80),Z5854,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1636,(R (R Z7448 u16 16) u80 80),Z1636,Z1636⟩,(R u121 Z2936 121),(R Z4785 u8 8)⟩,⟨⟨Z1032,(R (R Z6339 u16 16) u80 80),Z1032,Z1032⟩,(R u121 Z2106 121),Z3209,(R Z4896 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5088 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1103 21),(R (R Z6716 u16 16) u80 80),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R Z2195 u44 44),Z3267⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z5318 u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1353,Z6953,Z1353,Z1353⟩,(R (R Z2432 u103 103) u109 109),Z3536⟩,⟨⟨Z593,Z5569,Z593,Z593⟩,⟨Z1512,(R (R Z7296 u16 16) u80 80),Z1512,Z1512⟩,(R u56 Z2764 56),Z3860⟩,⟨⟨(R Z878 u85 85),(R (R Z6173 u16 16) u80 80),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1762 u97 97),(R (R Z7481 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2980 121),(R (R Z4807 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1180,Z1180⟩,(R u108 Z2256 108),Z3300⟩,⟨⟨(R Z402 u104 104),(R Z5375 u36 36),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1387 91),(R Z7015 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2529 121),Z3633⟩,⟨⟨Z656,Z5705,Z656,Z656⟩,⟨Z1545,(R (R Z7401 u16 16) u80 80),Z1545,Z1545⟩,(R (R Z2857 u103 103) u120 120),(R (R Z3991 u8 8) u86 86)⟩,⟨⟨(R Z932 u86 86),(R Z6261 u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u108 Z1859 108),Z7554,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3118 57),(R (R Z4849 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5163,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,(R Z6858 u104 104),Z1212,Z1212⟩,(R u108 Z2274 108),Z3351⟩,⟨⟨Z475,Z5409,Z475,Z475⟩,⟨(R u91 Z1423 91),(R (R Z7079 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2589 u116 116),Z3691⟩,⟨⟨(R Z694 u16 16),(R Z5780 u36 36),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1586 91),(R (R Z7433 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 (R u52 Z2878 52) 56),(R Z4763 u8 8)⟩,⟨⟨Z985,(R (R Z6316 u16 16) u80 80),Z985,Z985⟩,⟨(R u37 Z1961 37),(R Z7770 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3193,(R Z4874 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z5198 u36 36),Z184,Z184⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6917 u16 16) u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2353 u38 38),Z3432⟩,⟨⟨Z512,(R (R Z5470 u36 36) u86 86),Z512,Z512⟩,⟨(R Z1495 u85 85),(R (R Z7201 u16 16) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u56 (R u52 Z2652 52) 56),Z3756⟩,⟨⟨Z763,Z5946,Z763,Z763⟩,⟨Z1647,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1647,Z1647⟩,(R u121 Z2941 121),(R Z4790 u8 8)⟩,⟨⟨(R Z1039 u116 116),(R (R Z6345 u16 16) u80 80),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2134,Z3234,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5074,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z6538 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2152,Z3246⟩,⟨⟨Z189,(R Z5219 u86 86),Z189,Z189⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6935 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2382,Z3449⟩,⟨⟨(R u91 Z544 91),(R Z5481 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,Z7236,Z1501,Z1501⟩,(R u52 Z2662 52),Z3813⟩,⟨⟨Z770,(R (R Z6042 u16 16) u80 80),Z770,Z770⟩,⟨(R Z1657 u80 80),(R (R Z7460 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u57 Z2948 57),(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5093 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z6730,Z1109,Z1109⟩,(R u108 Z2205 108),Z3276⟩,⟨⟨Z334,(R Z5326 u86 86),Z334,Z334⟩,⟨(R u27 Z1362 27),Z6982,(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2438,Z3575⟩,⟨⟨(R u108 Z607 108),Z5596,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1518,(R (R Z7302 u16 16) u80 80),Z1518,Z1518⟩,(R (R (R Z2801 u86 86) u117 117) u120 120),Z3873⟩,⟨⟨Z907,(R Z6202 u104 104),Z907,Z907⟩,⟨Z1799,(R Z7504 u104 104),Z1799,Z1799⟩,(R u57 (R u27 Z3015 27) 57),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5131,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z6792 u16 16) u80 80),Z1193,Z1193⟩,(R u108 Z2261 108),(R Z3312 u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z5381 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1393 91),Z7030,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2553 52),Z3642⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5750,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1553,(R (R Z7408 u16 16) u80 80),Z1553,Z1553⟩,(R u56 (R u52 Z2864 52) 56),(R Z4752 u8 8)⟩,⟨⟨(R u27 Z941 27),(R (R Z6294 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),(R Z7664 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3158,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5175,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1233,Z6877,Z1233,Z1233⟩,(R u37 Z2285 37),Z3373⟩,⟨⟨Z492,(R Z5432 u86 86),Z492,Z492⟩,⟨(R u91 Z1428 91),Z7165,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2594,Z3716⟩,⟨⟨Z707,Z5816,Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z7439 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2929 57),(R (R Z4774 u8 8) u36 36)⟩,⟨⟨Z1010,(R (R Z6325 u16 16) u80 80),Z1010,Z1010⟩,⟨(R u37 Z1972 37),(R Z7807 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3200,(R Z4883 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z6606 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u108 Z2159 108),Z3258⟩,⟨⟨Z193,Z5283,Z193,Z193⟩,⟨Z1330,(R (R Z6940 u16 16) u80 80),Z1330,Z1330⟩,Z2392,Z3495⟩,⟨⟨(R u91 Z554 91),(R Z5493 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1505,Z7263,Z1505,Z1505⟩,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨⟨(R Z774 u80 80),(R (R Z6109 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1712,Z1712⟩,(R u57 Z2954 57),(R (R Z4800 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5100 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z6756 u104 104),Z1114,Z1114⟩,Z2222,(R u56 Z3281 56)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5338,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1378 91),Z7000,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2462 108),Z3602⟩,⟨⟨Z621,(R Z5665 u36 36),Z621,Z621⟩,⟨Z1525,Z7350,Z1525,Z1525⟩,(R u56 Z2813 56),Z3879⟩,⟨⟨Z918,(R (R Z6233 u16 16) u80 80),Z918,Z918⟩,⟨(R (R Z1813 u97 97) u103 103),Z7525,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5150 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u85 85),Z6833,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2265 108),Z3317⟩,⟨⟨(R u65 Z447 65),Z5389,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),(R (R Z7070 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2560,Z3661⟩,⟨⟨Z679,(R Z5755 u36 36),Z679,Z679⟩,⟨(R u27 Z1565 27),(R (R Z7424 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2869 56),(R Z4756 u8 8)⟩,⟨⟨(R u91 Z970 91),(R (R Z6303 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u102 (R u101 Z1937 101) 102),(R Z7742 u104 104),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z3178,(R (R Z4862 u8 8) u36 36)⟩⟩,⟨⟨⟨Z172,Z5181,Z172,Z172⟩,⟨(R (R Z1250 u86 86) u120 120),Z6891,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,Z2336,Z3380⟩,⟨⟨Z504,(R (R Z5444 u36 36) u86 86),Z504,Z504⟩,⟨(R u21 Z1455 21),(R (R Z7191 u16 16) u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2641 u116 116),Z3742⟩,⟨⟨(R Z719 u80 80),Z5845,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z7444 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z2933 121),(R Z4782 u8 8)⟩,⟨⟨Z1026,(R (R Z6330 u16 16) u80 80),Z1026,Z1026⟩,(R u57 Z2067 57),Z3206,(R Z4889 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5085,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z6665,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2191 u44 44),Z3264⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5314 u86 86),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1347,(R (R Z6945 u16 16) u80 80),Z1347,Z1347⟩,Z2427,Z3521⟩,⟨⟨Z560,(R Z5508 u86 86),Z560,Z560⟩,⟨Z1509,Z7286,Z1509,Z1509⟩,(R u56 Z2755 56),Z3854⟩,⟨⟨(R u65 Z859 65),(R Z6137 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),(R (R Z7477 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2976 121),(R (R Z4804 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R (R Z6782 u16 16) u80 80),Z1158,Z1158⟩,(R u108 Z2253 108),Z3294⟩,⟨⟨Z385,Z5360,Z385,Z385⟩,⟨(R u91 Z1382 91),(R Z7010 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2488,Z3616⟩,⟨⟨(R Z643 u5 5),Z5688,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,(R Z7372 u104 104),Z1533,Z1533⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3883⟩,⟨⟨Z929,Z6237,Z929,Z929⟩,⟨(R u108 Z1846 108),(R Z7543 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3105,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5155 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,Z6847,Z1206,Z1206⟩,(R u108 Z2269 108),Z3326⟩,⟨⟨Z466,Z5401,Z466,Z466⟩,⟨(R u27 Z1404 27),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2586,Z3670⟩,⟨⟨Z689,(R Z5774 u36 36),Z689,Z689⟩,⟨(R u91 Z1580 91),(R (R Z7429 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2873 56),(R Z4760 u8 8)⟩,⟨⟨(R u91 Z979 91),(R (R Z6312 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7756,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3186,(R (R Z4867 u8 8) u36 36)⟩⟩,⟨⟨⟨Z181,Z5191,Z181,Z181⟩,⟨Z1254,Z6900,Z1254,Z1254⟩,Z2348,Z3390⟩,⟨⟨Z509,(R Z5462 u86 86),Z509,Z509⟩,⟨Z1483,(R (R Z7196 u16 16) u80 80),Z1483,Z1483⟩,(R u56 (R u52 Z2648 52) 56),Z3750⟩,⟨⟨Z724,Z5866,Z724,Z724⟩,⟨Z1641,(R (R Z7450 u16 16) u80 80),Z1641,Z1641⟩,(R u121 Z2938 121),(R Z4787 u8 8)⟩,⟨⟨Z1036,(R (R Z6340 u16 16) u80 80),Z1036,Z1036⟩,(R (R Z2112 u97 97) u109 109),Z3210,(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5089 u86 86),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1104 21),Z6719,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2197 108),(R u56 Z3269 56)⟩,⟨⟨Z300,(R Z5319 u86 86),Z300,Z300⟩,⟨Z1354,Z6956,Z1354,Z1354⟩,(R Z2433 u103 103),Z3539⟩,⟨⟨(R u108 Z595 108),Z5579,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1513,(R (R Z7297 u16 16) u80 80),Z1513,Z1513⟩,(R u56 Z2768 56),Z3861⟩,⟨⟨Z883,(R (R Z6174 u16 16) u80 80),Z883,Z883⟩,⟨Z1765,(R (R Z7482 u16 16) u80 80),Z1765,Z1765⟩,(R u121 Z2981 121),(R (R Z4810 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z6787 u16 16) u80 80),Z1181,Z1181⟩,(R u108 Z2257 108),Z3303⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z5376 u36 36),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1388 91),Z7022,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2537 u97 97) u117 117),Z3635⟩,⟨⟨(R Z665 u69 69),Z5732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1548 u86 86),(R (R Z7402 u16 16) u80 80),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u56 (R u52 Z2860 52) 56),(R Z4733 u8 8)⟩,⟨⟨Z933,Z6273,Z933,Z933⟩,⟨(R (R Z1867 u104 104) u116 116),Z7556,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z3132 121),(R Z4851 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5165,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1214 56),(R Z6860 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2275 108),Z3352⟩,⟨⟨Z484,Z5410,Z484,Z484⟩,⟨(R u91 Z1424 91),(R (R Z7080 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2590 u116 116),Z3692⟩,⟨⟨Z702,(R Z5786 u36 36),Z702,Z702⟩,⟨(R u91 Z1590 91),(R (R Z7434 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2879 56),(R Z4765 u8 8)⟩,⟨⟨Z989,(R (R (R Z6317 u16 16) u80 80) u104 104),Z989,Z989⟩,⟨(R u37 Z1962 37),(R Z7773 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3196,(R Z4875 u8 8)⟩⟩,⟨⟨⟨Z185,Z5205,Z185,Z185⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2354 u38 38),Z3433⟩,⟨⟨(R u27 Z518 27),(R (R Z5471 u36 36) u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1496,(R Z7207 u104 104),Z1496,Z1496⟩,(R u56 (R u52 Z2654 52) 56),Z3762⟩,⟨⟨Z764,(R (R Z5969 u16 16) u80 80),Z764,Z764⟩,⟨Z1650,(R (R Z7455 u16 16) u80 80),Z1650,Z1650⟩,(R u121 Z2942 121),(R Z4791 u8 8)⟩,⟨⟨(R Z1040 u116 116),(R (R Z6348 u16 16) u80 80),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2135,Z3237,Z5066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22178 ok22178)
