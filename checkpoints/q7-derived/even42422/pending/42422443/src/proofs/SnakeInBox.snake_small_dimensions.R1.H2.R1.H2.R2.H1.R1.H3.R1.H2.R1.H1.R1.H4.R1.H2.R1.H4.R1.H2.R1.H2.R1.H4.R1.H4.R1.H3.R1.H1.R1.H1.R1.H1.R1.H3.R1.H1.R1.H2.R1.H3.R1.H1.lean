import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s38483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904001) (lf 8781541995173441486908) (lf 57349)) (node (lf 125906229502117) (lf 126454307012636) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010401) (lf 8855401018067335692328) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369789603) (lf 103363622961166) (lf 15369789603) (lf 15369789603))) (node (node (lf 7379454317793297612932) (lf 3309873) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 13423345728) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 9371954901322555981888) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 108861986488346) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404224882845128286226) (lf 3162479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 6346436649659320827928) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 8117261021547782684680) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 129757271130206) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076303) (lf 864776899690758172) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504349) (lf 900814493943431196) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 8117261023746805940236) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 8117459193125526880288) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204359) (lf 3195139) (lf 8707863110767084290118) (lf 1204359)) (node (lf 15503515811) (lf 102265856147496) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 8265006130714777223212) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443613413) (lf 7674566188674247294990) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 123159530176596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302181903) (lf 1144050658216755320) (lf 5302181903) (lf 5302181903)) (node (lf 132507192090799) (lf 129753110380576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 134153036562613) (lf 8264916047727113371672) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120967193) (lf 8117459179931387346952) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 7674584209669826576410) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342732825) (lf 1008901983371526190) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187765) (lf 9371909845535072895004) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 9445453618654073847820) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 130852622024736) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3244303) (lf 129756331606096) (lf 1105927)) (node (lf 101716168319113) (lf 117659287601196) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369576581) (lf 9298167914032467279916) (lf 15369576581) (lf 15369576581)) (node (lf 1925227) (lf 8117414147233648443406) (lf 1925227) (lf 1925227))) (node (node (lf 115459056910483) (lf 3244369) (lf 115459056910483) (lf 115459056910483)) (node (lf 131403519221903) (lf 136354743648356) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580942) (lf 76974940848136) (lf 184724396580942) (lf 184724396580942)) (node (lf 1974385) (lf 122057602613296) (lf 1974385) (lf 1974385))) (node (node (lf 121506840682651) (lf 3473791) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 129751499767816) (lf 14698569883) (lf 14698569883)) (node (lf 16712106168) (lf 8781541976481743814682) (lf 16712106168) (lf 16712106168))) (node (node (lf 123708011454617) (lf 1144046255204073539) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 9371720695450234617886) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838175) (lf 103363488743436) (lf 8657838175) (lf 8657838175)) (node (lf 1153061708313116862) (lf 8191291207615796346916) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13356032135) (lf 3326241) (lf 130856782774366) (lf 13356032135)) (node (lf 3288702989) (lf 136351119769646) (lf 3288702989) (lf 3288702989)) (node (lf 127007083520135) (lf 8855301948771138011194) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 8191345238716696985614) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677910025) (lf 3277151) (lf 1677910025) (lf 1677910025)) (node (lf 35737416605737) (lf 8486204919017992585240) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 87970057289736) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 1622086) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 52229017165851) (lf 15033172035) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 9150593950447406153752) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 90169349013516) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 130852219371546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 8265006128515753967656) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 120955675049996) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889525345) (lf 8191246178216592326704) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 155655) (lf 141304224751809) (lf 130854501072956) (lf 155655)) (node (lf 8412490009117514285188) (lf 139648446742556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 9298167911833444024360) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571042) (lf 122055320911886) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1171595) (lf 3408183) (lf 1171595) (lf 1171595)) (node (lf 130304007577765) (lf 131954281152576) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695883) (lf 9372026958916594040896) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 1261594) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10404369013426501148690) (lf 3309935) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1080961229026328744) (lf 7895963151853741735960) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122060220809366) (lf 87970057289736) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056403) (lf 1949806) (lf 2056403) (lf 2056403))) (node (node (lf 8191075032088930599054) (lf 1116978478823964700) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 8781343810401557757964) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224653501) (lf 8191291205416773091360) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3211529) (lf 130855172161606) (lf 1335443)) (node (lf 8486285992611741450374) (lf 117659019165736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 963880282963492908) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260004) (lf 8781370833098833657870) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1216014783430770703) (lf 3211591) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288719375) (lf 123159664394326) (lf 3288719375) (lf 3288719375)) (node (lf 14027448519) (lf 9150593984532266614870) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 103365099356196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477275) (lf 3473785) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 9297933715856727310360) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 9445624753240890982408) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 8117360110635189665818) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625756967207516225564) (lf 1116998270033264704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665325) (lf 9150666010240467468316) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 8117306059743079727116) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14093889002892771967038) (lf 9445804910420125663264) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 4764803079) (lf 3522835) (lf 9445795929609149972560) (lf 4764803079)) (node (lf 828755251310133384) (lf 136350985551916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15302459524) (lf 8855446057362144362542) (lf 15302459524) (lf 15302459524)) (node (lf 893035) (lf 8117459183229922230286) (lf 893035) (lf 893035))) (node (node (lf 10268893331) (lf 3227993) (lf 10268893331) (lf 10268893331)) (node (lf 1071961176731410598) (lf 138555109113976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184725470445649) (lf 7674476113383164837896) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202577) (lf 140749300564016) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 103914654638221) (lf 10469531676) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639513) (lf 963880281621315608) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 9445795890026731372552) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 8707800036183045177370) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453079196) (lf 85772107743256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697964) (lf 9150539910550412492830) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510321745) (lf 8191246158425383026700) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841393) (lf 8191345250811324891172) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1188963496369373188) (lf 3375401) (lf 130857722298476) (lf 1188963496369373188)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (node (lf 1035941177416278150) (lf 9298167921729048674362) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13429788193594314407980) (lf 9445723835731228196878) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 101715631349897) (lf 3375461) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 9371648634557661675544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 108860778528776) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 120960238452816) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 86441664369572614550765582) (lf 16912572540) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001394393243) (lf 9298185917435860516888) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 114358605185036) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492541) (lf 8191093047033168429088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274414894044026257412) (lf 138548666662936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 9371810772940340330536) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 122055186694156) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926621089857) (lf 8191291214212866113584) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 8707800060372300988486) (lf 548883)) (node (lf 3154452519) (lf 117658348077086) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 9298275998224501112872) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603345246266892386) (lf 140747018862606) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 147337511018500) (lf 3391803) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915460010125) (lf 14362935382) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491869834) (lf 1080981571735781462) (lf 128657491869834) (lf 128657491869834)) (node (lf 69826572574823) (lf 90170691190816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 8855193843688383250456) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 8781388844198808289288) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 140753461313646) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140077751713934) (lf 1008893187278503966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221912093) (lf 7084387479601361141788) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 6936696424625011425292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664395965) (lf 120957017227296) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 120960238452816) (lf 2483101701)) (node (lf 26940786647049) (lf 138549740404776) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 8265096202707324796972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1612345298024710182) (lf 6936768483318561112078) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 927828394254614662) (lf 3162443) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 9298240000213807661152) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 122056797306916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569883) (lf 3391869) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 8264952076524132401176) (lf 1564823) (lf 1564823)) (node (lf 104576584825608357357961242) (lf 8707800026287440527368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 8117414153830718210074) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910173) (lf 136352864755832) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 6862945487022662680606) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 7305703363693911605260) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 8707655926492527198244) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9597689991) (lf 3293467) (lf 8781650099156684619868) (lf 9597689991)) (node (lf 7181131821) (lf 102266258800686) (lf 7181131821) (lf 7181131821)) (node (lf 56630687948871) (lf 8855274923874838855732) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 8781541969884674048014) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3195229) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176664227982) (lf 6198808653873847435288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 8707493781512778776584) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 122058407919676) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 846764701413228684) (lf 11678081070) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622837) (lf 7896161310237346398232) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 7674485122781442850828) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 120956614574106) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 6862972514117985091624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 9445624755439914237964) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808609) (lf 8781650068370359042084) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972293469052932) (lf 3244331) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 116560715481146) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 1135017070146060352) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 130851414065166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101165338640520) (lf 3408231) (lf 101165338640520) (lf 101165338640520)) (node (lf 97318524526761) (lf 900806797093486616) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241820755) (lf 1114120) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731837104) (lf 130855843250256) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122606352326811) (lf 783709907374686232) (lf 122606352326811) (lf 122606352326811)) (node (lf 137451571470490) (lf 7895918118056491204636) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103322218653) (lf 129751768203276) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 7674638256163890004000) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692565667) (lf 95667980976156) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 1117002670025932840) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 129751768203276) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002361) (lf 120958090969136) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 9482770506747171569856) (lf 120959567364166) (lf 1138821)) (node (lf 11745435815) (lf 139648580960286) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 8264952087519248678956) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603345246266892324) (lf 8117261024846317568014) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 774704907278172292) (lf 3277117) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 16644636792) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 1135030264822464608) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 114359947362336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 7084324427007554584600) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885273) (lf 8191147077034557440008) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 8191075029336124031002) (lf 8389566549) (lf 8389566549))) (node (node (lf 53328528793629) (lf 109962706640940) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570745373) (lf 8486367050803601473564) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025195679) (lf 8191075021639542636556) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345000124) (lf 122056528871456) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122437) (lf 3293453) (lf 122059750096976) (lf 1122437)) (node (lf 92919941079177) (lf 102266124582956) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 130857387704518) (lf 8191147080333092323342) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1234031379621265427) (lf 3293515) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 97318524477583) (lf 131956428636256) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 9372081019704308629600) (lf 14966972559) (lf 14966972559)) (node (lf 8855513644349823500462) (lf 103365904662576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51131384569869) (lf 3359103) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825639465) (lf 9371756720948718764056) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 9445723832432693313544) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283577) (lf 8117459189826991996954) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123708011454623) (lf 1135030260728823904) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 9150341752166807830558) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 96766418878476) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 8191246171619522560036) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 140752253354076) (lf 10134610055)) (node (lf 1342130966965354530) (lf 123156980039726) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98531217821735768159698950) (lf 9298023803242437673012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 114358739402766) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3342685) (lf 14429642887) (lf 14429642887)) (node (lf 62125695688749) (lf 7084252369413516525592) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429430990) (lf 8117206978352254140424) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577380161132323012656) (lf 140750105870396) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 990895282651873420) (lf 1638539) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416524441) (lf 9371900836136794882072) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 8707502790911056789516) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 122056126218266) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 13423018008) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 7084387486198430908456) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 8707800028486463782924) (lf 8657838113) (lf 8657838113)) (node (lf 70927023611969) (lf 8191201142220318539824) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110512261243017) (lf 3440943) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 131953878499386) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 9298122889031309770816) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 87971265249306) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 32437673631771) (lf 3195245) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 8486213926217247342616) (lf 132503030849705) (lf 132503030849705)) (node (lf 134155184283858) (lf 6051225685288554807304) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011597390000) (lf 129757136912476) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 122606352326799) (lf 1008889885857701912) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026797) (lf 7084306414808068325404) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 6493947545257412608012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224768189) (lf 8781442900588476366880) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905692598437) (lf 116558702215196) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214430625952) (lf 84671925010446) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358969585) (lf 129754184122416) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 120958896275516) (lf 155653)) (node (lf 125906229436549) (lf 131951865233436) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 9150548923247225389096) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772475619) (lf 108861181181966) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812294652502150) (lf 3391797) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 116561118134336) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486246157188972610) (lf 9298194946625347829824) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135039063399416036) (lf 114359544709146) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 7084306412609045069848) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631447) (lf 8191047997842755108872) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 130856782774366) (lf 2007267) (lf 2007267))) (node (node (lf 122606218043535) (lf 109961632899100) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 7822194192156302082076) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 8191048000041778364428) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 108862389141536) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335431) (lf 3318163) (lf 8781650087062056714310) (lf 1335431)) (node (lf 11745419399) (lf 105564391079976) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 8855301941074556616748) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079461) (lf 8117288046444081840142) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1215997190170861574) (lf 3522881) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8707709976289488437388) (lf 125358553464916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 130852622024736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 134152768102564) (lf 8412490000317058220056) (lf 134152768102564) (lf 134152768102564)) (node (lf 1549291054145634328) (lf 8191246156226359771144) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114389) (lf 90170288537626) (lf 16712114389) (lf 16712114389))) (node (node (lf 53330676293657) (lf 109963646165050) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 8855446047466539712540) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 6493992581253686394892) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023726687) (lf 140748226822176) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1006706695) (lf 3260687) (lf 130855843250256) (lf 1006706695)) (node (lf 101716705222793) (lf 123156845821996) (lf 101716705222793) (lf 101716705222793)) (node (lf 15369674885) (lf 9371954890327439704108) (lf 15369674885) (lf 15369674885)) (node (lf 7449976939) (lf 103363622961166) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3260753) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 136355548954736) (lf 131403384938639) (lf 131403384938639)) (node (lf 184725470322766) (lf 6051162634893771505672) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084202605) (lf 1441840) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914386186381) (lf 3211649) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120705081) (lf 8486367048604578218008) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 130851011411976) (lf 16846119067) (lf 16846119067)) (node (lf 17181909176) (lf 8117504225823265783834) (lf 17181909176) (lf 17181909176))) (node (node (lf 864779649745649816) (lf 1135043454868357240) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971869) (lf 8486285987109820284958) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338081) (lf 8781496932788888633356) (lf 6510338081) (lf 6510338081)) (node (lf 1148555359906676926) (lf 114360215797796) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 140752387571806) (lf 7305658333200028598407)) (node (lf 7315267629) (lf 138550143057966) (lf 7315267629) (lf 7315267629)) (node (lf 127008023044231) (lf 9298023806540972556346) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792429613) (lf 120955809267726) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188937) (lf 3318163) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695672361) (lf 8855139800492854706200) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 90169080578056) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 129755660517446) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18144022421519) (lf 16107266160) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094124059) (lf 9298167903037351002136) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218715) (lf 96766418878476) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 140747824168986) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 126454038577176) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 8855301938875533361192) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 8707854071681992327180) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525313) (lf 108863462883376) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 286727) (lf 141304224686273) (lf 8117504250012521594950) (lf 286727)) (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 9371954888128416448552) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 1163278) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3424567) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 136352327729216) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 9298276011418640646208) (lf 1925339) (lf 1925339)) (node (lf 1135039063399366828) (lf 129752707727386) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 87421711769747) (lf 3342703) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080969475564880044) (lf 8264898033328603856920) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211594469526) (lf 9445453616455050592264) (lf 118211594469526) (lf 118211594469526)) (node (lf 1859795) (lf 2097280) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104918) (lf 1134992877333479452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977645) (lf 6862999529118679597084) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 9445426597056309575692) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 8707800039481580060704) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 729663413244969092) (lf 3227913) (lf 140750776959046) (lf 729663413244969092)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 1117002670294368300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 7305649321597894688782) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3227975) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 9371954913417183887446) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 108862657576996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129505521691) (lf 3187075) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 9371720692151699734552) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 8117504215927661133832) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 8191147086930162090010) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756967207516225560) (lf 1135012668542779456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399665309) (lf 9372026939125384740892) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265145767599913156766) (lf 8191093036038052151308) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 7305703376888051138596) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543626759) (lf 3162395) (lf 9445804936808404729936) (lf 1543626759)) (node (lf 828759099802173576) (lf 138550008840236) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125358554284164) (lf 9298167915131978907694) (lf 125358554284164) (lf 125358554284164)) (node (lf 909419) (lf 8191246159524894654478) (lf 909419) (lf 909419))) (node (node (lf 10671562903) (lf 3277145) (lf 10671562903) (lf 10671562903)) (node (lf 1071953480082833550) (lf 139654620758136) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085573321) (lf 8117197971152999383048) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 108864268189756) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121506840682637) (lf 10604339230) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 1008916277895102488) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 78074720927756) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523833403) (lf 8781587012478017601562) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079192) (lf 86871619387416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697948) (lf 8412724190796216795166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838173) (lf 108861046964236) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841377) (lf 8707854084876131860516) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188972292462395396) (lf 3457321) (lf 140753327095916) (lf 1188972292462395396)) (node (lf 4094009357) (lf 123157382692916) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575462789254) (lf 9298239979323086733370) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788191944845590572) (lf 122055320911886) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 828750302635278472) (lf 3391845) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11216124826914795126824) (lf 6346391613663047041048) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 114358336749576) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 122059750096976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615255) (lf 17046790270) (lf 88521357615255) (lf 88521357615255)) (node (lf 104466222637210) (lf 9150666008041444212760) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103053766813) (lf 120955675049996) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889361469) (lf 8707601881097975398432) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 954873083440300072) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 8707863078881247084556) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926620958785) (lf 114361021104176) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548899) (lf 141303419248833) (lf 8781587036667273412678) (lf 548899)) (node (lf 6912548903) (lf 123155906297886) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 9372080988917983051816) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426148) (lf 5903651735997144842254) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 147337511141389) (lf 3522875) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812884133) (lf 15034024032) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1117010368754810966) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 96767761055776) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363716799950966136868) (lf 9297915701458217795608) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5839167513) (lf 7305703361494888349704) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 6493974574551758274586) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 1134993976845107230) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424395685918) (lf 7305631306099873546252) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104127525053) (lf 8707854082677108604960) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 8707854109065387671632) (lf 2483134469)) (node (lf 31338833158153) (lf 139649252048936) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933327044768) (lf 9150539918246993887276) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 7305703364793423233038) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 927837190347636870) (lf 3195211) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4228243471) (lf 139652339056726) (lf 4228243471) (lf 4228243471)) (node (lf 16040714439) (lf 9372026976508780085344) (lf 16040714439) (lf 16040714439)) (node (lf 140203773255855) (lf 1343524) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 33537319477261) (lf 3416479) (lf 33537319477261) (lf 33537319477261)) (node (lf 1368215) (lf 8412526029114077249560) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 9445669789237164769288) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 103364428267546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863954589) (lf 1080981567642140758) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138605) (lf 900812295054360606) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 7674638245168773726220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 8117414159328276348964) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3326235) (lf 9445732885811436437596) (lf 10134560903)) (node (lf 1342104577880981538) (lf 105564793733166) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027736550504854511682) (lf 9297996781644673400884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 9445624756539425865742) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3244381) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 6346382606463792283672) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 8781280757807751200776) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 1540156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 990879889489084556) (lf 12080734260) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526441) (lf 8265096191712208519192) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 8117206980551277395980) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8707854079378573721626) (lf 16980599003) (lf 16980599003))) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 8264925063722461151272) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 8117504218126684389388) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 9445732855025110859812) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110511187370119) (lf 3260715) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1144024269400817728) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873069) (lf 140747018862606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 828750302635278472) (lf 3424615) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 7822131139562495524888) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852499029) (lf 129751499767816) (lf 7852499029) (lf 7852499029)) (node (lf 1085498367919390896) (lf 140751448047696) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357582479) (lf 864774700667502616) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705688218) (lf 8264852999531353325596) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103053717661) (lf 130851279847436) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 8117360113933724549152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229436579) (lf 98966515908636) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1135017068535447592) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714698912) (lf 130851279847436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002353) (lf 8707854091473201627184) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204357) (lf 9482770506746634698944) (lf 8707854103567829532742) (lf 1204357)) (node (lf 11342766215) (lf 94569274638376) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 9297969755648862617644) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676963) (lf 84671925010446) (lf 15906676963) (lf 15906676963))) (node (node (lf 85771370446980) (lf 3309885) (lf 85771370446980) (lf 85771370446980)) (node (lf 1062952877965025444) (lf 16913072252) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465167) (lf 1144037464077221984) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332567638062) (lf 120957017227296) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6862900449933387776138) (lf 3473779) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134702591025317) (lf 900814493674995736) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967253) (lf 96766150443016) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 87971265249306) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342749209) (lf 1008900883859898412) (lf 35736342749209) (lf 35736342749209)) (node (lf 95507501207548606221221916) (lf 8855301932278463594524) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862871) (lf 87970325725196) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513899808129212) (lf 8707863089876363362336) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3326221) (lf 8707863116264642429008) (lf 11074117765)) (node (lf 97318121824393) (lf 105564659515436) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 9371909854331165917228) (lf 811075) (lf 811075)) (node (lf 130857387704486) (lf 96766553096206) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 136354475212896) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 9298276037806919712880) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762365821102) (lf 108863462883376) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10478164998020239958042) (lf 3383707) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825639449) (lf 8264979098121896673304) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 122054918258696) (lf 14967070931) (lf 14967070931)) (node (lf 17181909236) (lf 8191246166121964421146) (lf 17181909236) (lf 17181909236))) (node (node (lf 106113677893785) (lf 1144037459983581280) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 9297915704756752678942) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 8707655913298387664908) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153061709118554334) (lf 8707755005684329529380) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 11208351879) (lf 3178785) (lf 8781713149551467921500) (lf 11208351879)) (node (lf 1417261) (lf 125356003328046) (lf 1417261) (lf 1417261)) (node (lf 127007486189767) (lf 9298167918430513791028) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 8707800029585975410702) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 7822122132363240767512) (lf 35737416622121) (lf 35737416622121)) (node (lf 131956429430984) (lf 78074452492296) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363565) (lf 114362497499206) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282853224588) (lf 14228217940) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622825) (lf 8265105198911463276568) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 9445372553860781031436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 8707863086577828479002) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235080355) (lf 116558433779736) (lf 15235080355) (lf 15235080355)) (node (lf 4228341807) (lf 7822257249148155150376) (lf 4228341807) (lf 4228341807)) (node (lf 70925010214945) (lf 8781587004781436207116) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590897) (lf 8707709976285125509168) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 756688309476966532) (lf 3457327) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 136351925076026) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 8855446067257749012544) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 90170288537626) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 50029859676187) (lf 3260781) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 8855148807692109463576) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 6493947543058389352456) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 130856648556636) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 1080947480969371672) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026781) (lf 6641602571436743295004) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 6936669403027247153164) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180253) (lf 8117414157129253093408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125906229469349) (lf 117658213859356) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 8855392010868080934952) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 87970459942926) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 130853695766576) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 286725) (lf 141304224751857) (lf 8781641074365243818044) (lf 286725)) (node (lf 6641602578041397330052) (lf 136349911810076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 8855446054063609479208) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 114358739402766) (lf 15504007331) (lf 15504007331))) (node (node (lf 900812294652502148) (lf 3473717) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 117660629778496) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 9150666030031676768320) (lf 1794255) (lf 1794255)) (node (lf 1080994218402152620) (lf 120956614574106) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10404369013426501156891) (lf 3260783) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 864788446912544936) (lf 900812294651707416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 84671522357256) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 140752387571806) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064438813) (lf 8264916049926136627228) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 84671790792716) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 8781541979780278698016) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3383707) (lf 9445732873716808532038) (lf 1204363)) (node (lf 15503581351) (lf 13423149096) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 9298023798844391161900) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 87970459942926) (lf 15906676901) (lf 15906676901))) (node (node (lf 1216014782356905990) (lf 3547567) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 9150548947436481200212) (lf 6375989263) (lf 6375989263)) (node (lf 132507192058031) (lf 140748226822176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 134153036538020) (lf 8855211858086892765208) (lf 134153036538020) (lf 134153036538020)) (node (lf 1549304248956272664) (lf 108860778528776) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114357) (lf 6936768489915630878746) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625612834976808796184) (lf 1008911878976176192) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187741) (lf 9298167905236374257692) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 6936714439023520940044) (lf 140202699612319) (lf 140202699612319)) (node (lf 14093889002893577404478) (lf 8781713116566119088160) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1543577607) (lf 3293455) (lf 140751448047696) (lf 1543577607)) (node (lf 828759099802173604) (lf 125355869110316) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15302557896) (lf 1080973873409556526) (lf 15302557896) (lf 15302557896)) (node (lf 7315742819) (lf 8781496933888400261134) (lf 7315742819) (lf 7315742819))) (node (node (lf 2080563219) (lf 3293521) (lf 2080563219) (lf 2080563219)) (node (lf 131404458745999) (lf 138554572243056) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 6936606350433440595976) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 129754184122416) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572230797) (lf 10201686040) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 8855301930079440338968) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 140746616209416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8191291202118238208026) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008894837821505688) (lf 1144050654123114616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905906333) (lf 8855220868584682405918) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329681) (lf 7674737324360576057356) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 8707800041680603316260) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3227941) (lf 8781713150650979549278) (lf 1122313)) (node (lf 4094009381) (lf 139649654702126) (lf 4094009381) (lf 4094009381)) (node (lf 1035945575865450695) (lf 1135017069743407162) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13429788193594314408036) (lf 8707854072781503954958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2214797321) (lf 3342687) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446957) (lf 9150287705672744402968) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 96766150443016) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 130855172161606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52229017165839) (lf 16107044931) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091610) (lf 9371954879332323426328) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123709890977949) (lf 103363488743436) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 6493992592248802672672) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88253503491431971867082756) (lf 131951596797976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 9150449844055423057960) (lf 8523341855) (lf 8523341855)) (node (lf 123710025113761) (lf 8781641047976964751372) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889394241) (lf 8707755012281399296048) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548871) (lf 141304224555201) (lf 8191291226307494019142) (lf 548871)) (node (lf 8412526040113556504708) (lf 13423067166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930162520101) (lf 129751902421006) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 138551351017536) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 9372062987713613070400) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 130852219371546) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080969475564880040) (lf 8412471985918548705304) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122060220711062) (lf 6936714436824497684488) (lf 122060220711062) (lf 122060220711062)) (node (lf 137455329886418) (lf 130857722298476) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 8191210140627843104910) (lf 864777999202385950) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 6051252709085342334988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527069) (lf 9445669802431304302624) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3260681) (lf 8781713137456840015942) (lf 1089541)) (node (lf 22542605918217) (lf 131952670539816) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 1135017068803883052) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 7674584203072756809742) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 96217938911367) (lf 3260743) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 131955757547606) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730831) (lf 9372026971011221946454) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 114360215797796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537051025421) (lf 3219847) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 900815593186639896) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 8191291192222633558024) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 96767358402586) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756967207516209176) (lf 1144019867797536832) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399599773) (lf 9298275991627431346204) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194654) (lf 8707601870102859120652) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 7674638258362913259556) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617368583) (lf 3195163) (lf 122060555403356) (lf 2617368583)) (node (lf 828759099802157192) (lf 139649520484396) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15302557828) (lf 7084387492795500675124) (lf 15302557828) (lf 15302557828)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3490139) (lf 10268893319) (lf 10268893319)) (node (lf 1071961176731410574) (lf 139654889193596) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 132505178595529) (lf 8190984947447971807240) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 114361826410556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121508719763613) (lf 11275427880) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622761) (lf 1080973871933161496) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 5903597691702104670220) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 9445669799132769419290) (lf 8255135803) (lf 8255135803))) (node (node (lf 1008911880453062808) (lf 92369177608216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401632412) (lf 8264916056523206393896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321697) (lf 8707754992490189996044) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841345) (lf 8781641061171104284708) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 140753461313646) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575865442438) (lf 1080973874617516096) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429788193594314358828) (lf 8781650056275731136526) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 87971199107208) (lf 3457381) (lf 87971199107208) (lf 87971199107208)) (node (lf 11216124835161333678124) (lf 6862900447727854010392) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 981902380739747986) (lf 120955406614536) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419117745) (lf 1704016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521357615247) (lf 702645114081869848) (lf 88521357615247) (lf 88521357615247)) (node (lf 137451705696443) (lf 9372080980121890029592) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103322218709) (lf 122055186694156) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 9445471644047699640352) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905424130211) (lf 92369446043676) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 963880282695057448) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 8781650055176219508748) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926084087873) (lf 8707800048277673082928) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506747171700960) (lf 9445669823322025230406) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 131951999451166) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 6862999537914772619308) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603340847750594596) (lf 6493947546356924235790) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1206988891270258692) (lf 3178813) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 15436677222) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1144031966519083094) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 103364830920736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387172460931514421) (lf 9371702677753190219800) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8120967255) (lf 7674638242969750470664) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 6936696432321592819738) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 1144001176099864606) (lf 18144022470681) (lf 18144022470681)) (node (lf 33538661785629) (lf 7896071240443822080028) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 7674566187574735667212) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 8781641058972081029152) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 8781641085360360095824) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 95669054717996) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602263833815416992) (lf 9298113870836938735660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 7674638246268285353998) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837191354310794) (lf 3244363) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7449468943) (lf 125359358771296) (lf 7449468943) (lf 7449468943)) (node (lf 13893165199) (lf 9298276029010826690656) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 129753378816036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521677) (lf 3441021) (lf 51129505521677) (lf 51129505521677)) (node (lf 104465954029718) (lf 8855247886883911794712) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832853203) (lf 8191345235418162102280) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 8781496940485470027802) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910169) (lf 1080987063388209219) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 7822176178857304195102) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 8117360102938608271372) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 8707709969688055742500) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 129757136912476) (lf 11208302727)) (node (lf 1342130966160048162) (lf 13423198254) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027664488512300269574) (lf 8265006135112823734324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 8117504219226196017166) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3277149) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 6641530511643681980440) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329751240) (lf 6493893499862860808200) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926083956785) (lf 129754989428796) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 990895282853224602) (lf 12483387450) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526425) (lf 8486457120597125791768) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 8190993956846249820172) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 8781641055673546145818) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 102264782405656) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7084360464600666636328) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 8191291194421656813580) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 130852890460196) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 125356808634426) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399305) (lf 8265096213702441074752) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639781) (lf 9445795893325266255886) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165808427144) (lf 3457383) (lf 101165808427144) (lf 101165808427144)) (node (lf 132503030849709) (lf 7895918115857467949080) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 130851011411976) (lf 14832804051) (lf 14832804051)) (node (lf 9445818464107209818288) (lf 122060555403356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 122606352326807) (lf 109961364463640) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 140746884644876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768237) (lf 8191147090228696973344) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517413531813) (lf 102265050841116) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 1144024267790204968) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564941984) (lf 140746884644876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002337) (lf 122057602613296) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335429) (lf 9482770504547611443392) (lf 9445723866517553774662) (lf 1335429)) (node (lf 15503532199) (lf 95668786282536) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 7084387488397454164012) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 6493974567954688507918) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 94567463469188) (lf 3350935) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062946280693858444) (lf 17047289982) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 1117024662405972080) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 122056528871456) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8043492070650799079562) (lf 3506547) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103366442524836) (lf 7822194189957278826520) (lf 103366442524836) (lf 103366442524836)) (node (lf 6510256153) (lf 8117414143935113560072) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 8707583863400931000346) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528793625) (lf 1080958477897957420) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 9298023790048298139676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025162911) (lf 8707583855704349605900) (lf 123710025162911) (lf 123710025162911)) (node (lf 9335178535360133824700) (lf 8781650066171335786528) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155205) (lf 3162383) (lf 8781650092559614853200) (lf 1155205)) (node (lf 101716705222821) (lf 13423181868) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369674953) (lf 8855446056262632734764) (lf 15369674953) (lf 15369674953)) (node (lf 127008761233574) (lf 8781442890692871716878) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 14161207443) (lf 3178833) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155279) (lf 138553498501216) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 114361021104176) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223397517) (lf 3408255) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639541) (lf 9371783742546483036184) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 8707863076682223829000) (lf 16846151899) (lf 16846151899)) (node (lf 140754200461496) (lf 108861986488346) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 123705863938201) (lf 1117024658312331376) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 7895981169550786134046) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 7305757406889440149516) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153061709118554302) (lf 8781541981979301953572) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13355835527) (lf 3211553) (lf 9445795936206219739228) (lf 13355835527)) (node (lf 3288703013) (lf 126455514972206) (lf 3288703013) (lf 3288703013)) (node (lf 127008023060679) (lf 9298239976024551850036) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 8781587005880947834894) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 7895909108658213191704) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 8781289765007005958152) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107217) (lf 120959567364166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 14362435670) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9150548914451132366872) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 84671790792716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250171) (lf 8781650062872800903194) (lf 16846250171) (lf 16846250171))) (node (node (lf 124255955353763) (lf 117657945423896) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228341791) (lf 8264979106917989695528) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212113) (lf 9445669791436188024844) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889590881) (lf 7674737344151785357360) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 900803497552822404) (lf 3178801) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 138550948364346) (lf 33538124849165) (lf 33538124849165)) (node (lf 745539) (lf 9150593972437638709312) (lf 745539) (lf 745539)) (node (lf 132507057823917) (lf 96767358402586) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 9150296712871999160344) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839151175) (lf 7305604282303086018568) (lf 5839151175) (lf 5839151175)) (node (lf 1007715) (lf 140752253354076) (lf 1007715) (lf 1007715))) (node (node (lf 87421577519247) (lf 1134990678310223896) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311931) (lf 6862963500321660567580) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 7305604284502109274124) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180221) (lf 8191201133424225517600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905424130181) (lf 123155772080156) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356260913) (lf 9150539916047970631720) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023779) (lf 90169483231246) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 8117459208518689669180) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 548869) (lf 141304224751841) (lf 129754989428796) (lf 548869)) (node (lf 8412526040113757855906) (lf 138548935098396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567457) (lf 9150593959243499175976) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 120955809267726) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3359031) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 123158187999296) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 9298239982621621616704) (lf 1925327) (lf 1925327)) (node (lf 1135039063399415980) (lf 122056126218266) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10404369013426366930962) (lf 3285391) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8855301943827497320616) (lf 7822176175558769311768) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122060220809414) (lf 8707556831907562078216) (lf 122060220809414) (lf 122060220809414)) (node (lf 2056419) (lf 1933420) (lf 2056419) (lf 2056419))) (node (node (lf 7010483411371519295630) (lf 963856091493089308) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 8855211860285916020764) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 8707556834106585333772) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653533) (lf 8117504229121800667168) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3178761) (lf 129755660517446) (lf 1335435)) (node (lf 15503515783) (lf 116559507521576) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 954873083708735532) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547813) (lf 8707583856803861233678) (lf 16443547813) (lf 16443547813))) (node (node (lf 1216014783430647814) (lf 3162439) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (node (lf 7449731087) (lf 9150593983432754987092) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735759) (lf 96768029491236) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143888236557) (lf 3449251) (lf 18143888236557) (lf 18143888236557)) (node (lf 1396149973103722518) (lf 9150359763266782461976) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1794139) (lf 8707754990291166740488) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 7305703371390492999706) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164884652056) (lf 1080969473014235200) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472891) (lf 9371954881531346681884) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 7674584201973245181964) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093889002893577273406) (lf 9445795903220870905888) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 2617319431) (lf 3326223) (lf 8781713142954398154832) (lf 2617319431)) (node (lf 792726454291169416) (lf 131952938975276) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14228717700) (lf 8265105211006091182126) (lf 14228717700) (lf 14228717700)) (node (lf 8255283307) (lf 7674737325460087685134) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838725143) (lf 3342673) (lf 5838725143) (lf 5838725143)) (node (lf 855780697969049742) (lf 139654083887216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 7305541231908302716936) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946225) (lf 130853695766576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121508719730843) (lf 10470121500) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 9371810764144247308312) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 8781713103371979554824) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 114359544709146) (lf 8389615707) (lf 8389615707))) (node (node (lf 8265006124671624773784) (lf 1144052853146370172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7084401006900703232156) (lf 9371729702649489375262) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332689952801) (lf 8117459182130410602508) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 8781587017975575740452) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 9445804944504986124382) (lf 9740061028098481635332)) (node (lf 3020201997) (lf 102266661453876) (lf 3020201997) (lf 3020201997)) (node (lf 963883583378350214) (lf 9150539925943575281722) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13429734148749317144620) (lf 8781641049076476379150) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446953) (lf 9297861658262689251352) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 103363220307976) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 140750776959046) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 52228882915343) (lf 16644137080) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 9150611964845915668504) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766869) (lf 108861046964236) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 8117306070738196004896) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274378863047984037892) (lf 136349643374616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9298023796645367906344) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 9445723834631716569100) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926621089889) (lf 8117504237917893689392) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 286739) (lf 141303956250817) (lf 114362497499206) (lf 286739)) (node (lf 8412526040113757855876) (lf 116558836432926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 9372026945722454507560) (lf 106115691421857) (lf 106115691421857)) (node (lf 64328745918501) (lf 130851414065166) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 147336437276676) (lf 3359035) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304007577741) (lf 139650862661696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 1008923977697722454) (lf 1925259) (lf 1925259)) (node (lf 69826572574827) (lf 140747824168986) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564863656) (lf 8486258962213521129496) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510272597) (lf 8117306057544056471560) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 140753327095916) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843072142) (lf 109961767116830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 6493974566855176880140) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527037) (lf 8191345248612301635616) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3326217) (lf 8191345275000580702288) (lf 872488965)) (node (lf 26940786663433) (lf 136350717116456) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545760) (lf 7896161321232462676012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1612349146651181094) (lf 8707601871202370748430) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 783713206178758790) (lf 3342663) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154436111) (lf 136353804124246) (lf 3154436111) (lf 3154436111)) (node (lf 14027448463) (lf 9150666047623862812768) (lf 14027448463) (lf 14027448463)) (node (lf 140203773485231) (lf 120957285662756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069837) (lf 3375485) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 7822203197156533583896) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 114358336749576) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8707655920994969059354) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357631641) (lf 123158725222496) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 9372062967922403770396) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161129118) (lf 8781388846397831544844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985919) (lf 8117360116132747804708) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4764852231) (lf 3277083) (lf 8707863122861712195676) (lf 4764852231)) (node (lf 3959808045) (lf 98967723868206) (lf 3959808045) (lf 3959808045)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8707754993589701623822) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3178845) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 5829873772398985314328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 76974940848136) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186193) (lf 120958896275516) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121508719730829) (lf 11543863340) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622745) (lf 1117002668952191000) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 7305550241306580729868) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 8191345245313766752282) (lf 17114833147) (lf 17114833147))) (node (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 8855211866882985787432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 8781541968785162420236) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808625) (lf 122056797306916) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1188972293469052934) (lf 3195179) (lf 9445804952201567518828) (lf 1188972293469052934)) (node (lf 7315234829) (lf 105565599039546) (lf 7315234829) (lf 7315234829)) (node (lf 14027399367) (lf 1117002671636545600) (lf 14027399367) (lf 14027399367)) (node (lf 132507057873125) (lf 129751902421006) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 101165808427158) (lf 3359079) (lf 101165808427158) (lf 101165808427158)) (node (lf 11216124835161333661736) (lf 7084261376612771282968) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1744981) (lf 122054918258696) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 129756331606096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 105014166282395) (lf 711652313336627224) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004373065261210) (lf 6346391615862070296604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123709890928797) (lf 1146892) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 6936768493214165762080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517413499043) (lf 94568469331996) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 1008916278968844328) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 9445732841830971326476) (lf 141302345375905) (lf 141302345375905)) (node (lf 116061638510497148122693696) (lf 8191345257408394657840) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 8191345269503022563398) (lf 1106053)) (node (lf 11342766243) (lf 136350046027806) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603345245797105700) (lf 7674539167076483022862) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 95118293049477) (lf 3195197) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884109) (lf 16107765872) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376005711) (lf 1117015866312949856) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834702) (lf 108862389141536) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387172460663054372) (lf 6641602569237720039448) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 6510272537) (lf 8117360100739585015816) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 8117288053041151606810) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749213) (lf 864785695783780396) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810925) (lf 8265006121918684200988) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 8117288045344570212364) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 9445723845626832846880) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 9445723872015111913552) (lf 11074084997)) (node (lf 97318121824421) (lf 98967589650476) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8117360104038119899150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574514024582) (lf 3260747) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 126458870415456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 9372063005305799114848) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 130852890460196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51131384602653) (lf 3539325) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 9297969744653746339864) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 120955406614536) (lf 16846135515) (lf 16846135515)) (node (lf 1693423836756607032) (lf 7674737332057157451802) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 123705863954585) (lf 1117015862219309152) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 8264898036627138740254) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338141) (lf 8191147079233580695564) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824415) (lf 8117459195324550135844) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 130856648556636) (lf 13355786375)) (node (lf 1342130966965370924) (lf 117659421818926) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12027736546106338197510) (lf 8855301945472603127860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946594) (lf 8191291195521168441358) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429708439) (lf 3293533) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622125) (lf 6862891440528599253016) (lf 35737416622125) (lf 35737416622125)) (node (lf 131955422773448) (lf 6936615357632695353352) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577380161132323242032) (lf 130854501072956) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 8117414157133615939724) (lf 12886040640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 9150539907251877609496) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 78074720927756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 9445723842328297963546) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 8855247895680004816936) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 114358605185036) (lf 6510223393) (lf 6510223393)) (node (lf 70927023743041) (lf 8117414165925346115632) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 126456320278586) (lf 33538393350157) (lf 33538393350157)) (node (lf 114362699792520) (lf 8265105220901695832128) (lf 114362699792520) (lf 114362699792520)) (node (lf 130307900350637) (lf 9445804900524521013262) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 8264852997332330070040) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 140746616209416) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731607728) (lf 1802332) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 105014166282383) (lf 1008889888743620632) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 6346436651858344083484) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 5903651734897633214476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768221) (lf 96767761055776) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 95119098552453) (lf 105563585773596) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 7896161319033439420456) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564843680) (lf 8781713105571002810380) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002305) (lf 8707863098672456384560) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 9482761497348356702400) (lf 122059079008326) (lf 1138823)) (node (lf 11745419427) (lf 98967321215016) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 9297996777246626889772) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789605) (lf 6936696425724523053070) (lf 15369789605) (lf 15369789605))) (node (node (lf 94568470126730) (lf 3375425) (lf 94568470126730) (lf 94568470126730)) (node (lf 1062952877965025420) (lf 117661971955796) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 1144046260170244208) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 1310752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8043618172539944263818) (lf 3539315) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098981675520925860) (lf 7895981166252251250712) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120868889) (lf 103363220307976) (lf 8120868889) (lf 8120868889)) (node (lf 16980582645) (lf 7305649328194964455450) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293663) (lf 963865987097739310) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899516968988) (lf 8265105201110486532124) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 8781370831999322030092) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 129753110380576) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1351813) (lf 3211535) (lf 9445732879214366670928) (lf 1351813)) (node (lf 97318121808009) (lf 116559775957036) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295834757) (lf 9150593961442522431532) (lf 14295834757) (lf 14295834757)) (node (lf 130857387475110) (lf 7305757407988951777294) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 139653010145376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756686) (lf 9372081028500401651824) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372022478413690945710) (lf 120958090969136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103914654638235) (lf 3441023) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543145) (lf 7896071238244798824472) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 9445732839631948070920) (lf 14967070875) (lf 14967070875)) (node (lf 140754200461496) (lf 8707755000186771390490) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 123708011454621) (lf 1135039056821846128) (lf 123708011454621) (lf 123708011454621)) (node (lf 103915996946589) (lf 8264916051025648255006) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510338129) (lf 8117414146134136815628) (lf 6510338129) (lf 6510338129)) (node (lf 1153061709118423230) (lf 9445624768634053771300) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355901063) (lf 3277089) (lf 129757271130206) (lf 13355901063)) (node (lf 4094042157) (lf 131953073193006) (lf 4094042157) (lf 4094042157)) (node (lf 118210990497927) (lf 8265006138411358617658) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722662957) (lf 9445669792535699652622) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 18143619768329) (lf 3244383) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 8412417942723020161048) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 84671522357256) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107185) (lf 122059079008326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18144022454287) (lf 15033524320) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 9371909843336049639448) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 87970325725196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 129752707727386) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 8855274917277769089064) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 8191345237617185357836) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 8117459201921619902512) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 900812293645844612) (lf 3211569) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 139650460008506) (lf 59927477723173) (lf 59927477723173)) (node (lf 876611) (lf 9298167925027583557696) (lf 876611) (lf 876611)) (node (lf 139104396091565) (lf 103364428267546) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030833321) (lf 9371657641756916432920) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376054855) (lf 7674539163777948139528) (lf 6376054855) (lf 6376054855)) (node (lf 1666398940121808978) (lf 1818718) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 105014032031887) (lf 711654512359882780) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 7084324429206577840156) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 103364830920736) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413499013) (lf 125354795368476) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 8265105207707556298792) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772459235) (lf 96766553096206) (lf 15772459235) (lf 15772459235)) (node (lf 141304358904033) (lf 108864268189756) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p38483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460e28c895ca2a3460c4a54e1581120fa48a843a383420e8c4ab493d8116021c8c48d79127304d479443a39022204c40187c52306064c0458087129625ac4b189671c2a38e41f287450e22177c3d38939127a24ec499892f11220e8c0ab9133128e25541c4866181f20d921d1c3750ee61dc4330894f07720e8c4a3895502560d928c1c1a10326022c04481890b3a460c4ae895707d620440c38967019614644a25183832606841a08956a2f3022c044889f865a0ca40c34341811602248bc41a18326068476487cd0682453c4b54341a30e252a0d0c7c5230e460c0c9808b010e02244a5914f031215fc4b58745231a0f643d38945127206841a0893b128e227c0ab83750815463604581930112462e0658187065203ba8c4c127025636d28c3d18307f6064c045808702ba054c0cb518589a225628c1d183230a177c764819b0fbe437c4b35185a3063cae4a58e398116022470a8f2b02be38e270ac08b011205840b28e14a307064c0458089229e06242ef8ec90f9a25aa8c0c35b0e7945fe2978167020545f61988432a2f706fc218517987d610cc1968186a2ef14844a2517581ae45ce270850aa2e30fd41638333030d45be45589211081450604491409147228c4528936a2db064c04580270032007c244808922d606242d383f9030e2d744af81a3128945ae4a5819f12bd066e4a5819b128945a649d888e92df067c4b751678336068c4c8497d9372068c4be516587ea0b1a8b1c571032f251c0cb894a9a9b022c04480871b3235dc0b38d4ca2c3255c4b387d312d5457e1ad90a8a287086417b82c6a2771c9c33d8794a1d31c243cc50a187ee1ae24ddc727227526de4dd89b690d308d419390a110d1215e19390e910ad26ee8a189baa2bb04e4769514d87e645328adc9570fd2258a8acc74f0f75065e0cb8956937f022c04389bf22b235b40938e86a2b3022c044816502c237e2892c571037e44928abc3b706961cac19051258116021c8925155883a1e6a4dfc08b011237ec74e81671cf1269e4df87df0fb6269a4dfc9bf0fd226aa435c91310d5454e3ed8968a2a310cc19582c6a29f022c044859f03114536045875b06e5452e0438301053e021c0138019060219f41058298a29319fc3cd49bb935a1fac4dd4925924e24928a3c7270f3145160ce898ca2871f443e989a4a2831aa41655133811644ca89fc74f0f2d44f61a58320a27719ec3cb512da25a248a0c6c0cb07f2061a0c4c1890662063289cc1a7106644de496885ca26b39fc0978ece9e330d8c78c51218e561e6288fd11f2241446e7a8911b1bc144ce1f3836a91eb244c47a49158e4a0d4439e4825904a245437f51318bfa18f2897c8a1225b24cc441512b8eb61efa443c825110e0c9a477c93b11dd44a611286a50c7d24464898910a24f04d473c5125877a055a891c72f0645448673c81351ab9447e88e8d5f025635aa88ec12f2237049c74d507f84ce09a46dd49c5938627143e689a89f631d6c83f4da39f6209bc6d1511984de192433442cd8e9e1ef2165c2cb065e0b3288bcb270a362c72114c1d704512f5629c811c8f3f05bc0b583348f371e7c380879a96f32de45ea838117b144563aa8370a227033c888c4e10a11443e3908b60a21b1c9c3ce910b8e0e18a2884c7290f39441e19390a1113d441611086050c7510d638080f58e1213e2076c0f5065a03b2218c435065210c25f2cbe917c21f445f2510386b644063918740a1ff320465987e9196d43f6194832f049132ee6428cbb0f9a32f287dc14b007a026a87cc80321ef0fb43df50f586b2092a879c03b219d43c6079817b0669104e212841306690276043829500760272877c353049643b6197842ca1d70d5c3a14879807a112215bc2b7064e21e4874c9271115439e043803d013943961ad8742936f27144db87d91351438e1a9835903954386143809c90f70f8c3d482b71282244c43d424d843a18fa123c247065609325b0c35b0e812d7606580c90b562d5e246802a96a72d4c5ab8b5d0a1e2d8286fc35d0e85300e1ae874097fb437c6018c070a1e2ff286fd0df17fe14445fc50df8a2a146c5fb4b5396a22d6c2888b5296a3145428d8b50a1bb022405950db844a43662fe863aa1af1c8439d50d5806609cc04890d385d620cc496887ea1a3022405880b300fe01f406b83f506b24202867c08701394336495886ca19704942bd50c9869610ba863c837218b241c46a50c389c61c32860c7270e19208e4118874a17f193424850bd8dd61362433c8e310cd42ee29d870ca1731b74326868490df24b443750b7855a029a85ac0a72113422443750b3895e135a858c53f092121960198865012142be11890ad809201aa855c64b05560952854c71f0e7d429e1ac8244914f24ac45350a58d8e199a851c6490ccd428649d8886a13f08fc03f509d90da24ac418509b809e029a84cc6dd212f12b426b508387f21d3c8415095814e424e23d8254a12320c4847c92b107942360738334a11724ac4255089925a20fa843c8fd11c620e2432c1e7106a24844325085895e02ca841c59f0fea1efa840c21d066941fe1f98372a0fb0fcc3ad836ea0f712ec05b41fd83da07f4015507986b2033c285907501e212c402b807908d141de10e863aa0eb033c284507380be11b2838c33706ee102a0fbc5fb0c5d07ae0f581f70055) (ReplayFast.packedGroup 6 0x22628e0c363073946fe44e883aa37b126c70151bb892e3b7a8dcc90710bd46de43f82eca36b21b4495887ca25744ac47b51b3925a23428d8c01700460c428d7c22b00f546b62f387b10b5e16b429d80b12357016428551a991e6249c49f51a78b5a469629d850aa3470d8c53e51a1811245b400b80b0a33f22fc8cec5d70991466e47d90c50ab54666898844ca32f0d8c12b51938a661ec48c951958a66464e2ef85aea323176c264518f8e521e5a8c1c0872305463609b855aa31302248c15187805e453a188c39f06220a7c10251858baa13228c1c051016145e60998092a2ef20ec44e88c7099145c62b88a8ca2db02248b5c14b0135459e34f86f4a2c700bc048515b89920bbc8a8ce391189453e23d8fd6a29b05340e651458622082a8a1c02f00d5213e483884e90af1b8c35d40c5820a041c062885702d14506049912f906244ae495884b06c60412892c7b10b5d3f6602b847108d13f5e7b280909f1f0a141824f798ede0a0c09c8f758cd2421c0494f73937a235a7b7c415084e0cd27b2d0870cd13cae2e485d71f1d3c962e48dde9e27207c35488189c73238c4404e3182f216aa70ec8c711b2130423c85589c2b385470e85bf0b92414a70ece15206e16dc81f4e158b8217542e5902e842f420419a846908d6085c24484b1005613a42844b5d80fe01f41ac80ee938f05cc0bb8334938b00e422449c38ba213224dec8e311f926e601f844a8b630d6407945ad8b6212142d646a7890e122c2d5469f8d4e1a7c24849ad81a614224d5c3f3225526a61d787550f2d269e1ad824a934b0d3c19049958cfa080414d4993811606624c8c6e109b126360a684f8931727144c589ab0f8e26b24c5c7d30fbe271a4bec9a71352270c3f189bc90cb0744432497380d220f641e896b9256209a49ecd8f025e3dca49dc32d0652064245dc5e10af1223e0218855812220cc496882900d120ae45d84828e7f0244127c4c1034320ec44e88c683330fc41b54187830e022c0d08ec912d2093c0df81b90332251c4a583750832103c415854710aa25548a6837312d61c043e3873f12cd21560c6874907ba03e41b2813b911e24ec42a813a9057251c0458ebf0aaa256c415895501f239f2415c08b086a0dca127c96903423b24246895f049e1f2c3f0835712d6258c8a683ed228225542168951232a15e44a385531d7d1ffe41a806b0ffb2484415424f92ce1f744af41a1830e1084899848f010e25a44aa81990ffe06c44a587fd07060e1c4a9894f05320a7c1008683101e259c12781a08ffb252c2108199091a022c24480891e4a38c4127816712ce3f643fe85ae8fff257c4b4848d0af2251c2a983891fad093e210819912be44cc4aa80f9128e06ec8bb41a181163cb20ccd13312aa022c0df81b9128e252c1c480f91e49061e24784890112061c0d0824f1026066416583e906830b1c11286b4833306340448e1d091e122435d8198849f06340458f131d920d042188e15049e10cc1f3894b12a2255407c9196849f061c0d08357231225a20d0d14d07da453c127894a830f06340448e1d01163c4c0d081671eea061c8a683ed049f06340458f13010e363c0138019011225541b180f91ede251c1dc83b5129e093c13389511eca450c10241a1831a022470e808b129606241a087ff030e1ec40ccc951056a3de20c6c1a112d206640c68193077a25cc2184199833206340c9897d127a25ce4b9818d03261fdc0c38f2a92fb25cc0d0848d22d6262a4b9c1a112d206640c68193101a24f61a0894a833306340c98e3912e6251c0cc8195127a257c4a285df06aa463a4b9ce39031a06844b98193030e25a41de87f7086125ce0c681a1224a25a20c3c48d091216bc0c385a8834720fc0cfc92d11f106360c6819f12e6064c0458089091a062424485a901ae45e44af8957034603bc4a24973834225a44b9819f0116064c04481890b3a45e40c6897d1d92201c4c0c967230625124bec7c5215245824b9d18d033d1ffe045808922e1067e0c681a10326022c04387ff12e625f44d5819f131925f676481a112d61f4c0cd896712ee25a24b9c7ff1d92063424684890b5e38e44c8898d0fb226523ffc18d091a12244b981930116021c79581970bbe054a18ad12f062906368a881a103262d748a7818d12d21fd48a2418d83262d748a781a1031a1fd42f18e39132506360d089691d9225dc0c6915b12cd067e71c91450bba24f40a98980831b06840c9808b011226943f987ff135626e40cf897d031a264a8a8cb5d0326453c0cd8956934b064c4d2914f034225a48c291458326458c2fc49a59d9217648b689a492ef0d7485449738b5e3caa0c3c08b01120fac06b818692df25bc4d2916712ed25be8a2896f12e545160d1914496bb45b44ab495d87da200421941a18342257c8a88b5d12ba25125aecf2b22a206840c98b5c9e57064c045808903123caa4aec0890326022c0ce894b07d6061c06b851712b92d761aa8b5d01dd45ae2bc893c96bb009c00c801f0912033c5ae51518342064c4af895722d6068c8bc89450747032c07741a1874606844ab43a3a2a20e8c0c9918708660f9c8c891931c2a10c44a88955232f251c8cac3b9049e253a8c9c195128946461d18193230e463e219833101dd46264b387c712d5461e1d18ec906ae0d548a88e3912ce25143e3896b0b36)) (q (ReplayFast.packedGroup 6 0x125424985e10a66464c8248ddd230e220e3b1920e8fdf1384386471da33619a237ac4951d9906967708495034a3b32228c9170dfd0696770849d092a3bac77081a5246d0e7e083800f04b10c5e23d82a505da21fc4378256834b1fbc2288ee1094212544a18e050dea12540c081a5025204dc7a141a58dea06040ae840304f2125423d8479184619a447c88fb125a241c42e887f113223541ce8b9b0aba100c1cf871d073a125424982ed05de069415291cb062e470467f431786720f6c10880df04620c5c4418933111322241934c238ede40c237ac40304f2127c2508495092611ec23c8c791846395472e876f0cd223ec483889911aa0e742ad85b50ba6397c3d885af0a7e1bd263cc1371dd1308e2018279010e127c24a847b184614fc6418c790cd223e447d892d120e21fc44c839d06c2048c010921b20f5320e2018279092611ec81a876f0cd223e447d892d120e21fc44c82ed073a0a941b080b70042048a611c40304f2125423d8c2318f31dbc5ca4c238cd223ec483889924652e6e1b18f429733008c1044b95892a40c25b7c0230409250e9188ee08fdf1144770849d092a11ec3f788fda05e37547bc903a8fdf114477084a1092a11ec3f78d511caa3de472d47ef9dc2125422887ef0806124c8f88ee1092a11443f7847b04f2250c0ae818116de1dbc33488fd11c620e48ff4b6f9ba644bc7a149439dc2125422887ef04f22e5420182d3053e250c5b784310f3630943b4876f206d2dbe0ad8b7f10262e1a42cc8e710b1250e1698495093e1fbc4a1849323f20a7c1628279172a100c5b781570a7e44948db4b95826604dc6e94b6f96fe2dbc5c2842b033a0d54569494388f640d47bc8dda8fdf11ec7c58f871ef23652228d0131c4217dc77092371dc2128424a84511c091bd61b18e1688a33b848098c231c4248c42da849508a21bd40c092348deb049413c84030a66021c7708495092611ec77987690cd223e449689430fde1e842d9923517aa02fc05d850a88a33b848098c231c420b4c2189231080614cc043849f092a124c37a8d7f0b3a31e45cd8b950922114434e8b9898f3021c24a84930ae23bcc3b48c8718f21244228869d190535fe201853305a610c404391831afe2e6c24891670d4219542d980b700b2142c38284e10f2e15ea6bfc40301da35fc69980e513ad388677090130bbe48b2611c5b5094212541698f890bbe10c46118d511cb6388472f8133080627dc6bfc76922e1308e2da849509263a642018c231bb209dc099923922f1308e24a849f0b6a3e242ef8e99080614cc169849308f609e4611815d03023d343b4866911f223f449688e310ba20e48bc91f7025235fa611c43123f2308c0998d689847022437a829f23ca308a37ad04b0dea1da45cd8571190d3e26250849d092a124c6ea903b1cae3e2413d8133080648bc91cc8391066238c496888110ba0bb40d4903f854a05748fc50139dc2128424a90131c0a48b481f9237892a3bba81fd03f092611ec13c9231080648e433488f911f624b4483887f113248ec0c08495246d48f624f84951de148ee90d8087016948e624a87691de540fe250849508f640fc91c8d511cb6388472f827b0ed23d948bc503f893a125423d8dd5207e40ec13d87691eca48ba91cc495092614cc74c8403236e47c66ec827722f220e4471888105da0a948fc815d030244bc7a451b78806125423d8279236e05740c08f4d0ed219a447d88fd120e238c44c883922f235fc09491c09e9b37748978f4ca36f09e420182d3093e1254249847b23f216bc15291f10ed219a447c892d236d47c621891f12095404e770849520263bba897c12908f209dc8979178a0273b8425084952026381424e84951dd611ec13c866911f6241c44c849f092a124c9188ef12326060491bd235080648ca91ac1291d0548ce1ce83631d0548c624a8e98a45f127424a8dd522f23e228ffd1791ad1404e770849f0942127424a84930ec6404c3b18ee123fe48b624e84951dd547fe24f8495092647fc77850139cae39742999012a457241c416522981962d72913c0e500dd48960b085c3244703940d352218ab2487e8d988bea43b23e449688bea4370a9417651ffa326060c8ff521986aa01c6215833101e101be038800100dd485e198842aa42b1da4773520fa41e15d2909c4f709ea47f2908c837237206b2907c4f7241b13d4900520b903620541ab842aa41316a406b850aa40f086416451ab811216ac05884e1235545b6043814b22d94816425892b10b5472e02890dca2db472c8b648bb8a6622ea901c8c710c322744305201a3fa12428ffc5330bbe1ec42ba91730b5147f632a86530e1947ee0bc91eca3f3022405a51f7880606a28fac01700460a7c1045013a3261ec42ba91750b5140368f99013094640328f9c499092e408a8f8c6a9053e308a89fc533232644fc2d751ef8bd613528f6c5e7224947ae3dc85aea3d300dc07482410109479e23a84d4a3cb1a8424851e385a60b2c1548a34a3c31ec435d51df8e3e1e728eec75506d9476e01a809aa3b304f404d51d3a32e474c3344897925a225a4b5c06d12d621b28ebc355085547562dd855aa32f11ec8cb51d3a19a23da8e8c5ef1321473e2f784d8a25744ac33451cd854a0fec17651cb813e00ec14d51c987de471e3ae836ca38b178c26c51c3920e) (q (ReplayFast.packedGroup 6 0x125426140b5897602d2490c4ad23a11ea625d87a887ff12dc1ff491f896e47b248ec4bb23f5246e25b91ea9233097483f4913810e4382483c52116a1116621b845888a710dc2294457886e115a22ac43708a924061e9907091cf22d45cd48998972226245ac49523e5229625b91928173229405c4893914a224a44ec92711692086493882090ef227443b4853913a214a423c89d108d2236496888c802b24b400a4863925a218a298c8e70a6123b648988ec88a324cc22848eb926624c246dc93311d5224649988909197241c46548c992422322455c921115521264958848919b24ac48048b99256236a37fc91f0dfd22de48e86fe916b246437f48b392361bfa298c8cd0a61120e45b8482916322d4241488d9166120a445c8b9090521264588482864f2234193482191160c9a05cc849017100564108014a137022c0448188a10b04f404d507b8942426a825c80f21d526b627489ac97ab022c5ea411f8116047a08dc08b0235048604581208247022c09140af811202ba824c08920f502de04480b6823b022c08e409f810e027a04cc087013102c604480b0a06b0224842409b810e026a059c4bb016540be2579188a02713bc2bb49058d36164448288e1920e2382806c03f09ee3e26313844c9f0f12cc2484c118a6e30427bdc4ff09061154459892d11513dd624285769e9b0ae41144f45811205b45ea81c9004202ec2088423015e242615c833491c7238c4844f3188ee112278bc7a30d3538c625c85330bc238c272fc4bb05821ae272ec4231bbb014c6ee4e2188220afc1864ddd80aa0cd26edc08722d53756321869a9b4f450c0348d95868a21a26bfc4b70a6617842d54d7b810e052c8ed4d778a2601a241dc02f107520be44e882e9a67021c87d483b811e021641d889d118e130a041c083002e0212698c7270f2d34b62f484d89a5711e467fc76f0ab533260249142990703942e681ac841f012437a4207841e007410340b38112016c16180b298f3138c2a24c2382fa0cd2608c5350e192e6e806849d093e40f25cac6d3204d29fe411885094ef206c8ef881c909b24b4426485fa456217a468d13711a129d614f820e9133022429f8181113126564ca8d911af604ac6df4995932a049c09a8f30932b3dec0978f14928720a4419c92d1065245e0fc824691fb039407689e491f3102476c48f3807e112246ac5330aed226e28e855c9133047401080b09107220c6ef81311b05220e09681391e9d22063ac87be90eb1dbc334486d982230243e88c128f531ecc16286ba816b022405a436f87e20dba38ec833125a20a437ac0e500d1174e2e98133025204dc6c045d38ba604e40988d768ba7365c0968f16892711ec23c876f0e390ffe2f1899087fb2a3c54387d115150c5e2e9855a816b479405a431188060bb2062cee10dea3b842508495018a38120d2c405073903160d28ee1093a125416980c5062e0c440bc816d1e8a45b4098902e862f06940628ee1093a1254169847b08f20c440ae817902da40ec7a2916d04be40bc3b7912a8623069406280891dc2127424a8493234202c405a8017054a476412f831708f640ec81783111e890c5e7708495034a031424f83ff07fa3b8424a825f011203140d284930162005c8ec80b5054a468423d82ed10fe24b447c83170f5219a218bc25f062e0d8c7a447a98ed21dbc3d4903687fb022406281a5092602c400b91d9016a0b14770849504be127c24e840507fa21d23d4c08923590ff61fe840506d60a94169847b0f5221b43344875811202c402c90490bce1ec48d391fa90db23dc495886d232e3d1a3d4c37d071e28e453c8a6705361aa435281f5132a29fc53b8a2114ea1ea410991a903ed212e49388f287ff022424980b1002e476405a82a5234211ec82390351e9609e4188c76f23a503160d28ee1093a1254062815d02f205b47a2825f1baa04b423c9140818b3b8491e849d092a124c8c480c507fe0c4467543ff9ad204e477443119dd63bbc24991931de6097c3b48942845f07240e283550859031624991891dc2125491e825f093a11ec0628cc91a5a34c41178f791a5508be249918908f6464c69987691ee903160628ee1092a069412f849d045e0c448178dd520761dbc8c343119dc20694062822f092a097c04482d309260ffc6ec80931072238c440889b05da0bbc152822b046202dc7e280170046245c18843ff9dc20694062822f092a48f412f808905a6124c23d83ff092a097c249847b08f21da43b78dd3206e024c8fd8839106214fc471892b1e862e6c43a884b073d08be24a849d2072125491e825f01120b4c24985e10a6608bc6ec80931072238c440889b05da0bbc152822b046202dc7e280170046220c188422f892a097c04482d3092611ec11783ffa30e19a447c88fb125a241c43f889905da0bbc152822b046202dc8d88da6845f02242498882818b124c0d291891dc2125491e825f011211ec46a80c5199234ac7bc8d30818b3b840d28089247a125412f84932312235424e847b11fa3b840d28089247a125412f8493231223541fe83ff080a064c250849d08f2245c5ca8dd9209200bc8fd80930a7e20c44198f49125624b41b1884b1052031411790ac972b3b8424a8943a30e375a48bc495172a1dbc82048d5880a127424a849311aa34b48c98d3291ab127424a8eeb080a) (ReplayFast.packedGroup 6 0x98c250913ea743193435d539f908e20aa9cec4ef0a4549d693a8106a73711dc43c5399806248d29cbc4ff0b1d0f6e1ed82b6a72b08ac18452cf893e4b3a9c9c9092723060c058538f8bfa1c329c6c53d0a764d629c5c6012713087c0ee5387809e128405248b1915622c29c2c84726154d3e072934ea70719244465381a3060fd48e5537f897206148c1537d896648029bdc2ad01514de6324826304a94dde3248254a6070484981811c925b12d402b8469125a119a85bc4a7216d4dd60a2809aa6e70cf439b5371856a41ea9b7c33305914cd699a8bd4a6db15e42bb87290ea21c329b5c75b07e61ef29b4c4b90302460a9b3c28f219d4d9646588aca20f441c20553638c0e07729b0c4e109f14d7e42f81a6a6bb10d432b535b8a8615049ac51c7810e060429f80b123f2124401082bd238e048a9acc61b0c421c329abd26f2616211c46c53559142422483d5229a45201f29a9c50f08a94d460af9192a69f010c98a4605844218140ee534d81ae1432852c64321494d2e3938628a693128c424534780121152484c0b1121243729a2c3ef06d94d0e0e790aaa35301448d453418a26069a99fc183030a0cd2484c3f512114cf601b8051213d4cee274850aa4df16f49375339854a437299bd32f041d48d61078049093a13fc91a533582fe4cce24891c702414cc62998574a65f20a441991a0a65b0d9444986fea6570ca40c5532982c214bc08153278c960952992c05900b60cd2991c03f0a8615048f5844c984705fc61153218512081a98fd2e509214816296815f020648140d3471d80861c72925c52d02be492c081531d8046082a98dd1fd2481250e4a1820ea6334224054531782ba029298ac1650b864c2c989c1a72372210a988c827211e4c2a987c06106694c2e252930aa61b03b44e4530b82ca0292984c04f0942057c0939091814a424404753078c9a49060459240a60b15ec090930387e24772980c62524ed4bfe1a780f2a5fb03948d552fb8b76155a84ac2a903a2425297cc03501354bde14a803b01314bd63268f86a5e70a3c04f52f184e60242977c72506414bb61a98244925712940b380a8842f085c49552eb82f212e48c452e9897602cc4e39188a5cf17b42bc519b8976466a972c65125c7193c38652e18e5e0c9296fc2050412188c19052dd8dd21e1c34352db88ae0a9431586b8a5b3099c45048d39156234a96bc4ff08a9228632581d111414b56130864b22c646fc41552d384c2458a968cc110e1a194424852cf8c962232966c88d11b94b2e34286890f0e1bda964c70b0a114b1e252916ca58b48b4033c83d00cd4a9e25292a6a58700a410452c18c4a23ca95fc27304624aa466452bd86a20c8295dc45722de41ea95cc27304624ade8b1894322854ad60b680b68ceb186c310843d182215ec33a8490a567150438652b192860242957c78d18221242956c3ef23b94aae4a1808ea4ef19341449276a553250c8b152a782ce0292952c831211e4a0a951c4bb23054a8627f8a90a4ab00e492a529fa1c201ea94ec7810e194a6e3c386829b4f20e44188823211e369a94cc4710c4a271294bd09d2155085e36f84b30c9a015c01c847124aa111c03f846701d2039c88982170f720afc35d492b80ae00e42389255138a111c03f861b047618ec4955295a50620fc4198092a5270d34948c73106414a3e14790e6a51b20c404a528b807e18942265289903e2074943c74f0f854a161f9875b0f854a0e154907aa503129c15a916ca4ff121c342527da13a095293dc0b100b20cd293cc64d24ef1b7c342522d894e48b293ac84f090549ce10392718e622692937c5290ab14236074908ca4db141406d52438a52490a935d1bf011d49a6418808e925724ac23552678b1e499647088aca4c718843448729089949863948798a4bf229c413525d8d1215cc226525b8e4613e292cc03b050e026292bc4e501814956238805700f9494e4118254a4a31ec42d4436f8ebe0dba927c0d101aa00aa926d08f0149492e4278843014949263b386d10cd9491e0e88254a48b1d6438652438b6e1562920c4b7216148fe223923d8e5a18a291dc48b123d48e63b386d10cd148de1549237107e029a91bc86f0c920aa4446801304a948d641388a708a944fe15490b5227d48ce12a923190ee20aa917c03d013548b602190b6a4571f0c40b521b8852072a450c2b504a9224644888a088b31afc2d6862b09f611628ffc4b500ba0a9405b51fb83ae00aa8f9c4290dc60c328f8c66923db12042ad51eb8c3e189c38651df8a7e247a8edc7210bfa18a28ecc7b11035474e3d991d181ce43828e0c03900ae11c403f51ada11614b48d68102a36f208449f51b189de15628d6c011109146a601b91a8a357010c03451a9847e01ea8d3c7670b962e9272ec4111cb94686017808ea3370b0486e519789fe43428c9c0430149461e13d9162a2f312cc2335171858212ec8fc516d8086029a8b5c4b500ba02da8b3c5350a6e187c386514181220004053513f8c920aa412b51378eb60fcc1b6512f855a41ea895c16722fe449600480a4a1f7190c156869aa1e3178429984b70b5d438611d8243066943460278454a15b12d402e80b0a0f3010c4189071a11e029a6d3c0a7001609525cdc02f1b4d2d4625c91aa926712dc89f4931819643c2496c05121a124ae2709078924f)))) (q (q (ReplayFast.packedGroup 6 0x108420e86f6aa7b0d3c078553b842654e62fd8630aa6f0eec3cd553589321b1426250d189424342a99c5d701ca5322a98c499098554be32694131102124296dc04f211e229c96d80a68907192413683630906222c4278823020e003ca22552d852e027a177c40305dd48a60289229205d4e168cb804f270a22baa95c04909fe499c22a55298a5a04ac0815527826e16f42948cfeaa4b04cc04a503fa1164334082903f04a5548e13186d30c92131490e8666aa431754260546f88de1112868c8a7211e013c86880a509f651ba435c86b03ed547e24586710af554760248456aa3708c4035551981ae1424385943a969b03b45a6551784f60242a8ac61b0c42544e6088574aa2311ec1408666aa1f0984048550d8bba135299bc02f026a4cdaa85c0e513b1542605881cb00b2016c7b7550781ae1422a82c0e51609540e0b690acaa0311bc22354ff88e601f423394fd819e2d72935c55b24d62362a7dc0bf09d953e639484f8a9a7175c07294d3099153de71c933905d553d61338eb6a9e71e2434554f1882e53be11e830ea78b14cc2ef93c4a8db51b404943db87b60962a76c179215953ae0c090aca9d300bca64530f80be4c3a263c5d5098d539e0768906a9cb04b489554e3807a1132a70c04900d1537e24f8454a9bb30fc28f8c30a9b717642e08f9aa9b3130412d93b8a9af230c26054d58552029aa69d3cd00dd534602e84b508cd533e1aa842ea99b033c28554cb91b6248a4fdca0513f214444fd54c98086126c9f8d3f100d14c7600b931ca98f126436684c290ab010c0178854a98b281428d89fca987057482454c1892a52fe2eb84c0a97b00a410554bb8b8e1302a5cd31d00f552de1bc8a68a96b00e422654b38a3e2aeaa58c4fb295f128486854ad89361302a55c16723251e0e3c687831e1d52a625780b0a94f052c04f54a58ada1ca43ca54a3829e02629d3c50b274e1422a50c07908ed527e2848906a93b47aca3cc03f08992dee1c88395070a31321c6c38d182e2dec1bb8b7e982f0e341bd8381182d401e1449416983b010c926806a982b09bc135900696fb125c2df84c0871b2df460a838d18393096a3c8db0983f05341e64c1ba93a309460d8377183d5276a4e8c1d0706305aa4ec37d071e3052a4dc0cb0321526624680c9819a032401554978936029aa4ac49b12e7010c4b980a6a9271a942345491829a1e2c2be512ba116423c252912aa91f1b6ca0b4cc78086013c663548d81a600aaa45c20b0e060c82649c63308d9323e39883229483290c520851514912d3e02180a296932d246478b4b0a2a2d3a647c5190a2e325a5a4cc8f1692148464954898b7e521e24b84c6a90b126c261548396522c9432e8b22a903122ca3fc6db0d054dce38a9372a8fb2494487547ba2d224ba9dec031194f010c0354ca5825a024a651c05f08d12d4e17680c51c724ef2483cb53120e328c28b8513194d328e652851d1951241e28f89070a32328aa3cc4ff1b6d51de25686e109a551d63218499109151ce36984c490af1ec442b5471830240baa37c15d0b5551b68638558a8d722fc2615469917e5182a33c529092e2232a32c04f08ad518e1fa82c8a8c31724260545f806a4d9aa2ec4af09a9516e3d18590a8b3053ca2bc28b013d51561ac82489ecb3d9404a5453883a0c2aa28c14117a9513e29f81710b5524b601c847112595136846929ea89712ec8c4544982da02c2a23c1a109892e6e017804322da02948a1806907c2030c16a8211173551163248258a887012422a54418456450aa1fc4bb239550f63e087bb06521c0439e543b8d4a50e6112863aa86f14fc08f54358056087c19a47538ea21d4c248543387c61e92a18c01700460832a17c2c5285b05dc8fc542b8556095aa14c14b0aed509e40e881b0e3e2d82a12c5eb09b1508e02e84b521b950863a287a48fe71fcc1fb86a90599507e34f87bca83b1b4c493541b8936506626193d5014d505e3268686a82b1d3c3df51d58a524752a09c533282312dc2484f31807e3cc2a07c03305020242a06c6df09761ae2a05c3f90f8550262e786c9097d244e01d8912910b121c35385a907f21ef2435c1d5042a095211ac1e3062608d44358884a60b4c1408e4f4582823d12a03c48b0d0950160a094038a7215daa00c05908254ffe2ef9250a7fb175c9f886f4a7f700bc9fcc135011d4fde3fe820ea7bf00bc9ef53f5892a4fce2eb820f27e34f3426053ef8a720482928c4b724a14936926882681fb21bc419864904de2234049809101fa001412c53ed89064fae8628556a5c71a2c342875125c54fa68ab8206a7c705049f153e7897205e405853e58e16195a9f1c17103914f860ae88a4a7bf02449ebc83327ae22fc26053dd8aea4f6e328864f09ee4f6627a870ca7af01244188835114e1ff4034851708a94f5642388c6a7a7057c05253d18ba213029e7c8bd097d4f3641788c6a797174470e53c98f6216b29e3c2671d5121961338864a78b1e1c2ba53218c4a4c82798c6251e61079e0e881e6a78722ac46053c1a43e157a9dfc667243a249a9dec8c509854eee49393b9834202429dbc52d11194ed60bc9170a76745c416089c7084608f418253b1a11e21f29d7c6010bfa00ac2358469096226b29d6c5df0af14eae0059378a75312c488953a7896211a29d2c34f01dd4e8e8479386a27f) (q (ReplayFast.packedGroup 6 0x3c5e2518f16ace3105c187566f8f462b1aaabc5f10391492e095924aa40b04ac9024b51a15a2d427bed1591ef91dc638b8770a283126c8a0552b84be555a1a1c7df06854e1624e952a982f12849c24b7b96f6305aa04c49527a144fe027913ea38f1264a0450fb8972471a19ec6c721f50c4e19e8312ab930f0cae455d7a1ae575aad6c5e72b5911f6009847ca32f12848cb5525805e5492652c2831949593e3768d2ca81b0b04a06526d80be49b2aa6c6072c9d44b61f5912ca8cb00dcaa647a7894251921efc3df0f4d324e2598c92a92317b4a48542f897650ba8efc17123bd59b61da95c2acd700f42234c8f869e323ab34c0cf22e5599e3909180accb121c34342598c960962566cacb151e1f7c5665663883a0c3ab30c5391f0d4c6615a81652631597e25590bcacbb12ac2f290bcacb714e40a08578acb310241765657917e59562eb94acaca71e4cb1c56518a52163ab27c75d0cad59361339232ac971efc35d50a1a1421ad2af1c0372bc559260b784110391591e254847323dd01f66ee807cac8b17f483b56438a6617842bb564188e22712b1fc475138958f62f484d2ac7714dc9ac551d892a5472b1cc539028e15eab1bc13f06ce05bc08d51d1ac6e01f48e8807eac6f0154029908d21c2020ab1ac1710a7e04fc08e5633852e433ab18c5c309fe12742c7562f8bba1362b16c6eb09ad427e01b909eac570d7439e5629ab1e0684ad15627917e589624d9460ac4712a423356218536439aa7fc03500ae12a4a7f561f896212429d5c8bd211e22fc43782a927565352b0ec11d090a02c26bbcd7708a9586e2b18490ac33125c2dc84c0a977125ca5d561780864c2ab0ac00b0de95616ac28834a623010c98886f4a66b051429c8087095e026c00d9334ac270a543445611895211bc26b560f8a422782b06c9df0a322aa2b05c7230e75480627a85612401582624c86c509854f7e24a93dea72b0a949ca56078dca425ab02c4370a52127442456038d721adc1fc86550b3e1efab00c0ed139957fe02492d6abfb156424b94d7a18a535aafdc49b025e57e68d095f7906651a2afac03908e2111a1b7c11906dd4256118825d008600c484a806aaac7059425285bd0a52558aaf9c49b27a14256413908f105221bc84a50938552424ca6a55f189561362af7c4e10a0d40be028902f007211d4a2e81b700f957b62949348abd71b9423a9096ab0701448cd54cf8956560a896c1b5299d1af61d792ac8d6f1af424386b686270c4c8969372a4eb0d8c3259274a3f701848fd52d7893a4b5aaf4c0cf01dd3df63e089ab07da0f32359c6af0d66124278cc08b1e313c5678a81671ef91dce3a48772932b022c04385d38ba626523b8c3930cc61dc2451c713068f0d1c39b440d85ce1fa4764434386861c441be8749081a228c3b8471581160dac1b883290e021d02189c7150625202640483572151384e04580891c3e0d8c70955e784d23672af2c14d2ba1578e11f8208abc31c7c39d55b9811656e2aefc74906c957761fb87c0abb70fbc1b955d987de1aeaaebc02700322454872820aabab1c8460155d3a19a422c12b82530902003c0835319894e4c644505571894e55c2ae8c78b0af1573e19982d08f4f1d2c3d355cd805e010c997806aa00f1b7c80355cb869a1cbc0fd8322ab8f1c94ae3496f8326426c4b755c98ae610d488455c786a21d0218fc3510e4a0c7a96dc4a125b557163729424ab871cc489e55c18dd21e2434355bf806656f6133873eab77487433455b987de0daaadbc7930d0d4a561309294ab6b257c015407186aa06ec03855b38bae56c636684c8ab5f1c8c60142cf844a0b3aad6c7b502f616baad5c3310a1156a686f90e50105558eab1858e91cb211c47255578a5a0d8caab8a7f2855569e1dc8430ab4b434445e53978a524e5aad1c1350125568601a9550ab3f053cac4559d828a0262acdc2770272024aa65c5c90989184630894cb0e6d56660e890aaa5e300cc97847918f221c32acac53309565652acbc127011d56562ee85aeab2748b41569592a9571294a555593a7620baaac4c03b2b11564615482eaab1f1744262558d80760a44867503f8a5a0d8caab800f207d562e2018137190556261488098ab0f016c1644851880a2142a15c64b285556163fe9226ab07179426a5581869e0c72ab8d571014d55fe02892f9035e02baabec5d7097d55ee90f855aaaf313fc55441638582508a025c04b02c60292abbc725134949369268068aaeb010c01784c3117e22f44608833211e1ff48d080a500d20494ab9c15d01ba071a9d9c0b3276531be3ec8c6e9733005c5cc5571908a238c34d556f80464414234556d893e5472ab5c34f040d242e43b890aaad312a4239805708d1559e2688abaaacb17f431c556391ca211c05255618936010c26193cd00d5557e26193cd2285557600b90ceaab700d4867514d80a2090c11d89c7015d434e869809290a31dac1ce447f883a453223ec47d002211fcaab836310a2208c12c555982920a2c04c555786c604c40835555828a4be2051c15f0352217442d884d211e02a405184790012040aaa9c0bb02d60472aa8c1490131553e09b91f6aa9b08e40eb8204aa97431c0495549847e0c3aaa3c6230c3a1c32482c0b121ba05741528904aa8b12e40585543836642b2aa0c5b9290d525615a9494aa7f) (ReplayFast.packedGroup 6 0x5ff61f8811cafef0aecbfb56579066595abfdc41f061d5fe60ae9386afef0afc19a4693a0f61a4c3d357f5824202fc38657f3826a3aba0cec091106622fc418908f0936223c8c9819d29595fc62ef91d8afdf0a140a392c317a95fb61b19445001e0402bf5c41f060d5fa624d88bf117a2304419908f0ffa46848c9819523555f9e20f830aa3231b3c8c8578b906622fcbc557e58f420ff43e987d915755f8e09f81c2aadb229cab65289a512509c5b087010f855f862a28490afa71b14be957df88521bb41854fd5adf23f52beec26f2d015a5e1429696afb7238cbecc8c52c113e3e20e8f8eafaf1d9cb8b57d582ba50dabe9c6c320895f4639789a488d7015c23557cf8e121e52be6d7b71e155f2e987850508d95f2655e81bf15195f1e32186c30cc95f162f58578a2bb457477b524d80864932be1c5290aad571625695c4af8304e477e57bf8902155abded08f25015eee3b48ac4af7314cc86857b78d9e5ebabdac5d50d9e12fab8bc6c32e2d5ece0cf97a4af2f1074bcb57b188ba241abd7c49b27715eb61379162af535ea40e657aba35a20c2bd4c0cb03915e9e376979caf4b190c3628668af47190c3628666af430ad46d3cda701215e7e9598122af3b17bc26d575b812220e44188823211e5d6abcdc8411156465abadd75b014d5e660a081ccaf2f0a14187579582723802ae9c2a1060d4a361b1812d2ba64a32bc9c32b01e15e462f49476af1f01742334317826a1d9c18b578d8a72051c2bc4d77809235da998c5dd26615e2e3679184ad031b14b40573980a25a2401b92eb2e715e2625196d2adf7170cb7d53418a1e4d026a4d7471a915e1e1b195d2af0b125c780578380a25a2497457818f1617dab67c1412d9d5dfe0e4977d87ce0e9c8ee577b8ece3d92b4dc49d2d355de63639042aeef076401556598da25962bbac31906695dce112863eaee314e4091576f824e4ca2bb6c31906bd5dae0a6857caed309cc7dd576786960cd2bb2c26f01215d8e24b9064aec3049c750555180765542bafc05d096a11a4baed423044a518ab0ed61d21095d6e0059376aeb3128cb4d57578bc214cc48d542b86c650aa336cf730cd95d5614d94a6ac3b005c00d816d027a5872ba9c6492d395c3e28585b2a79f1724b8786c509324f3aba8d4892e9f4f0c96b574da43a12faaa8c2912aa15d2e155864b03a248caba4c8bf2c315d1e0bc88a4ae8b1d9cb8f57438ede04c42ad57418fee0b32b9fc16d28a15cf693883210e5615f2b9dc5bf15715ce604484b5284642b40bb89c72e6f50d41129735935a11b2b44c03701d25a22b99d21d0cd945160e791449f1b10147c648d18ede2342b98c643093e2122b97c81308615cb61f687c0ae570a9435b503f826240fab94c75d06e15c9e31b846cad2b04a41b19694a3ff100c18891ff03555c96369827905dd5c8e0ec8608ae4319047c3571f8c92098c334571d88065c4ab8dc25f215521f6155887ca9870104a6157198b9213229d6c53327595c5e3218668a3e309e43b7813723e15c563db8760ae270aac12f82ec890714bc2415711877e082ab87c52d28e95c36b4d88bd29114dbe198936eae1723dc00290cd26f149d62979274ae131ec42ef881cae0f21bc9bb5705817600aab81c495092e3f82b80c14f05354546261915105d55bfe197818a8483090411c8334adfb12e486e56fb89fe5b4a188c279062104560688114a3ef05848fb56f98c9209a492356f78a5a04c424156f58d8a3feab79c6cd20d15bc61f782c890fb097c43e56cb8c965b2ab77c5d71b3147fe0ae91feaddb00a410256eb8a5e51d28fbc12923ed5ba60c282c522d55b9e1fb83e910315b8613a89bd0c925b8485156e584f221d2b45c4b903025a2c09156e3935a00aa851c26321455b86411886703ce0b7492356df854a508a468c1ad11a2157ab6ed605119e549ab6dc52d2b1e51d445e56d98176048ab6bd69b11795b560a1829aada70584297858e90ff067c43f487d880604a41b182ed2ba621f2b68c1452d9f14e408f56cda6da1242a31d0ad28c6508ab65c2ab0d315b261f5842a822b0fc408a818aad8f04cc0d45127857a47e41f5830aa23b44748938e84a587006c96150c7a18e02529c8c05927215b16296812f0ab55b0e20e83d0ad83122c34356bf80b62422b5ec2bd23f15aee02e90ad02e62422b5cc16d023d5adeb5b812d02723d52b5bcf35025e4012a8fc68b2a3e1a22b5ac1331d9d3a5674d81391d295ace0968cdead63126436484c6ad5f0af40bb80aead5b14b42948d02ad57126424b90509a7f16e42e78d3e81ab1b7c06a56a9851a1e4c34553b9a772130ab53cfa90b8a3e72b52c28d2b6d4c9e0e89326a4df04d493756a38d06122c2ba56a1893e510ab4fc2671d595a7624b969b8a5e2122b4cc20728620be486e53498a52192c9a45697847a59f29c9c4b900a24e4ab4ac52f02c20412b49c4991e115a46058817d12115a3e25c818101615a360a0816d17aa5a2e01080b0ad13090403d52b38a864acaa43c5c7290d5a1e2458688ad0b22fcaa05683a88e023ab40c09109320212b3fc4b902f247e2b3ec319040d59ee2438688a81b0f2409f8372a4f7271c93d40d5858212ec326940d23361aec184830b23f203541fc8353210159e61e4810d07a159de3c49414aceb0c241858353049159ce3c9814d1175))) (q (ReplayFast.packedGroup 6 0x1372316d4672d0913769478f06817358ec776823b017233c207fc28b21cd02e63628643086e012449388bf117a2304759886f259e229c3fe803103a209a4a22951d2d4201a400a93bf0e9a18b426e80df01fe02e430786feac9b104c187563b92264872ac1c34f2e7955f60c080b6a43b4874776548b8dd255f290ed21d1add4e4e3c382890c4a1ba43454825904a23a430b521d847648749c98cf0a7e71d8c2af5393893e00bc9f9521da726487401797dd1d41487690e844f04763cc296ec7872d45487690e8ead0476338c6b0849f005e4fcc748521da67a4b74a4551c7a38e4874beb557f8a6a58ea96ed2dd2afe099c6af557f9abe00c49eb8090aafb1e1c34552dd80624b72a45ce99267a522c6b480e5047603b4227957d051a11dcb4f8b1aaafb00c4766827d12865492a45d48b1ad155ae60885df0aea206c27a87ad0e19522e17b8eeea73b0d6c12453938476338299ec23b19e14c869ed8682a5bb127c9f952c9893e13fcaff87a3256322b4470858ca4530994914529f8a7e060408e522986c6611a8dbc4370a5222c645895fe873b1da41ce42f780620bda8d4c7672f8d45361458143013d3f3e2ff86569e4714a49c2472b8e560c9217bc20f05024ac211dc23b05ee3f3a11dd14d04763c8c8db82f7235208fcac1922927260d3c9908f0ca45303747d08f030b8e52ec46088c91e1a13fc9ce928aa36f0bdc11d9583122635cc028914d05ee560c8db968f1d46125421b980f01fa3a328dbc26f229a0bdcac18fa11e0652ec45f88bd1066229c8db8090a29b0bdcac18fc31de1438615296fc85ef0bdc791c23b2352039cb9c80512d125abc11f80372b0642347a682b903ae559431c8f8f29150bde11d89131ade08ec99e84711dc2438411d91a9047e0bdc7919229047608fc8d48f9f229a3e62939d2e5300948a606e8f9f25164c8427f85bf09de49c4291983d11963e8c46196b09e470bdc11d91a9047e3c8c77f9393069e4c847834f23a1c20bdc21b84bd0afe52ec45e864b26925a6c11d823f23523c1c7448ef725160a243128f2324e50bde8709609117e10dc24c805105ee03f477f968f1d110bde362826f291222f445392d700020bda8dbc00125ad45369c982890c4a55aa200c401236d43867e18eec9f9f560c4968ee49f8740bc914423b8476560c7844f23851a0144bc685f725ba60f412196908b27127c3d185c109fe164a46ec5f32af11d562f98a9285ef127c9dc423b80a208ecb5782f7006a4534abf807a85ef08ec81788dd04764bac21b849f0eaa3f0c7e780390b7e0bdc2608f230c965b5a3aac49f086e014411d92eb00720bdc7768755015e0a9477f8e891ade14bc32581d12c991d5602896af05ee127c21b92eb02e6438494f97a30d82192c77f970d1d110bde02896af25d6560c0b680af0572423494f807b01760bdc17c875484773acc914823b11b93d1e88281dd259211b246ec92d1dc10e8e2ff86570e0218a211dd85128be3c1c74f849f047612e48e582a530b65be441188c52afa3bb211dd85121ce0a2c24f803500a20224c2c80af074601ec121823b18465bac36290391d9a23747a356eb9dfe10dcc2b88bd1dda5bac74443a3a45e00d41d180cb06560ca40c59555021600ac0ee870b0e06180427c844cb0b3127c152985930b71b147765859adf2208c46298572afa40e2c2bd4871dd961469148d6f1d66099cc285855824e3a22c29d1ad119d61466b78eb31dda3a7c01984992da75b4c048584f8c1652d296ec48725b948a601c8475245161363848796aaff423415c957eb097033c286584783a20962c12c1e306255e8e02896af211a0ae4c2356d39066603ab38c28d2ce1237e90e97a291bb170c081c4ff02c25b4c297812911ba237c42688ab304a040a8a6c035229a0bc486757ed84da5fb29c8c4b9272161266e081291b355f8e0b697e2a1d31c14874584780a202bc0da830cb08b10a42f681cca26b44d409681391d09610e3d18abeb083049c745583d851a60f2b5ac1352d695f9e14686e92fcd1d56b9f816d0162072c24285f1307e048c3808755250a2d8440b583f8246047409f836cb07b1ba4bfd578d8f265e3284ed09d264d60ee3c5978c8f231dfc3c84fbb84de3eeac1cce97024e3a02c1bc797306b1c0c32b5819a88e02427dac26f1f69390649d81c29c47606471181331c815aceb598ce6873b101c1ce5833b0564b0ac18c1351df13ed61358fb4af535ea4078582f9d4204cc76a582d84ce3ad2c15c23d046e0cd2892c15f224a54a2c14c2671d65588e02b84732c45609e05f8120b04b002496b4223a86a088c19a582384ce0242c10c1351d9d4f1e13593c6b03f1e1c2f696a29a1b09ac6864d3f865634fac0ec2671bf95ee60728ea092ef12ac2ee97b8901325dc40481cc9a7f0ca41684d399a7e34d42e28d388f3f1e7c08e581b88f211ec1cf5819826a04e470f565f8bba597ac0bc4ff0b821e8c65553d7892a4f5ac0ac28d29e5604e245857ab0231264736580f917e52fac06c71d011d343e24d8d0eb0171dac2af5809894a493246ac5dd11a93ed61338fb4b00f099c7e54fbb84ce3eea7b5c2671ed534361338d0cb00b1e4c3444d0f994e4e548b64cf99a1e04bc67c545b894e14bc0b3945aaa3f1e4ca8f580382ca4e1ab95c62b2e5560061f686baafff048408e83f1031d) (q (ReplayFast.packedGroup 6 0x10dc967433d894e0cf2a14c5e12851566612e9598b02b1874c8a4ba386ae2e8ab17c4ab2c5d5d5e3749814a67705ecbab40d381a64cea5a9c65916a52416251890488b312dc22c533381164cca9b6c48b26d948de1319236b2631d5c248592f8b9a51b2c96c71d27f564ae2779356a27344e48d059298e5a13e2c93d1370b5950a62999428a577013c3d884b70d761ad4152862b25754f0e24d93c2ac6316fcb1859258b8214bc96459238bca57c2c90c4a5211e2124006930ab23f12ec059942f24f564762f18ed0ae6310dcb984857896e215ac8dc833117e5c62c8cc4ef1c39589e41996269fb709bc1308fdaa12700040029092b22f13142779220aa3700c4a8d591583b2644e3199892a77b08c49de5911855a506ac87c4c3279a46aac86c02f2771642e0189532a803466c0599400a7e312549f859098e1618a24c8c4ad1321641e3b39902b20b136c33e8878b207172c55e5901a1420b1ac7fc6b521422202c7ec4870d0563ee385870309f163e6254846f23dd4dee253937ab1ef15bcb35488f805e09bc44757a184de5e82c7ac67b269563ce2328ca32221629e0e298a703915a36257968caed309ecbb458f186520b1a522ca471496197452257398a525ce2c77c12f1d0163b60b38baaae235c4410458eb8d5263a61fb87bcb1cf006c010807eb1cb078c3e58fd2b1c7008c00e807eb1c309cc13d8fcab1bf622416458dd87d20fd40e558db959a322e6458cbb197e636a645c7cf0fae1f246454cbf8fd21f4c65f58db8f9e1f1c6434cbf8fbe32fac6cc7c70fa231fa9d8c2a927625352a8cd4d100ba12bc23484d7215a546481a58d788320732c6ac6ad044a532a9abd26f026a4d5c46c800131a746fc9fc574fac8211c402b93af315558c6ba784c0a4cb4b5c9329630b1a3051491752f3828a4bca9e1c5bf09824f0c8cb52e78f0e4b9ac67c2c123e5633601c89c5088e1cb4c65c5ff0c515d6e13d82a92eb5587e29f808b2c3d632614b94a2b18f12c4c62c05708d2591403f58c39c720bb2c5dc83f115222fcc5d58c188ea533ac5fc01700c2436422458bd88ea5432c5dc693290922660a18898b1730e7c41558b7ad1e060419b805b2de247e2c5ac6430d8e5b92c59c6c706215436255950ca8a305c4a2858b1830216baa47c6e52c2147662f391d8a71f14ec29e848b096e1ec436d948f0d0a1ad43c0938eb15f021cb359213a426504a8f8c5d10da6563c45f91b3033e47c2c56c2972b471e24a47431784f6568c41c8837137a431491c8481062d51de2f19476acb3098c154923910fe5962a49d493212d62aeb20923d2be962a6856945d0b3a5342c53c35501e162964a19516b14746e464158a18dba1362c4fc12f2341627624c9460b13700bc04a589982865622ba5c15f270d4d860498839106e26f48629267a3da19aa646c25d2e952eae25284ff24ce52ba5d4c72326c12e8e407873c97231894b1f4b7b825a37e23f6cbab17521f445d1438d871a2dec3f68b8b06f22e323f6c38b06fe2e42066c0cd0fda31f43eb8cb68fdb1f543f68c8c819b1fa43f387cf1901032e06580cd0161625e3e38a8cb12b5f9455f58938c9e1822bc9c3332f25495e068810b24ad5c1eb83883eb1231b3c76c588fa6b25902c46c4af2c9d45d6299925122ea2292c45d3d50991622686e83f50161621e74f8ef7026a35bac42c625007e0822c41c787291d5aee25a96bab10304bc047587f89d2034c0604877895e1362429c7230e790b7e5168a2305be28721cfc85310ee0e7a918c0332f5d03ee24d80fd107e19241379765012600140008007014a03e407d9231288903f64199765000e03f2c3ec05d096a11a2c3dd4c70d9a22fc9dc886f30f300148555877893645b2c3ac4b723c161ce3c9976ab0e34f549b8586f829254b2c36c64d282561ae122807ab0d329cc53583831579619e09e92f8921b2434a9086d6b0cb172470e51b5a36a0baa8a0c8bf117a20cc8479140b0c7506c00097aeb0c311e4ac7585f81ca277a278c4f111394ec69d882e8b0bb010ca6a585b8c4a0a62c2cd0892df1615e07289cc94d329a45378383151961469d88310b08f0aa450e4c51871e0df4628419d805e0672c07c4ef0c16538abeec28b02a9449689288bd2be5196e8d9849b0ba204ac296958f111a196c2ad57c78936057c8c9908f117a20fc8d980430ba204ac296924b2b1e156c008865b1119595eb2b8092a24b423c8459124a7474e8c41857a3805e54cabc7c8bd28c15d6628b84c0ae7b03944e989d5070627a2b9cd38311515a2e16084bb0c9a1b7c35c424f849e4682480c1610a5e4e1219bc53f2d150c5619b8377062a24025cecb9d07062e42b86c5d7150d5bf614b8098a5c74b8c3c6868a9e73049c79c56eb8e82241ab71c05d096a0224b715329824e4ca2b71d78f2ade5b8aa3ac00d28e95b5e14193b8a6bf4d7c037569f80ba12d411b823d2d3d4ca6845975900224ca2b4fd33f01615a4623b8446a67b5a4499e53e5a7ca1242b4dc7570e195a467768d6f0bae54d445f88332f594fde9fb80c0a02714cc27d859d2026148a9f2c5090e124f92b42c153139158ee888857aa997180c31d53f78e12195a12bc37d04ad4efe01797dca43b26f446294ca90e3000404a474d85025a0237fd3f710e103ce1aa80f2817302e474f44dd8c164e6a05cd21d0172) (ReplayFast.packedGroup 6 0xc8439783dd0cc2146c5db88a317951986075834f17420cbc21581b5142d0f761ee866086cb0d3c0758ba1065e10ac0e08abd14220d1e9388aa7069e03ac5d0832f085607049388aa1175e0d3c0758ba1065e10b43e2842b036a65cc9388553068e2f2463383dd01f20e243a48365112624dc190870f0ee50d1e5d78553069e03ac5d0832f085a1f1421581b532e649c43888bb50f8a154c3888347124623ac538877387121dca5dacbb517b60f7407c83890e9230ec3b94bafaaee03ac5d0834f065e10ac0dd81c124e227e64fc89fc815f014405749f9975e27e2b97ceb904c63b52a62ca0714121f1c5024ba1974203ac938972f086207040dd89f9122a53125d7c51b14091f763ee87cb175d5cbe1a78f6f01dd5c9e76a825f1b75560e29c85749e570704b974ba1869e65fc5d04d018b7e3caa5d0c1252ece0faccbc997324e20d3c19091572b061c145c48ba1286e41d42c28ef497430494ac19581327a62425c4c12517422e225d6cd01199604b468e4a199d7204e40988d789423146c5644585975a161450c85811421220e4418ed0abc73b6476885c51d9916162c1858515654a36135928c970b0fac0c549b9869e65fa3e4c06109665c9a075c34f01e21f241a783210e0a0304397872513725e84ac080eb24e201e403b807301de1044af1908d05e607bc1148b85005626164c289890a22261abd0c7c903760544489958096e31bb426c47c9869e03bc1a783210e5e1c94380870522ae56040759973038210440da81bb085260aca1b87bf32fa41d41808b710f923c12075d973069e0494c2499832f42560419080eb3302621c3978411305665f2bd0c1252f41660e09297a10fda07040929583312166061a7958332ff0704077597d82364b0cac0597783ae0822c48d13532ee3592c24d2712b020804a3c57a1a4b25602407c80f12293c6e25386432f4126e6ac09271134a1cbc4dc4bad957e2aa42c58a12974f3b54c488ecc974b11ac23384b322091fb63f698491b091fb63f68f3302663c6a3f6c12d024e3dfa3e4c7ed174a1f843e48ba6974b2eb43f38ba4932b26544c1597b8afa26ec29b8576b2f30fb4bb340eba25a06d420981d701d55dc60ad977102a165de89a8d5d026235aaaf1c34f01e242340eb95e2b2eb1f1c60557c1af8235d25d0c5550aa62a825cfc6c520ad2dd61f3836c96e32dc45ba8b9f0b162e9a5bac5850b062e825b8cb7316e216045ba54a980b652a2cb9c34f07ce0c84380836c8a9f2e244fe854f13f12e265038aa70aa22af25c2c45d0a152e0e5c28b890a9e2e0a075c34f064203ac39795e2b27b00ec04d58c7b18e64f2bf4c02f2fd165c623795010ade1352c96c02f325965be0b285bd0a522eaac69d4932ebd1abe24585b30d4e1abc1fb85e30f7954a632a8490a3930cdc8e491f8a68f634c46c45598ab254a49a09346913714b444d96c4a3ab1d9c8ea596da7863b42a49c05d0952524ca11596b895e5092c04c1653011494625094af257613ec245925096a325dc41347f38bba14cc0bc962f2cfe56545a887f3266165a629c8910a107193405982c12d1644c48fc86bb21061a0a38fc73b21ae1c7c3415967895e42f2908d3fb026a4842cb2c49b275651ca32dc49b02be492c0528011107e423c45e865aa6f705949bd5963a69a26b428384e7024565863ab87bab2bf1b74269595d800a5112cadd1eb293a1c34398820ca17f022425d90bea9af535c2af53c18ba24f049e85959a15a02c402c850cb2af3accb4acff1046234da53fc3632d2a074453f944482071274081510b8e02442acaac60103b95f8662d837718fd499e2ce934ca36f1c2c38385449eb346cc0cf92669e2b3b541b18f1c9c3f1924626c49d236d204640885f48c0f077438587070c0e5f825e3c4af09212f0e15a8bc2978b05940af8f5897872f1c5e1869117891cde626873692833c5470f4911895212423d2c6910db1118e4d6802b08c6036428646d98f4a1b644888940b2a73b641b18f62b2a3078c75955f18bc657c28b7d16f25054c7e1cf88fea40b4e3498f485fa40a057c00181a710be4bf2892c49b2249653e9c68677092165363388490997f0a0439f4c53895617940bc939123f213646298cbf0a1550463269410a7e713bc9f9594b8d761ad4112863cae9320ccba4594982da4622ca3c475213165160179234b2870fac21648df91be54d29f8c04927e165068fe9412a8fb434424592daa8f709a445052878bba12ac269507f858a41226d1c4e509c6048265fc7090a7663ac2d74c538b5616b429e98ea989b51f436c4c3ba8f60d92358c6b121b50e661a68334872b0fdc9434387870e0dfc1cb839517250e1e1c38b8b0732314a1c3c387070a2e3a5e8c397070e31321eac3d507a62f4261bc7d30fae30325e0c57f1c292efe83f8da2977b2ef461b8bbf0b16310a5decc3b177a16045e04c3b8b06161461d4cbb86f20e4c1c58c52991703346458cbb197e3222c9fced51f6a09a46d2593d80ae11c401c925500fe444cb22846ab27752ec9ea930ab273186c968574f80725d3ac9bd30b27aa521a857c031215d64d601c847100ae0202c99cd1f322b08c47594fdb84d63f6a645c7a1191563663e998d8b14312b4c504f4d846e3d32bbcc6d32ef15bce36996f2adeb1b4cb7a566181165982a78c28529e10d0e1e98342a59f))))) (q (q (q (ReplayFast.packedGroup 6 0x57d427a84f72c82015c2388039091a14dc9d7870cb21f1a8c40c58f78da609ec9dc58e1a1ae582c22658d3aa2e0684a3958cb88424762c63c091225320cc45f8b7c844f18fc8948227206928ce3d18a32ad9b13d4abfcc112d9955ceabf968699731e4c3c586f0996f55cc0524c81996e32e43ef8c80b1571b7ca0b58798c665c8ac2ccc112419063e1968329031d61261e48c1b1d7124d63c98934a71b4e34a0858338a66177c8ba8574afbb0d2c1a9820a8ccb120433252fb8a521d9c97d43b58da60ed2924c231006249228c7c753231d541e19783290495168e2d19506af430dcc1e557618c9a1b7438f55e58a665792b80c49b014a4f54af95659851e0262a53cddb32d6529cb1dc01705ea4372b15c03127e957f629f811cabcf16e429495fca6ab0ad41349354ab6b190c24d826f056a369c0028001110e4dda6c6c46f1b195686c15830cab2700e4c6352ef84ea08c49775581a7b64a6a449c553112555de21a94e2aa7b1404236552d895614ec24855198dc234b2a46d88903154fae27a993891a757fc4699242a757018431b8468a74f1b7435d5205897648129d2c72925ff138c27c51b5a36a5662924c043194e20f485b45bb8a5249243b385bb27d623ea977c6c72b254b262e4873e81df032407748758c9209b443a52bd883e205a902c56f0ad215cc90752018c9a1b7cb5251e1a1ce5f74917516989ee480288fd63f0bfa62aa88dc18b07f21adc843c6bb0c0618f2841c4ad0dd6659c1609423210541e613098792a1d3e0636084c89ed7151c88e4f39a22611b205dc0bb30653c7625b86db23c13636c54951898cf27b450182e713ed1cf61ab873c98770fb44404c358e4658aa392c72525790666086819898631c941a8832281b30364a46421b89c24e9a0f5c21b03d52f96cb091590d0d2f6e97b862525164f6c2b996129797439cb80922e9793053ca964bbf895211cc2694bb78b824b225dac42923b120ae325849f10552ebe32184a710552e8615a803304ce369a5c4d08f26a12e0e140946c8d33192431584990d8a1a62553c7b114ed2a8e294926495271d9c7644a7da5b242249404a7ba0f2458a539c04314e30ad4a0d4a6d859247e2532cbe510da1f343ef87e5196d29562de9650948b296453087d114c928fe8b190872149284e1568a54941f3accacc8823108a44ba478c5fb0c2f23c446d861693f31dbc8d149b988de21e2443d089292d21fe15490a310fe0baa387d2f923ce11d4c7b457d829248ba2a8c67d21cd13a623798d2876b126c9d584c286cb29b41bb8a7c868f0aa4c2c928284070f84061888681f3188490240eb8b42220203acabb157a1f1c55f4073aa7a26e403a80eb076a0edc1a793a5081e448cae5820301f20d1c03984e8868f15f410195cb087a01fa07cc075069e4e9489182032b9603ac07c870f087a015403f40f981d601d42a889b9274a0d3c89181f304060d94ae5840f036a0ed41d083b7068e13a407c89f889d3377403f40f980e6284c5078aa5154229c407c802b0a2a3d442748a9e942728fc55d95b514e6284c28880f9155213a47a84a3f8a1e146c557802b30fe13a6274943720e90d96ae58025003e01fc21e8364942f19bcc654a1184de256ebb098411e3924de1348df0926b604cadb42fb87d20bec219444b889609841338fae8e333e0479c8dc687bb12e41ee4075aa7a03ac1d98075191e0d3c38c8239806e08e2497c0792a79249632496588cc3098c5df455384de3daa03ac9b900e901de1f583e9015d01d62a880eb0766249407583b5076e0d1c2a8807701d60edc5498a9b00ea198c4ad8ac080eb198403a8ef88aa31c94075834f0aa101de075834f00ee1c942a8c9350e79153e24d990e80ef01dc07583b3076a0edc1a7854f32fe15422a7c0770aa624dc330807501d60ecc1db854f1fe624940e085f909a2291203bd53d0aa626e4497866100ea03ac1d983b500ee02642a78ff304de36d22a7c34f0a9d256e28d8aa2925f03ac1da83b7068d154e1a7892f01e115465c185530aa231022a9c5550aa630c2497c0eb274a103c1d9807900ee24bccbb9766925f03ac1d993a52b4207043308075076a0edc492834731c224ba49bc0eb069e24d621080ee925f378c13a8da88aa3154461a49259486292428d8a3e891f123c0154893abce3632409c5390a6a0302407c4e72c7519864dc86608ee709845df4661aa7a03ac1da83b70afa323c1d980370cc208e611c99768cc303ac38793a480eb0d3c07580750cc21c6638780ee8e23447c88d470f881e4232330c07501d64bfc207976680eb0d3c03a854f81d6107407743479712153a03ad53d00ea03ac1d98347191e075c01b8208868f03ac1db83b3068e193434445859dfa04bc6ba444b9b6a09746d4434781d60edc1d9868b069e0cbc1da8585101e03bca8f832f2cf61a2c0da84212a7e1a2426a848f09161944239941f0b5e0d1cc2589fb171241321eec05b016101d61a783dd00ea03c21eec34f08960f74647444baa7a01e422545858382204c21940eb869e2e84075958107bb08e40784365ab6a259c28d895a81d7455c07543478afe612c2c240eb869e4bbc1a3836532e629ec1a780eb17420cbc21581c132e6146c5394365868e0d3c0758ba1065e10ac0e08baf085a1f140da83650aaa1c641c487490ee624d4497892522d2) (ReplayFast.packedGroup 6 0x433445392472e561e9ac88c6cd322104261548108b3d317242af58ed854a1b04a0d5305828a02fc982492ba6e24f54b0442538a5e63b2084c3630a5e059c495883f109a21bc1298108b3cf63ec22659e5855600149bc4a718d8a29c290ec6d32439678e45f88bd10de423c855800b216d5c6e45f88bd10de423c85b800b2e35678684788bd2c49677e27792218b924884b1259dda25622f2cecc64d33b1676e3b585cf2af652b2cecc6db257554aea95852d08fa003c9194253801e094ac35c4ef2bcd51ae85f85350a6e4d649cd521da43a21d29c0c6d3270651aa065d55509764e040288035254602cc043809d30da062c19680cb30d5675e95190bf021e4be2ceac75f06e1669623e96f6af4b22fc5a9c86f2b31095e15586430d9a531c5a988bf033e21bc12b97a4afb3208cbec56cda01a12ec0448449088e187c90291692d9920ae325852d06c60e7c41554a38516528ac57c265110d4f5e01793d6aeb311dcc57574d87da1fdca0a53d7a7ae5d929ffd33f264933fe29a84f529f521ae29993fe8c2f17ec30b886a91135d64a2147498c4a1a2a1edc1d104d219241ed96f889bf0984964445184b6221a116c13919fd030e3b7866909265d3200ac043093600c4ab0854f0986506c1168233117e22f40cf886f211e029406183e1111207441348649288a19a433387490e2e18342288439002a137c9c14887856a221c45058618e0a15126cac043093622f4460908f0ffa029c0528ca723560acc15780c31b2946d6155823104ba46d2ab5c1410af51ebe104820703b21cc438644438e62669210ec21d226110962da86e90f0e186c3108c110aea13d49ac842527b61a1c12d8579024a110c21e85d7012616fc74e8429103e206c3a087ab0f5e0cb48e891111e0634ec418908f005e4a049eb8e6b29a2407a212d56b084a1eb43a08814a47f48fc4e247ef8e5a1fbab99d6232ad258fccc49645222664d290fc7670d9e5ccc27798610cd211ec24084c5243e155ac30c8fb137a431446298610aad5cce36794e30c165ccc8c84b97880e04a45cb4ca999521f4c65559d38f9a1f4c56459d18ade15b41e859cfa70e423c45e94c0a497013c250924b00064c221c0c3830702281a11ac3390469673644099310f7d3dee21b85291ef5672e0c593249757059c2e08baa927b58fccc99988927324f40938938927b24f473c590fb21e207a34cc05d284612d4152869908d962fe254846f08ce62fc23259c9b22a3fd2ce3c08905956716210881e8fff00bc3ff989aa12304d48485807b00e378ace1c2190d716706c389624a42f0cb490b59bf8a5a48dacdece8b1daa04c477c59bb82865bf2cdccd7104c6358a89fc363227d5de61e29148a08366dc7f59779208166deb7996f51ff166d6ae3820a8a93152442459b38cba3fe271ac2ab056a38d2cd8d58d02a966be1968333049566b628580d70b5d102e19f83d306fa102a442c48b110950ae12f942aaba30534ae84bb58dc62ed2ae0c28d2b8157962ef95e4905710dc4154b71895e2dc25d2c05717492f461c98bd0adf71274b7d59a98f8a66a287dd14d21f551262579448b2bf12b4caf4f4d80b63d32cc4c47533115d6e401975a8b47139c2d153ab89664eaaba0c3ed2e8166ae043877296a712f45a952bb89424aeab6dc6c52db549d62519274a07f422c81f57cb865a5f2ac82d90521cd66a625e8e14a2eb177c8ba474d80661d32cd3c2851b810e861f3834b074210b2cd2c34d064560061f49800859b0fe416650ed865643b2309c61306a60bec35f59a384ce48c2863d0c70ab5250e017826f12860242848c165212166862508618b33f213443797ec8f231e44b1c599d8da6662a349d08f114e1a4a4b9c02f12e5666e3988324b33308ac06e807aaa53052404d410181ee0d8483e810102ba46520ffc53d2a5107be0f781ff005545f6196917ca6cb4d942914b9d807214ec4e29929088d2e4e5ce8377071e2e4a49bcfb5126e3acaccbd8fb20ed6136045853925e96086382984cb01705c4a1b53a78c9a12b49d357058b9e602a081c5c302055136373944cadb30cac190946482d705acb6c544d8bde21da74ac2611d792576296926a92333a5448c8133026e35aa494c4ad11db422489886b491d74e342244771a20a43641054663878a198a37ec4a50a5248da336d66b10f213bc305866d0ab9198e2b992608c270d4c181895c83c307843318717114624a449188ed11d6184c37e8770a22f0fec36082e705bd3a5674a8d5e9b7f445c28e85211865363e1318d8e9b230ca4195832d289924666c89821123236fa6c8ce951b21014e04580532e0962c629f84b9316166561f583e923f1102e3f182e70815664ec7d923cb32315cc884598f875a0662cc6c35305fa10aa5d1c7211745662e0428092827704ecaef541fb262507a992d325016d5d6e2cb8c3a90a70d5c42956c9913e5b22844c6b5044a1aea6d6c6250d09246609b8d648df700cc13e809084430cd4c1582290442081230cc27b05525d6c32480050002095484494d48c2b185437d86188ee719843b989191b595cbe136972eb31300e42235987890a1352cc2cc11217d660e149868ab3031344224597f852649cacbec5370ea615eac0cc49b303165e624b85c50daa1312cb9ccaf19621f7c63d55d18bda5742a23d44725e164e63e18818a75f)) (q (ReplayFast.packedGroup 6 0x33bcaaa8e868cb7305c75843db8cb6196430784951d3e175c26088bd11725e941ed8e6b2df6555470d465b8c1e196c74f8c171dfd196e3078e9f1d66196c82f8e6f27320f6c6a0465b9c1612f43aa80cb28d5183e74f8533096e196c01e860f2946595445e908f114e5d2c9c394af02ba13ec2d991372da23a2232dc4bd0c1e382c11d97588c1f021cc368bca88a7057c74544518c9a4a6a176c5c728e6480c8fb410381be040c176892b05da12f432c8e0b01722f2a176ce9f08a23adcb158cf505da555474642ed85da5952228ce9f0cb23adcb158cf51c1e0f6e11d8bca8207037c0818f09009e3acc22890e685df057c74642eda7aa5d2a081c10305da4e7c73784bd179608ec22942ed9d6a040e74f8eb321ce0a3c14b939f0bae183c1ed955505da4be432d82ef1dfe13fc33086cd1d72040c796466195722ab4933850d26de02ba177c5d7052e0a3c12d86c10cfa1324a7188c509ee57bc2b78e39064a29ac5548ab503c613fc76882ef1fe9196e8308f6102064022307c28f04b612f46a184771a3600f436699f08c1b23e476484071d710f6e71d95b31ce10bb601a808726fe12e402891cb0592481c195821f01de01ea07fc5db0b8e419a071c5db0b8e3f4a06fce9f05da03fc06f860d0c1e0f6c0718347982e37a2071c04f0cb6038c6c2853f096e3acc1a382a50cc21ec442b86410dc609a48664661897a17e4ad29624868f678483d40e39d6612f4027865b0ba20a743308347148658942f985f901c65c021a3c3471af10f6e06f860d05da03fc8c683da84ff09fc3b781371eb146369aa8d7287b724ac6d742a78d9e1d9cadd958e81c722f43d8815d096e14fc45394b10b65037e17680ff092a3a7c306860f0ba23acc6ab80df199e08ec1538db881bf355c2e884bd00925024d088031117e22f44608db927e221bc45387fd0172038c06f951d00d6084c1ed460f85da03fc6f0460d85da03fc6f8436181a6048a07fc4951d3e03fc77b8f07231a3acc996860f03a209a4324860d243e45340a18ff506c252fa90fc49504d2600c324860d0ba2487cbea96dcb00717443b7813727a24f0445f84ef309e3d62beaceb91da23b643d886e321995b769aa8f08a65b3a7c892860f23c23cb28c6cf071d3e3bdc07f8eb3231a382c11d92f92daa556a8c6d18d03a209a499691e11c754cb63248495086e08ec796852d2db648cc7fd82a5287d46362e88495054f47c41534361917e22f4437908f288a4e1c1b097d48c1f1744cb242eb806a01448e59183054a05741759999034d03fe74f8eb3265a03fc027962b1a82196c682918d1a3e58ac2e8827f243e351424a91f11a364d543248d430c1a1b8c69d87b10c1e4f4207fce9f1d664e7c6a08cdb0ba2125421b864901fe47c4b7b96dd1a36341487d8d3a81ff347c15380ff1a350a9e24a84370da651cc15388bea73f58ac74f532d9d663a7cb158d36a31b050c91750cdac4a183e86688bc8c1b125421b8529273e600a295c76f23190a9e437819f04ea074432490a32e3e5be49c19445276e18343078765054e14ac9965851a25e0ab4c2852a385564de2229c0b91a8d0bb674f82ed25465e94a2f823b1aae622c2298df2b11708eca2f99c11aad5e9674f8eb32c5633c2aa7d87127a15306c3894c0a5470bb49478de08eab0a3c06a45598d26209a176ce9f2f4a622c2ac87551d6636e41768d5708a7305c8928de9260e3612176ce9f092a4f4445e88b9114e231471c88bf2366174432684bd097642fc29391b11bd217ccb7d84ff0b1a361422987a10a86150431586bf26b2141c35a82a5296a1b0436d960b04ba0bb46548df4a36342fc2938089271a4c1ca5a871123611d56759962b199d15663aa9a131d3e12549e888bd0ab24a8caa78e3b182e4494d06554f8976556cceb825b207e3cb2951ce9f0ab212549e888c710c222f484785d12a9e057495192831c15156624a93d1118e218445e88a7117e21348d985d10ab2390c60b91251da24c1c7994559a5f24a8c85f99d7024a057429385591e651d5674f85d1097a11dc43c966b0eaa676631092feb1175e946f08e9f342a175c7f89a0f1cc6305c826930733b23d4482c974b0daa622ad0ac0871d3e12f4123995708ee00f447585d70be62fbabd2ce9f342a1744d0b8eb31be636e4bd295b0b42f125421b8e9f342e3acc9e888bd211e68647fd9a1b1e5a68749b88e3ab43b4da49a48ff4b43722fc29692ceb43312549e888bf10de56647845a179d3e12549e888bf10de3accb158d432b32346ad0aceb320ae3fc4ad9d7a52b651d56043864d092212dc3aa5a13852e556a47cc40311f142ee25b90bb09216846a0493cd215d683e01a92f933ae58cc0aa5a0d9fea4c1c7965a078dbe681ad05c039047e6822bfdc2852ff56826144928b0c4a13d49ed86890ef61ebabf5c2852fd5681e146877d282d681624a92c8b40716fc39f5a01896e1254048873f106216d4a3e59fd8d9e67f2cffca070e5627cacfec5cf2d0511660ae82a508b167ee3a98544b3f314d429b99f7a6b24a6acfac4ef089967ce0cf84bb01124e0c851971f0a4e182c3b1844d22d2483aa7bd4f7118967c62248a3d0cfa2a5acf7c3f926ef1694ce6413b90de067cb8f80fd27064ddca22854d054e04ea0d0c1a1310167b6a6399eb917e5cae419886f20f1228613288a0a19b) (q (ReplayFast.packedGroup 6 0x3a60748f08a43f47c407499ed1d6d451627f8aaca15f1cc427c4b5396a620fa6fed25f2d4103a60748ec29a9300cc5a6c5c92b7903a60748dfd092a3acc01992f104e620cc45f90af169a4eec1ed952131ee1cfc36085d71d3e4bac82f90630c9a67e485f4b4da5e220cc45f8273257e00cc044849507b65484c7b873f0bae3a7c5a68d491a7942be7598273257e00cc24a90af07b61cfc2e485d71d3e4bac82650af892a1cfc2e48d369bfb03a48a28495089e42bc6fe803325e209cc41988bf07b65484c7b8e6b1ce639bc3c39832a15f12546fe803304e64b2473143db892a680a074d14501be358c22783db01be355c75984bb215e37840748de91c624bac27d921f199d03a606f84bb215e3784044844f0afe13fc2df921f199e00e4028918925d205dc9a680e9155201ec2f681b921ca37d4ce68a85155e1f4c55950af81be12542e484c1117a230445c87fd215e333c97591891bd205749cb521f892a42bc92f9442a43b04bccfe45498c92152488c5203805e63da8a2d1f11d66451476151f181be35ba4ccd9ab053a266278ec64d1e39463691d987488b3013c84788a7014e11649c35145a54a4bc2870c495219b09eccce489788ee5b3212bc8450552630a06fc25731a2037a332d4510bc205c4a1b80d3324d176e29485b92af6550212bc08d089e095c06f82ed827a48ba06fc5db05da244c06f42ed85da3b0a06fc193011a113c06f465b82ba5fb22edc665073734cc74f42ed9d12125432d86d3098622f484788c51c7222fc8668e9f0cca5d2c01e889710de067c369844f1d3e023424a843707b6567c176839b1c0267cc2ed439b889e3a7c04683db007a1b4c1cd42ed8da63b4c70582ed062201448708efe8737100cb928129045609e485183630c1651148a2839a8cb7196c22790cd011a037a866cd330cc9419e36a9184954f1e2437b488985a63f4a332cef70cca478483386651d12125421b852d11124e0ca344889911208ec917812521ce096c01e9559010e3b544158ed50a5a3c347068f5933b63c0478785e703fe10a43718aa691133c1c21b852d122600f4aac84952dee4e0c6738ea9105222a445f8049006222240345067a51e199226ec4dd214540fe2e88e9e9e5f0524b7e472f8e5e538a495c329063919964958ec3011a113c12b84950cca15f404e8e7f243a3a2a332c52d0cca3cbc046844f04ae02742968495086e4e047068f0d0afa12ec8738ed504b6518481f88bc9e5f3a242968f2f076a3c1a797d2f725160494cef492b811a113c12b8f2f20ce3f4c744852d006a1254b1990cf04b6518445f88bd259e382c784892b1da5419e8338ec28ccb1994a635067892a33c4a3088c10ffa42bc7594fd38afa58827acd9dd2c313cbecf092831d8538ee01a96331bdf055404d4dd59cc608ec69b4d79892a58c25a6d86d1a752a0636d8ec8925712ec81f42eba5f2556c092825b05d52376098922090fb1dbcbdf96e483ff12dc0ff48578a7a1242415c13110551986218860d1501176e489959f00763a7c04e93750bb6198230bc4b92af9176e30b8cf50d8a58244628e390bb6339230bc6170d8a582445f88c510de38e442b971d1cfa09b41b1995d27e9215e75c99e527e9185e76b8e8d02523b5c76384030c2e5072330ced50cc204a474546619daa3c343308ec50d9a21f476246619daa3cbc20186cd233a185e4638861118a38e42eb81ad01ca33d46728ce70d9a5c4a2a6c6d31571095e1ed82571ade244c77b8e9f0cb615342e899651d8515364898e9f1dee196c24a843727a222fc30b864927064edca33854d1c763b049b48f2c8a9b22fc0cf85d10da647c4131971f0a9a0bac72198991c35185e24a93d10d1a3b0c21b8495117e19249db81df23e2185c3308d1e8c2f1b4c30b42eb918e21844628e3909760baa30bc8bf0c92067c851971f04c61db445e88a7117e21bc30b951c8cb70274783425784ae196c74f8e0b11ba174442b8f0891bb24ac82b4857b0e254d232dc25707b6125474f865b1bc237ccaa78d568cb7196c74f809d1e1a502445e908f26e2383232dce9f013a416ca608e6484af0f6c21b8e9f04ae196c42b85d111ba35cca9a88bd269235b246ece9f10ae17441ed82570cb637cc6f48529097a02e446e8b4d1b75237694595ef11b92d3633295b090af0f6c12b8d6b0cb7125421b8e9f1dee174432d88571e121b14b6d9535117a2d3429494752ea12d364898ec123e23b4414898992ab6340a42bc495086e502445e88a710ae5b6caff89131d8247c476898991d0d215ea0488bd114e57fc781465b9d3e3bdc2e889130cb602747fc905f2b6214a4332d2cf117d196e04e90688b0f0aac9c185871ba9183e27087ae84af0f6c12b8d6e8a57562c76a42578c1e3a7c489852b0cb634dc82b8ff12ab6563412d82572005196e48984950cb6346c8f88495086e350c68f96db0cc36264682452b92265bd424a8437097a019449388bf2366067c77b85d12736182c2958f091da65b6cc4c8e888a571dbc332852a8cb74be49b499b08c1f12e424a8e9f0bae244c307809d20aa3504cdb8ff927a24be4aad88c5118e049412d8e3910c20baa307ce9f122612f403280e508ee4b0437999b71699176e67a971d19cd0f6e06f8d6e8207176c2e38dee81bf037c74f81030c1e0f6c32d8c172caa58ac45e908f2e96) (ReplayFast.packedGroup 6 0x19a429884fd067219648f88c15012620c4847907b054a20cc45f80c7071208fc19c91f1092a56d49e197b5124e130436085b5061a10a483681e720c514c6334804f09fa031c298838889fb3a7c27e8669871208ec7054531847e0a14b3198ed1f1d13f68f8833904de595a22bc5f313f90e267618aa708ae0ce43698927032647c419c86d3092a10dc45f813b84f620cc048800510de067cb8f9445071204ea22bce9f08ae0ce4369919c88af2a9c8f88e9f024e04d419c827b092a22fc45e8833114e02440008d7908ae115427e8649033e09ec3698495086e223433386690bf61c5c3a38531116d2a9e761833921c247c222cc48b08b106963b481a486730ce4783498182723ae219cc44f018e0ce44c084bd20fd0ce6761833923e21254540c26130f5260619c8d7f018e18944c083390d1a47c406f84bd310e3bdc8ae812f05262a9c74499491501260619c89811aff08ec540cef73382382a4c0c339018e4a2c27789811d3e3b0c77b94c72bce22f477f908f25d644bc7054981867247c424a8ec31dee1b34130962886730ce478380c726023c221edd7831c190ce678383391e120f6c4c08ec3018e1894228804f23e24f749ef8e9f150209dc1549141124e1b547854a819db21b5449388bd211e229c9c394af02ba13ec6bf996c93030f6c8f889811d722a0409c812d1e524f0c9838fee95030f6c4c08eb91fe2193406391f115021b046d6825b2c4e024a540c64d018e4a2c27791f1092a249ccc588bf04b646cc6d69705150126061ed91f122ba4f721edc64d009e031c9458625006e125414993691b5a1a2493186c10ec6249c45e908f270e0574a6a84ef23e213e427184e507b6049408e8e7d025e3afa1edc927117e46cccf48ebe8673031c19c86251e12031c326936907b64f6406343db88a212f474f84310c1a255cc3685f72e190ce619c8ec7018e4a2c277862523e2125491d8eb907b63a7cbc18e371c3204e42e4876329ad0f6e75c864d251613bc312813313021d8c1ed8ebea477031c8f8849527ea5e0c6ff4339818e4a2c27791f10672504413093cb1d3e48ec09296b7283a399c09c8e44a83b4a2c0b69949015e1214b5c8435268948ee04991bf20ae48ec70e53cba79604d40999004a797024c8df93cb20ad504619c80c70c4a12f41498239154e383ca04c0512443637c86e4aa7954e49fa425c1351df50ce606391f1092a0ce44259783244247c4bca8e62a443031c19c849523e2212cbc1864d251613bc9108dad04b6024c8df98651cc548868f884950d82388e130998a9c3319348f884950d061a244c086c104b6249c9dc88bd0002229c96b8e01027204b473093071c31212e326928b09de189474f884b1c4626043b183db1cc5212e326928b0c4a00dc85f84e31095260634186890d82096ccc5484bad6a13e4931872904b61a0c360998a8673031c8f8849527ea5e0c06392c10c9a0a4c6d686c1124e22fc8d9862506724a2cb05803724c612f422784f909c6138491094a1130217c470a884a93032604a0852218c9a189414986890ec64a2c2779885004e504470392211c114fd6326862505261a243b1928b006e498c2778e9f07b6381c27c84e3217d4fc61549140a7bf064cc9d813311f210c4768895730d94f7694a91f0950f28ac1708a86a7b35e0c7054aa7954e59ea9e0c79333054eee0ae99cea73f14e401f8285028e5fbc5ea811f0c3e00a405f836932b54e6e25b85330bbe1e2c907537f8c9a18949b4c29330094cb629f9410a5d30a4c19c44518db6114295fd00d007e1134b9193d890431b6c4104897807e225a952c76b1da9499e28c8a98a44316e4be1521b8a5a5d0a8f9c13f06d2047a8e9c4f5251541fed058f309bab006ca5e48578ca2215a487c20d335e0e62433c7870bda10a440d87b3007220848e8484ba9424394b068aba90431e1c22885ed0c42186c21e9512902b096c04947a782da512a36bc6e92b824f6c49a46938f0e17b4317d6c127ba1a1a2c1c4f526b21eac40a881b084e1d021f0c5ed2f190f6e09a93c086731b6ca7942158c9a620cb528ed883ef0fe483f41e9aae615ea0f3c4b728f903a62f88ab8818f47c475980c704ce03a401981e7340a024441993bb07b662ec360904d3402415a0f3da0527be37520e9c28d28a5031e13380c724423a7a063c2670b06196401980e905a61254048873f277220e4418883310ce423c453869331761e9ca57907b270e085406383e10baa1b5c487884b104207dc31781d303ce0ce40f44693806612549dc86c10e7e160c074844f27be1a4a7a2ce730d9239c2349c5b50b7e1754349823b1a76351425c81791c624f14b3495088d2739ac73984252b024f122c1c26701d24f7c1338033092a024439f93b910621b0484788a71e8a4e1ca5786930b06474c6a19a011a75474e01984950e7e0244418908f270e229ca5785830f4e18ac0ae907b054a4ee434986c10b6a3c24d0086b720be1b3c83191f323a6486a7a2c033012220c484588391046125439f85b5277210dc22792671a82336c3a68f451a8634149da97531a75499e2da823b1cde1d3436785bf1ce239cc7358533114a45d4af291df0aee05747218e1b024a5fb292fc5392ba148ee738905725d616e483040e981d23b0a910c033092a5b4a90fc775102d03a68f8921f04e600cc07486cd2775)))) (q (q (ReplayFast.packedGroup 6 0x386480b803304ce4c1c04882432bed24e60219090819716e424b95be817b02f44968e191db602f452a8e191d5602f411d8939019635fa6a4d48d0161295625d80890c9a12449d793f0927324e449680bc927302f47168a55011238646a4986d2032386411d8e9f1ace0224019893925e220dc86285d1011261b48d84939b0da3a7c7ef893900724e342e8941d089a46fcc8c4d499c3202f47168e9f1ace35249788833117e52ec80f4d499ace00cc11d8fe12e06171c6a4873e9c5b02f425d80b3047602243268491298251d252ac64d2482295405e84bb0c9a49e4a34823b097638643268fe31b96406480f82730ba204d429480391f1a67d4a364a55817a1e9c74f49959c5a3f047908fac832b20dc86291b9106222e409a8165094a295493740bd817a266c0438035032a11c447541958c9a021c7c3945f00ae57d423884e3237a45e205ec99b132a02f4c36847112b102f605e899b132a61340c49513214e547402b95f508e24ebc27a917925ea41d44c7819512e95476c2693af25ea11c40a88982aa2702f474f54f38bae56f2996c0270c0d26564ca90a79336015cafa964108e2186c8bc93ab0fde681c92a90a72381265699680bd133612cc326964108e249e44ca938ca7e312cc32695f52c826764248532d9336015cafa847122f2444c92a52799f1a5902936c60d13ed44ae20196c6a02f022c9969016a1e309849f84d4984ce09746d84a55a682295205ec0bd1af635244cd44eb89d6151427387c89337386477048679ec6219c0968ed893273a9c13b8ea892bf05d493648679ec644ac83145838baa3bf2122c5a308d902f605e858308e2015c25995f51fb24ebc8bc93ab309a13d497a8217048a59ccc47877b0c9a0a64a0b86a30ec2264c1b590f12b55160e05e8e1910ce403c6b380390b06257cb398eab006640ac80f8e4d1fc616fc13986d53031257e01c85831ace3aac133895f30da178414c899b0baa3b9a4afc03304ce024441988bf2056407ccbc8fe290432df4812458388a21b6c41085ed0f0e18842c1844690cf02f470c8edb0dbe00e46b3927930da17844af896310ce63844b387e71dcd53561339a02a4f33acc36f864d2d4a535205ecd49017946f69d58245a22664d4122832d0a113526b2095f508e2015c8bc861b034310d43f740bd817a386476d40bd9c32406470c80bd1a923acc6e59307006606848de95f725e106867198f27034258926a4c0bd24c638646a48fab1c563ee45be8261117e20cc45e908f10de424e84980909a9338641218d48a4c738646e54d9184ba5642281c47124aa47049d590a6817b02f470c82171db502f670c94f3017a4c1c36f864d00724e9400f8d9129ae0a34d0381d324c6140c93c54d782b262444a353a58c9a12449c693a4817b386410b94d70c9a570405e85f11c2a257aa84c03304ce631a7acc1311eb153ce25984b7091202f4a6bcd671d56535676586fb057720cc45f8b7d1dbd090e24b849b1c9502f636f828d340e074cb3192790576090ccaa80bc90a30d8c12f813110a25e1c44a54c1816650bc25d80890f4e4bac0289189007205cc6bc814d102600accaa94b524f642348b498d6a8eb12ec326808909221e9c9758051231200e40b98d79102600accaa94b50ace35eca3a54bd8e1203029c7c64d096e4e3c248540da81a5b0a6eec93b039502f615f80390179140e30d82bb057e193471d8025003e5fdc9ac908d02ea140c06d40bdafee4d646ee80bd00554e9629d93a5089913c627984f0a9430c94398862129692dee5bd8e00a8fb1b6c3c498caa8eb0a64344546b852659f2890c753224151a629c90be975714bc5d554678a721124222801b0ae64c0aa29c151128d032e6bd80ca9e43097c0848f20a8a304b474152a7809e4a9aa25c4510c3a188ccc2543fabae26c244dc12f113542eecd785b0923705ec48d4e3b83fe42ea6bfd9d71c7600d47978d7f217d4a9ebcd92a6a61300cc984541db1024fe473c421d8dbe12ec16093a10c9a42fcb458089271a3e34334821d22622204199832b319e672a850c64d24c61a1434486db2141095e12b94d4a82304d4c975389a7122d5a9fac33306560154060943489d7151430384eb0055094612893dfa4c24a2a9eed1b7092126560ab8994a7b31d3c3fa8798a7af25344b182e712ad4f2e3fa9414a787640435c53c18a824eee7c694e3274b53e434153878ea661843cc4f8d81164d6c2484f71b2663ae2697cf711d99249e4938d2e9ee318347c68f70a47717340728b40a3e31884340832520fd4386a7193a50d0541fe83f8a30a1431d4c3cc507f943e0e0c5104e19818e3bb26bfc4bb01120144a1f9183006a4be4161810f02aa4bac0b98d798c0e00ac27580c0975b628c4164aa78f62178c2d74927b22a3faa45bd9151b711d1ec7d94e28cd30cbc89890a08ccb00bc06fc26f2771031e8f880df27ae031c78342518c9a0a4c6d640df81be33c2083c84d106604bc29693b73102024c1288003020d14c631293c089fb337c0978bac871304bc66f40c7818e4b0406f84bd089e11da0f3c26119c9037e22791f103ce037c1c48e9f22ba19a40928ed3278604b477f86651d110e260998ed281bf031c1c4823f050a19a402784fd0cd2079c1c480c7047e47c406f8193024e621c74493bb273d13f674f966331da0ce611f8f8e83cf) (q (ReplayFast.packedGroup 6 0x8c4cea8087048e48bc8738a2123e2080ca718a2309c659b42a2875320fd05a670c80610196079480c961d1d3e12ec09b864d203e3e340b441e59c323b2a0b4d86b29c5018630380cb02d2018405e9307010e4bd4293938d1a6e538c2778d1f19b623746824169817a266c0b4833b00c2347c1ea827103c90f5668b8cfb19aa3d6468c433b82d201844cd80cb010e4bd429380bd143e439c36d867d29c613bc69c86c1099222fc46291b31c72339419d83d52d2a364466c43d58aae1dac67b433b99ae3dc46c841e599b634ec0848d0482f744dcaec836c82d3032c02e80611336021c97a84b3017a05a4123803d09d61c043ac8753067617cc68081e502f6655c7b884310e763514640876b31b232d219dc05d010e4bd4259991f01660cb46bc41e58be634040bd84310c6e2f843068d0a82f7193436d87a9241505a6065899b010e4bd425980bd0c9a1504123803d143e3e3436d89b121410186065808725ea266c535860700c214ec25980bd0c9a00f49c688eb1bde091ca7190a1274a13e4c7d872303ca1f240ee8c0b0f921b6c33f825b0326021c97a99d50a7600c4259864d02d205ec163833b0b5a1afc927846101822d5a19dc6c109661a8c236804100d61ff446084c9064f17242c141e58966117c22e85a130fe4e2435f41698d8215fc018808725ea12cc32c85b50b32165426488bf1182218c3fe806b00de329c0058041008a011c0f2846d1bfe0cec352915b07aa0c9c42c816917622eec1a18bb882f705ec3dc85ac8aa34e3c6864061817a266c06580610db6302c535808725ea091c2a8805f0be21ae42a285090e0210d435a46b98e0a139c27186b58e762ff231bc6b917c115460658a6b007a018404392f50aa213aa231c7c732a5018605e80cb133629ac303803d0c9a021c97a84b321c21884123846300c24f0c23092ff2cd5118e25984eb0eb21d4c35a90890d761814163846306520fa48bc8741087a205c2f88c8b1d9208c45fe4607817a266c065808725ea29ac02e82470966193401e860729da5ba49c6853b29c64e9427c80ed0db61cc4391843106be18dc23697cb0b4261fc11186be8c6f5ba425986370d4a4ffa303c0cb007a0174535808725ea13ac30385518aa255da303c0cb010e4bd4535805d007a13ac25987530eb21c0432690890d06181c6bc832d29320364c8f94d1087a17ccb7544eb896613aa686c685228e5b02535c0bd133629ac12386db0196021c97a85410a7e439c4d8c67d29c638542f884f90e6226c2605d9151d853026c8a8f7694d7287c0654a378936010c9d84a1f8966193404393c125e926c65358a2b03c62ad24cdd28f019525661fc9414921b1f142f8472b946e28e41bb8a3a8d7330243e68c0a84070ddc1be8a1f0e5628c206ac5a30921032e7768eb3017a38641018d25040603540658203017a266c35c95091a7661b44ac89b1121a1b04cd18cda921b1e4cc3680250a66193448695b7087a188430d857b09da0eb4b8a49b184ce0a644a746b98066032c10180bd0dbe480435c8d0d318e34ea35cc64d30da14cc48686b9004a56e4310861b09da1decb8a499b8196080c05e8089217e058cc3685370a6a33bc24b80331a364d64139845127721b546a242039ade080c4cd49a3994e380a101c2110196080c05e82471346253411899c9031a099c7bb894f2ce60a624d1c4b30c9a1244c3685370a6a3fd497893591066114445f906720c5080e1018211892e00c4a6a420382c6080c90086df0062084235cc90d30da0094259864d27421ae43db86330c4213b2486d86d004e009432686830f1a1decc8984ed8a661c3428084f509d9084629984b330da613432693c722c620e441888331046423c84588bf0422126c0219485295a61dc05285b5054a05742d78f1d0d7216ac89b871f08ba26c44d187e732a5084670d8e43025a4a341b182a530363c74a908e72840748041698ed10df620cc45f88350ffa20c484780310cb21a34735849b00865214c3b8ca723560294108823304062432065c0cb1d650ba639f88bd1182096c84787fd1a1d032e05e8fad1a6e35bca848d6f1f5a032c826804325723fc401982e90c9a49047a895330baa3e4482c8f1d28fa0a94946900285d31b7c24d8033295a1cfc45e88c12fd2096c13e908f0ffa61dc65382a504560c1c7c8841d2005032e05e80cb1ade3eb48d88e63209a508c152844b22c620e471c8f810b6a0ba4b4a8ff1214e4162174c0330db61ec4c588f512d2a3fc494682e920060fec3c4881a9f033e0473151b18dbe12cc731904d058242fc8b585a52741429e36a90d49f5b17247d68d6f1c1600cc24d95bca1232ae43ed8abaa02f169c2364f819f02508a7e0c8372372488a7d6cd6f01961724a1182a504ce00cc04888391046491c23d873e9f030a94790c03303a2099c8b1873f107211ec9294a558d4a11b210ecd572c2e366a06ac0bd1981032e0658e191db9032e52a926301aa032c2e480891c3219347f1901f25e24e34983883710663cf486288bf2d8a1d8c7c086828197032c93140d580663eb41608e191e42173c36f84bb01123864326849101aa0874293828d0d061d8c93581391d953eb601984970b721cfc12d80d49e43407c78e902a9c5b44a49784d7f893651849e693bc94ab386480c80bd1c32359c52a8d251c9a57ec79e4a55aa12) (ReplayFast.packedGroup 6 0x184163872b01d60564045917b0c9a4bd492081130a8230ec0e28a6b2b86017ca4f41c5858e2692075c72b00c212cc05e82c704a21fdc07581c507d6535c97a99d52eb643ac23143eb8eea14fc2f840eb80c212cc05e82c704a21fdc1f581b9085a0d2c1ab8207263a452c97a836f01d627c62318171134b269470a9868934b3b64af1807488c76244231472b80c212cc05e82c704a21fdc4d289f103960564326872a93e30564045864d021e3e1a4c3ceb91db2578c543898693db022ca6b41e193ee27b44ff8a07140a27bc3ef81e0934b018425980bd058e09443fb81cd03862694c4881710be12696163894725ea16642f847f7886224640ad89f7128e18347bf87ab140e0e3c4f98725140a1f7c7d147ab8cfe44841034251858e09440ac8b8b151d094616384b300c22a3c5bc894704a11dd608e811f07423752395d2410be10b1e1638583a5320182163c2c70db602f4259864d0e560d64a8385828e5702f436d82c713e212cc326872b036a10548568b8d0fee18da395c061017a1b6c16389f10c9a60543958159037a06bc04587750f0229a23bac6db2902207c40d87250f661eac6ea983e8e57018405e86db058e27c4c0a84b30c9a2e343c08775134a37540bd872b039216845c98a9b2936535c71d4b938db612cc3ba8061058e02f44f8981529da42fc54d8b8f8a8a138c945472b836e046cc48872a951f193434149f19232056c90c90bb0e57319c76142c780c24a6416346bb87161caa163cb8d058e0564045878109661934030981525661242163c2c7171a1b6c05e84b30c9a2a3c0e681c50fee42244f886ba951f0b1c5c686db096619343fa880d21121aec0e180bd13e32a3c8b242c7971a1dd436d87c5017a12cc03081df0c9a24640ad82c72a0e160c1ad834d06a628144f989f706260ddc0bd89f4858f1b6c50189470f026054259864d13da3b0c63382dd22ae1fdc90b89f1263a42241f482c7153638ec6a44b8d8c9a51fa303c60718c2315c1c18c8697170184259808b04a31d4c1284b79a2ba35ba566c019004e082254dc64d0f021dd4959817b2fe92a3e04484b30ea619347c38061302a09443c090c3251529ae045864d03de04447c3473381166054326873314d34acc7c34a67b0fe00aa510d1372bb20daa3f0d9730fc232d43f48c7e8fc31f8c3f087db18f9287e7668eb92bc61b5465849b197262e2c5c7837d1719268e877894f22c223724cdcacd33a6625c5454995838a650c0e6446393ea28145038463141126264fa8a05140e0d0c4fb4987988230fc3ef8c2090db21b4cba8c0692db0fe4ce648eb8966140429d846d0d4616ca46ecec904be3b62101c83d0405218e29e971481d712cc35180eb08d9216625986a3202d1ee61b287b88fbb2a6c54c87c715390e5e50387dd13f90e0676c8397070120f664098d9196a1f3463e420384063b623dcced90f535f945664755a43e4a7440b438b87160dfca5b438b94ce0e2c53746b98d725f8463446b98d720e3c1c18c5e8d73313c1be8c548d6b2a2454587cf151d18de84482c70d75181e6288c5d06ee31aa1b2ca6906ca0df41c78a668b0766bc2c1824a870327cc1c089f48b430fe41fa86ba8b074204ce143978b060e5c6f34583827204b47ab45578c4a0182065c4b301951546959811c89d7009c10243d58f62179c40e43cf819a43fc65787d318f50e5e0988d8a857f26244c3851912d9032e0308289019505a60b48c1b17a231641bf8c628407080c15f8c5b071631fa15fc39707263152101cc1918820e3c610416987f632ec60d40cb8dbe0afc9d083ed061502f6980806180c2386476d80cb02d2021c97a85370c9a598405e8297029e1e4cc02820306e6080c19483e722460f42101c3cf079a0d2c89140bd80c202f467580611d9a032c0b483d50c9a5984043986d09d626540b480cb07aa13ac030820289d7032c0308ecd017a05a41ea8927048e021c97a85350a6e1934b308d3326b2675422894e31a5e10c490284f7064a2de222fc2a908bd080e75e90951c0905a605e806119d605a40308ead0196181c5358061017a266c4938247010e4bd4cea80611d9a080c84a8ebc88c355dc63c94e28407080c70b445f80861294653883d014d018670c80611dc1042612f810880c33acc05e8cf1019601845e480cb010e4bd432680612cc202f41ea845f33aa12cc12385350a6e61b423084eb007a4d64226845122d208c484a8e6b1c3639cc2e2836317b913ae84a8e4288c30f54761445f8196021c97a864d00c25984cea80bd07aa091c29a853730da34cc01e9359089a11442fb92050132096c230823108bd11862188eb91d923cb47fa8f770b8a2e5a22fc4311dfe117c7bf8e791f460d8c2028bd888bf171c3068bd922b61b54ca943d5810e4bd4259986d0c9a1b7c14798ab31064abc31998fe86771e3c34441e58ebe0db2030c0611d6505a60b480ca80c3032c0308169852e439a030c06102d2386405e8ce882d3032c0f2833b00c238641ea8e1900c205a472643d5a12a3f8a19dc64d010e12dc24881ff0dbe0a3c2a841e582d2018470c899b03ca3f7c84a8e4883cb00c40f296191182302c3fe89a283cb392c84a8fe082d3032c01e816900c2021c05e847711d505a603080bd1c3234940658061017a38640b481e484070d8c51041e5a17e3ffc3aa84bb1fc6))) (q (ReplayFast.packedGroup 6 0x94c2698150c9a13b4431836b2a0e1cec3929884830f017c065986d004a0184c0a878d030d094602f80cb30da0094030981524ee401c31181878ef613b2065c06100be0d0c065838b309a605425981df0c9a061c3e286db28961144c4187873002160c311820118220dac21592f506ae259c128831312a5061e030805f0686032c1c584b30c9a10c414995b7072619341c5843126d2188c14995b70f26605460884eb25ea0bec0c34393a2fa541c1a990810c250e2e259864d0dbe0a2490092773002620c311842f047a13aa065c0cb00be61340309815096619341c586db08a2620c3c38623052607e410086848717032c1a1805f309a0184c0a84b30c9a08541c592af0112426c88a894b12ae25543068e131cf225040b38f188717018402f821501960d0cc0a864d0716584c395984d25ea42fc84d89571296183473c8d4d128204b4a29438b80c26134c0a862318224bd485f909b129625a44ab860d12820e3c1c989530402253a10ac05f26fe0182065c05f309a0184c0a84b30c9a1b7c144920124ee401c51098830196188c3bd92af0f7e1cec8b0830f129e08540fd838a86870d0c03085570d6a017c326927708a26054259840d0ef64abc33f90f701121ccec008636881b017c030900d0aae193402f868300c249dc9b48451068643bc35a9815182244f48a592f4868701842ab86b500be6134326936924ee11440c983432a0e1ccc3c6911508191cce1a1832900be155c228874300c249dca8386b50c9a4da40c9900d0e4b018402f984d302a304420692f520fa56e44c58951129a255c16d8ec8868701842ab86b500be19349b484510326605439281f521ca0d0c395d00d18210d0ec26836b0cb24bd44b3895512ae254c1a1837712d23b6433f941501d51c9603085570d6a017cc26864d26d20dac93b845103264034206c06100be605432c8c110e764bd44b38955129a255c206834312c619fc4b446b580c2017c326936924ee1144c0a84b30d120edc9578019004e0824a839415134513aec0a834b18224bd400c84ea8d0b288460892f504a24f5c75c405f80c24a6402f45aba9ba2c822c1c2930c9a1c9434343c380ae4eac846808086770b9476441b581ce01cca32908c817b32bc0da8cb080bf018402f8293302a193419d80bd0b56155c97483b70d121e3c3be86850b060f0a342c70d0a0214ec3e48f8704962b321e1c64d00c20a4c344877d0f1e1a14983981506321c34a18853b11d63e1c1e1859f22c101c603886b50fc61fa456446b595161f6c54645ab8676018402f8293302a19342ab86850d121e3c3be870d0966140429d85ab1f0e16a400f88588b070d4ca3543b7922a439410342d994860b6452c433b817a0cec030805f0526568c259864d0aae1a243be83b721ee081c1a985828677018402f82932b4617c419d806100be0a4c32686b50aae1a243be8b8f0787193403082930d12568c7c38019004e021c10683910786251a19dc06100be0a4cc0a864d01164bd42a085432566551c19d46b5817a018402f82932b4619342ab86890f1e1df435a872b171e4bd21fec3fd2fca62543f58aca8e57006401389b70412541ca0a4725acee18da35ac9152302081a2c2d9af0a11160ea8399af0496420410c86be88c7281c50287db14050fb6ae3881687231614747436f87220dba1f5cac3158e1f1c56243a1996632c43e68c7a86f710741e483f30eb60dea1c8c385158e1f2c56243858fce1f54565437b883a5032171c2e305b228721b7d0911579017e030809d00bd0b5602b8037010245e40f680d90481061e4a78187129a0b544a842c7951229e41be8ac484a325544a9838312d1017e030862500bd08be00d96ec83d707ac1178391070a29ba117ca3906f628ea0f5c9f513de0de44fb41e196ee2e1c1738b7e838b3b3475c8ed92bc61b5450f8caf036b1f1c659416b824605ac0b7824080bf160c03082c700be27b4259875327bd03ae35a80eb0fd21f5c56540eb95861f4c563405f93da1934075815900be044c7c3405f81d6056405e82c700be4394a8390ef13da0184259864d0d1219340fa924106ca67344cd8ed881d702f4163805f21ca43bc4f680610cb206d44cd913701d662449368988836b3b64be081b513ee281c0fa838f13e503ae872950721de12cc03080eb023e50dcb4399cd03ea266c1b28ed8836b3b64be089f7140e0e4c4f740eb80c21934344950721de12cc0fa92f506ca045c9bb8ed903d6269c4cd4071958a2b0c3ef8a8880bf02f44f682c70966018412887f700be437c3d580eb00e206d4795822f06620fb41f3807308c6375408d40eb858e017c86f80eb02b2022c12892f50226193492080bd00c2017c25982c70fee06f40e2927125150716259931d0f721ccc3518f3881d7017c03084b3017a0b1c12887f701d65a1c10392c30e4a0784c48811d024206dc0b891370f525f044c340eb80be018425980bd058e09443fb81930cb203acc4890df128e2624cea92f481d7094403084b3017a0b1c3fb864d2482555c128808b25ea02f4030805f09660b1c3fb816f06de045c9bb80eb069e4c3c0f740eb80c212cc05e82c704a21fdc02f81b721be27c202fc25100c21cac02f867f27d1017e3958061096602f416382510fee03ac0ac81b1038a017c39e872325150716b43820725860e84091405f817a) (q (ReplayFast.packedGroup 6 0x669479b450d810e57bc28694e303e2036250fc0392cd663ec91f4a0582de538a4ffd54b04590d9e2f6878b338905be3829908823f05bc1b3811e933b0a744ce498b9316374a4c4c9891ad126deafa964121ce47044db872a93e303944f249ed81ca21524dbc1f90a05148e07285c30a45269602186fc93475ce4aff49958a5250424c9c6c70c862594af6498b8c323952472c8e52ca1262670284a50c31110e64784430101261e27a8981b0b247f4c3c4969a1e252124aace6b12a7126c30c494f8072015c238925529fa45e24a6c471152d25060638ede921b4dbc992490bb236461a46ec2430c32392a43fc6d310c717cc6808ab890a70b2c62447f7a4364d4c2ae47eb809204dc2018bad2a351f863c5900d007e1084ae894910bda14dc29a8c11103e47ac0ec87d3ab8e440c10547d1908e2eba3b8c79d22123e2236ac27b0c925c7c154970b1fad085e3d185c1042d02f6a8a96a280f3590439595f480e3017c3e2807122b201e4b3786d5018e017c03880bd121a15b4afa9028817b1b5402f807100f202f4486856d2516091c7fd87c914591b5603c86d480e3017c03c87c50fa201c41f543a18f8a32c410b83a10f8e43ac6574079817a017c03c47498c4a4a2cae18206817b02f43b887488f9f188434140bd817a1e8c3e747d18f8a017cb0590d70e3e1d0c39d98e1296a63f4222832d06561c1400b84770a12532c23642178f8a32ccb969159042d1f3e36487c500be1f3c8ac8ac68f9f017c36487c50f9e2b1c038d72d00e11f3ea1e8ac687431f141d08217a87a1f8205ec0bd092e1714063928f00be40246f99029042e350c017855184d61cfa05ec5510ee21f1402f828d17ca17143e785f70179154602f85510f9f1dc43e285c501d11dc602f86c91e1102f614687932d821f142ba80bd10a60e823a8d9610f761d6424847498f8a17dc36ac5c515711a6e23c926a8d175a2403b439385560e4a311c4ff195902be3e095dd02ee02ba03bc07708590e4e32583932b31187602198ae8b5709ac9dc45518f8a1e4cb52814d051a1074b619961122a636a1cbc64b056a4b641c9c90b0d350b6602182b5292d095e195832905a20c320e2cbe3186e303a0b5c079072e3faa039c09d00e5040e6df85aa80e7095c0e2807305b21e4c46e816b2532040c1c941f5a70e12420e2c073038a05ac0fa805f22b20e14228c56d25150716039816b03ea017c0e241f583ea457c22841f5806e1a04b3390a9122a07d21e7ced12d3a3cca066c0cd079e15443f587d9197915461e780cd19121f4464243978d96410a0b5c07305b21e4c3bd825700be0b2c8ac803f0c4a4a2c3f384f50ae615b41c28ec925c619e40b5915721da43bc3b892be82d705ac0e68381af2643d21b7c13f304d0b6603982d9052643a4a7c928a85b3095c02f82cb00e645643f385f1070a3b2470a82d91571047e09f811e84af095c16ec2890c4a4a2c27a92e285b731b464e87d3193d095e02f807322b24a2c3f382891b5a1d44930841d036a3c2a0e2d159038906d670a85f1079d05ae16f816b222e0b720b5ca8905b6297a039c0730c4a4a2c27a900d25ca1a0a039c05f036a5cb403987e70be20e140b541f596de5a220f9c2890e9107162f88384836b01cc02f87e70c4a1a0ccb098db02d740ac081c0c7208901e636a86c91ff501ce04e87cf00be1fdcb9690eb04ae015c03c82892d1238542f8842d038a0cc41f3807303ea61a2039c03700f601ccc34407984ae00dc02b805f0f9e1fdc87596650d165b04c6296890be2040c11f964500f210b423683e7135a05ac0ac41038d16188c30e803700be5cb43e7810300f600a40f981bb225a06d42a883e7072e0e0212bc05f0f9e1fdc875874904b60a24b9683fb06de3b24831904520da39cc6a284970d9a010c12b436f86de2de4a62485996ae00ac8998760872f62441cb482183ca0dac04584908fef1d24144805f05961f9c0388ec9208a41b473986cd055a297a3f3d60b25151f3e149874886df06fc1b7433b8fc60cea2c1c5831db90e163e7838515861f4456347cf957e2aec3e78ab88fbf12149bb47db890a63fa0d2c27903491f5e133899289fb023427e47d58476502238dc535260908d638d82348f9364546a147ab8a662e7207fc0ff2d4d0ede86b83b68f3314e4ab5478faec2017a121c49504851aa6043869f0dc212ec35499ef23f11df632c972e8eeb098c43f475b8112481239ec05f25951cae21e95928e4b447cab446df86665afa357c4870d5d1b6e1348a7e8d6b53b46294685805e33a2309c1bd010518369eb8ec885bb0b745294191a49e06422c1d8ef1acd01e6218835300f226522abc027041513b638187070f3113ae3bd92be88a300dc48a90a9263a0d7403d405f9c32017c770442fa15e3752206c1792e1d0e4e80a8dd11d92394c154914110410e2e0968e8085f7375417d43579b6226047ef43439492292c3e38a4c85f7046cc484215953a0854c6c8c6e84a30c641e44215993632643e38c9680c3141c483405f80c24a6402f4187810e02241548d5a82075a2401b92de8197040c6cc85c11b41017e10a805f019661b412880270032009403098150c9a061c9bf913310c613b431184512fba10c499d842c842b017c0658187042a1b6cbf8421580be01848068251042a017c065986d12ae18340308187004e) (ReplayFast.packedGroup 6 0x381425099a487ab3af41ea8d688c0f206c40f907d2b8e181a1eac00f07aa4bac702805f0c6d0f561ea8ebc909310842f3865a8fef1dbc21b852d276e212445488cf0fed2a1e3b198ca88b3179c2388459275642343d5891a87ab0f546b444598f62015c2f38471326a45e49d594270a0a3dba1eacef3001e0f5431b84588cb705c432ac13f039118de2de8ef087ab3bbc1ea800f0cb6015c3d884b725d600e42388fd922f218cc818933b138a18dc22386550fdd196e975865b084247643c580bc8cb74bac4c58e051d9a09ec32d809293173b348ef94508cb720c48458839104609ec8ef83e320163cdc32d88a487ab003c3d885e713162a1c21083d523b2509c3c28c0332692a1e7668277001e262c14f84711479262e8ef92eb1316396c8088f49025e4a524c5c45933423b6a22cd2eb1cb10f8e3d885e709420f8c049815d1062116448f40bda0663f9c8058e550942262a007c0bd136e003a415c64b055654aa007cec30276017c4738eed017a35ec77b8035013a4be40a490cf04b60494c338a7f1da61b344158e8106ce11f4007482b886e192c415862d1d0d003e32582ab191a48cc7dc8f1f001e49d21b3c52d0a523cea05ec13b00be01e4931813b1dda0d9c54380bd1d912a1e02f807900be239c5408a7f818e3b9253bc0c71dc10d9e776813b018e29bc77040bd8bda1e1c1b38693017a4f6cc2d929a94df00e423895f52c82015c31084f909c228ec24484668c735594cf3863894d7031c773487f893660422dec2ad094e192c130972b1b4e20fc43f440187960f34149832287c74e8c04941a99fda031c7f2404d83e2538a025c4a50b7a14a4a93804b119e190cc90404b82ca14a4a938137119e236484788b932422184985804b0152164432381a9009a50cc1f1840094d3176c75e4a15818e3eaa4dac5bf132709bc39f413b82763b0a07ec4972a8222fc07e8e7c890b1214ae84871ac8211c401c974f247e12242fe8fd88bb7031c75d422d827214a44968fdd0b6e08b446788d9114e46fc43892d686af031c75c8fdf06ae1dbc2ed42418da6534a01bc03704820f0a4bdd4e51062329249cc0c71a9d23f614e8fb1079922c624e88b091bf35ec6b44853855a214a43fc001216d163e2c784fb0d3106460c881ca8fa31f44897421d843a333a38dc4970b7214a4aa098d3117e001c9c14311894a0c422c4c0c71dc5161eb308653096614e4043959f201a4df4c2c871a8a47017425a94632eba5cd48fd43bd877a046a286c2ad18890f6e26288bd211e22fc437883307b609848494311805e24e209dc13b1e0d0bae2df8efe82773bb477f8523062204ec286858705d635ec74f80c70b8e1182175cd7b1d3e1b4ca4388c710c2031c2e392f92ab655541758ab904b615bca71860b11be40048fb8f408b0f053c97c454db2ca38aa286ceed10fe04ec2918eff1dda3f4c3698863007a48bc873850d0da6125c4b28aad0b7e51cc55c88bf036628542c493828a470c444db813a89bb031c76543119dda3bfc09d831109b9140ec8b94e289bb1b4c24b85bf28e622fc0cf84dc88c36594726431182760c445e5813b06223bb477f8fd30da6091c68085f3136a3014cab86490c590c461888eed1dfe16fccb28e0a862304ec23085031dfe3bb42df8e9f04c6125ca3988c51c72231c43095230c16538c27788bf033e567c25a86d30a9a23f4076852308060c44b8e82a522d605740d580e519e9148e24b94731182232446288e3117e339c369849701ca148c804897b0b0d23f6806808722d2538c305861f0cce3044b9045039dda21fc230c13b1dda1b4c77f922f2a8634cc55c8461178104ee776850302761a160638d66827704ec342894f00f1140e3428eed0da63bfc24b80c711fa140c74f85c7129b511c755450391fa04ec281807891fb3bb4063868502761b4c77f849711fa3a7c2e398d3000264dc7018e9f0da6521c45f827b092e171cc6980072c52031c76e894d0da6521c45f883310de031c83c8ee4929b00e4cf948fd84f63bb409d86d32382291c0fc96408d0b3bb434286d3053a1dcc52346859dfe3bb409d8685149a1b4c0638dd10b7e522445e88fd32ca353a47ed7831572373c2f689931b8d1a16369894c82773bb409d86851982357c36988fc8d0b3bb409d80c70da63bfc3428a690bee5cea342c4971d3e171c34298d294d33bb409d86d310c609ec52389631dfe29a42df8ab904f6125c2df9473117e20cc0498125109a634c0018ce12ede337c535972b19e929ae29c84b3053e1e2c8b4857a827704ec6ba8eff149a3bb209dceed1dfe04ec53586d3048e29245164a6b892e29a42df86d3288e338a534c4972405294e9a6995882773bb43698eff027617b43f085bf04c60a7c61e413b9dda3bfc52985b50276378424b86d30b6a51cc45f852912ca4e0a09dc49728e622fc419827b0126064c369813b2a2d294e7768eff149a35ac24b86d30b7214a44da9380949b125c36984c3117e064c13d998b277204ee003813a94974bc47574a49b22a333a51dc05709ca13845d2802a86cf17b40a6842106ce5244ad781cc9473091c50d406380c600aa358c74f0ee11186aa88087007e587425a805d245e439ca1190ad3112550c0d8817308c207c401589ad018211b438486b114ed1186043957708c229dc35987c293ff04e44ff4a21a016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9403e81a314de1bcc007421b88e2015c235821b2be9068e03e800f00be01dc4db8871019a00dc14f847123820314c48815917010316238805722f226b404581fd2c81009623889c52bea1cacafa84f509ee4ebc02b8039001e12cc03b8fd90bda1a7431986a326fa1c3401280270eee1d8442c8715103100de238805722f212cc28287ab2b5a00da057c1a3316901f600786c100fa1bcc77680af1af601dc2f687872cb603140638ecb018e126c13c8dcf2e36130a13cc0c7093606d613b838b331502be007807d0de63bb405780c59c32380a057c0c71d96031c36080af30ce027487394a10cfa19fc165860729c6293c531843507060dc452840af818a031c05740c5818e09dc1ea8ee48187031c72485c9036902be6e7971b2a6101f603e80af072602bc00786c100be031413c8e0d1c02439c12d922f024a030c703427980be01f40578939018b031c1da8ee281871dbc2e480c2815f01f446f805f1dde3b3403e800f0d82017c0628279074202bc72a8d5130ce669470b43a184f23714c338a20815f01f47668d6930ce02bc89f8f42817b211cbfc407d80be01f42c480c712a6380a03ec00f00ee02f402f8eef1d9a017c130808d0d8203141d0898b00f90e862f68093107226f430c8e47086e0e843b1965b3066385c2418e5687431b04b8f40bd80be023405e8ecd04c2003c03b86c10272024c41888a707423de424089ff0b6e3bac70283e31db50e8602f8e5b20220f8c8cb903a872735ec342438584b642aa12fc49710fd07de1558e7082d7323c29b97a081d3031c76e40e78c565b2a066c2631fb65c9a057c2790c6d01ee3d1839280ef1be402f86f6801f033402f8079001e176c75e800f81ce01ec0289689019a003c3e287e725d6017c057816b01d203ac298807680f7033402f807b01ce4bac45a800f00e205ac97587c5018e03a42ea8fb91af6511c34241b5818e13246a799eb1ca1039e03d80cd00be003c0b581b480f7033402f800f0f8a05ac07381f700f614c476684051c0a01443458a8880f703340fb8039001e1f14c7080e700be05ac72c805125d602bc1c283eb01d61e4c87681c125da01ea0fbc0e7019a017c007816b0f8a3964074d2eb1c2a03a2073c0a1019a017c00782cb01cd06d606382cb14be181c1558e5081cf3bc415686cb14bd033678380cd136e29a424980cd1af6003c3e295510f3626dc91786d101ce2b143b3845881cf1b443e28ecd0ed21014643917b2062172c65840cd8926033407381f7036a176a0fbcebd036b033424981b501cf015c23892552c8257d4073872b22f2444c99d8036836b097c3b1800f0da200e43e2849331c207dc97581b507d5097e776800f00721f1424998e1074224b497581b508c21a14368827b04be2b12230c49307420144b44800f0f8a4bac0da803931c201dc07543a1892607dc23891c12c8207e41318a3c83ef3bb400785d503ed097e52383bb01d506d6bc180ae819b003c06681b50ece3fc20dac00f0f8a097c3678ac5036a03342ed825f9d7a03362498039001e1f1436880cd04be1d8c3b384c70742015c23885d508c22ae21d0c00f0f8a1b442ea84bf25d617c4bc183a0897f031c54644618f8a17c41f584b10b36119a12fc00f0f8a097c0da86d484bf003c3e280cd0da217544c481f7818e11820dad5f50e5210d43ca40cd801e03343b39030819b097c00786d10f8a1b54af08263097e01449758e150be230f4a9b83c5036a03340fb80ae897f12fc00746d58da22b12263d0df122a439486b94b8897f1b446eb86d51cb1097e00786d104bd124e7e984c68187030c24984812af612fa22cc6cf018e1162263c8091b72003c4298809133a3a9cb20860b0d9e503c41c8833137a22fca8884c6933b214c4048a15001e214c404803305021b3c063940f10665edc45f8e3329124bac7f04989a5d603a2429cebd1013003c404885333565d3a429c6d1133a5d3a404d2631dda003c368827b133a2024ba7882b818e3aaa404d2f1106622fc36891848a1b126c24b8d54819b1f144049537282a033222ccac50ed23ff212fc7c51d9a1e6cbdd407d93123baa007c25f00fa26dc535845900fa097c00792eb136e109a22ccec3001e097c03e89b725d6031c286805f0596116452f8607855a3b92286c0c70bce35ec5ca8ab90b920ed480d4427818e380a20ac6cd1ce10b3e2108eb880fb097c167807d1aea3b2402f99ed1e2101f612f82cf00be01e42ed82cf00be01e4007825f059e017c06380390bce4bac22c850d105617246e396730a664f143c392e727b636f4b2d86070d06105421381bb087a01f2415cdcf10a6353a286c25f059e017ccf68a7e88b31b3481442cf9d86097c007882b0b123c3c25884711fb21eac97584592b5a0b3c70696f30a1a3c32415c25f001e2a6c3428ac325d620aa561c4b108e21eac7ec92eb2b5a11641678ac3076a354caf289c52bea1cb42fe90d9247a0a7cb6c4ac3a5d6355c36984590bce172462482ad1be52a6e007825f12a64bac7054a97818e4bac701440f8832103c19a4a8f89364332546cdc712a63922415c3b51ab50f56156986284bf3af41ea800f151a00d4797986700be35ec9758ee91d9a097c4154a6788ce55bc533482b9d06381477884a710552a361ea8d7b001e40c477790e704b615f476689b730ce4bac31bcedb1d06) (ReplayFast.packedGroup 6 0x5aeca8182a507c641947ae8625251a5a5c76b43e3aa06586445f8833313e3a321f0c0c7097a3cc481643db818e40a475994ed2846418415285b91e4106d624b85b92ca1012e0258357036a244c8b8816d02c6372c6c28495045a669c9d941b5897a012c1ab917102da05749da81630976017c0448547036a439c2be922f04b604940d981b1060e0f8477f84970a520f6c74443e181661b8cc67939d103d0f6e25e822d1db211dc5d387670cd90f561168ffe836b372c6c281b51bd10c1e3a9999105774434a71404ba2e205b48cd8059276a50bc0b1804b05760c1cc1598ce860f00bc063901f1e7a40ac24b921c8577031c25e805f1f760aec8b1404b818e45c40b693b502c612f402f90211e7e5d24c4f400b8096382c0058d73005e126c2e496250e7e22f4460908f0ffa099c5cd40bb897a3b640388ed080170f54005802f09362d34759400b87aa002c18380ba82733654b1240bb897a017c05d84bd00be010c24d86e32c4a22fc45e88c11066423c3fe91a122da450c09c82a504565fac76a40bb8086126c2a384bd0b925894a7488bf117a0374419908f313e468405281250272057476a841d038e3a2c05d85f0860f0c1c1ea43c38c9209bcbb28da710620a94847931707850f560258d6e817705c429f963523e602fc8f582850a7e047c05d963487871b8c8c643a18b923c8215bc5cf0ece1a6ccfe400b80960f0c00583a107aa5e8c25e805f1ae1002e25e82771c1e174425e805f1ab200bc9fd8135107220d441b883310461ff48dc88bf28c25c6407286f51906489c23d86c1034e002c023804507f60f5c19f822b061e0adc12d825487ab5e8c6b943c38096382c6b78307893600bc13792c8854f27fc23c873e8097012c9478f07007a55641768e0b1d121724b1288bf2366486c769404b80960c1c1d09125054d0c1e0258e0b2f8e3a7a025c04b060e3a3425e805f1d150c1e18383a19d460e4e25e805f1d410c1e15383570086453401e95f3117a2304463908f0ffa2184a4b82a51e1a0a3c04c8ed7024a0394641806f07f6101c11583070dd23c421abc4bd00be3c1a153ce0f097a017c70642779c4e017c714404b9d12012c24d8e0a809709dc0258e9f1c1609e6c858eb280974534143826d0ede192432c803d010e151c7058e9f1e120a9c0258eff01da07fc0728771165109de8a68ed284cb14b4325922904ca208c23e888a8487108ca774239808629c2116c26d334906d629685b9270906a613e990c834700ccc11883910464b6207ed89d01f75ef445e40c5827257e203ed5032bb6508a01bc75f092100963639850801f00942be800f00ee3bb403e8037045a1a1201bc07d1dda00942be868514de003c012857d1dda01f406280770d0a1bcc01b8870818b01f477680250afa003c36080fb00ae24b42388a6f10e21bcc062917909f6358c07e8d53076a378a07ec50d1ada16e4aa088bd117259446a58167076a361a07dc0250afa01f493140c39bda56646d5407d9d86003c03b802501f61bcc7768039018e01f4242949107c2574411684f5091a40a42de8e4d00a24374c4493f50fa901f600780fb0de629bc77680c7001e03ec03b80250afa1b0403e92eb1092160c061849b1c4501f677680c7001e03ec3798077004a15f436088e701fa01f42c18e2281fb031c11c85bf203d03ee776800f00ee0094360805f034606a407d81b5006e03147628ff101fa3b020dac00f004a01dc0d181a901f629a20d4c421029a1e2ca4895d12bca122c29b978309ea17b4b2d81a881f73bb40d1805f001e01dc01286c1048624b401b80c501f6417c24b85bf07b503ee0da80fb12a6398207dd489117e20cc74280fb1c0d06d638d8954818b11c402b9179135a00e406281b48487068cbc18eed018e017c0078077004a15f412191df0b12160c5478a9684873bb402f80c71dc63bb40638a4d11b9068e012857d001e01dc02f81a310e2090c53441a38842068a121ceed018e017cbb4800f004a15f401c86c10486014425d87a7053a43748c4858313de0a940d791af21a5090e77680c700be5da400786c1048609dc54b849b0b9208e213bcfb724623922121c0c70486409c4a085bf018e511c2a64239818e2532116d3af2ba106d6b1b83c2834705343c585ed2cb6068a0d4d1eb257e0724c87893b2201068e47e829d103230c41e8407d827e10843c48625052608e4b4383d1023e554cbba40259d863bb4012892d09ba3bb403e800f00ee17b40d186f30f0e596c012892d25d6239c6bd86c11c3206d46b341a3801e009403e807700a2022401c84bb21ba462435081730922204c0159783097646240b980b3285e17b4caa94b5211a3dbc3ad81cc80fb3b0c012892d25d6003c03e86f311ce1b040d1922f2ab6049433e8eed01d225042dc85290a05068e012892d25d6003c03e88e71dda13743608d6f04ee662c06381391db901f6007802525d624b4360805f00fa09e475c81a903464bac7f38db31fd209b41164279804a017c03e829f0f4e0334c48815913dd01f6bc19620804b09e40128279001e01f453786f280fb003c03b8279136e01f4360805f06ae21c401b83a10726358a1d0c0c523810e4e75c83931c6e3fcc794897b1fdd0e4e7ed8eb91432024c41c8833137a22fcaa088751fed0d5e03e8ebc84f301f453441a3818e0d5c7f0407d80fa)) (q (ReplayFast.packedGroup 6 0x120484788bd08ae1322282c5bf0bae3e6a281c25f098622f48478e8b1e0252ac70644fd898a22f4847802f0086525c9ca956088f3423c45e847909911376ab98574898f55cc2bc44bf84be12f42f88e63008632dca74421d899222f4847821d1bd1124e24991a0892b1ba43494493825a1bec73d448d8b7e35b2071c0e31eda17147b4448584d6400a241c4c9117a423c6f982d91aad12066a982d91bc911f62df905e88f316fc6f544618b7e413a22bc5bf1e490a9e1f7831a801358d41534003800600249fe43fb807a022404d80b32b1a077401580c124ae28120eec1dd32aa1d1a026c03d135a142401584e1009909169b784b500ba0224164832b2e6d045e01e81170216043c0158491220a19bc236911129c5045e01e99bb01320914339802b022e12421f6c0e51d250f46a839206858f636c7644173896a01740449423215a62240b994632eba0cac23689ad04450ae625a805d256a05b409f936f057250e486d82252de2046c00d99e6857312d402e846d135a14242a0811c8017002c7614265854a05748c642599a0a08b468f40fd807a026c856805d2336244c04480fc836b14b466f41999a0e14b40cc400b801633c20ccc54719a23b5468384fd0c9609ac1b1847d3171041e68f88a11d6503163258ba0808f0a343c486e907da0f42005c54700161a3453b80470112017425a80c521ce00f4489928f0516508c856809b05ea0bcc0cc8307020e03f687d810b01fa00aa083c1070d8a0b1c4b293cf1e65041e24c8ed51ebe099475940c58016011c53b8107018900de3ae8036820f29dc0238107036a12f499e844f04b2357a0dac1b5008e29dc1fd85d1097a29dc02381b5020e03b4346854705710fee08390ad0302627473c88bf1066627c6af42b9896a0174a1190ad2d1e0ae4388815313fa27242fc859d2f72115cbab41b594ee011c08383fb097a4cf4856815d036a3a7222bd0d908d90fee25e8a77008e041c2a385f31a0212d402e80890d1a42b407689df2f72115c1fd8d4888af151c25e81071a0217cc25a805d215a05f4a1182b931120224346989d117e115c23690d928725d5c38198fb0e7652cc55044578a8e340425e85f312c2126434685090b461c14384870b09c212443e194391542190455f8ab7111a147c348854b1576218c55e88050e750dae1e3834f0399041ea7696bb065a151c346950328460cfc284870b0e1242b42d184b50112041c32c865709210cfe25a805d011211b4a1c98d527b9041e34694ed2d76540c02e96af215a0574196849909f626b428485a30e0a1c2438584e10f86115c083833f06d65182083c54729da5aeca81805d28460cac196841d096a022425e928b092250e47a3987d091e1104bab8e150be21cec260896107fa22fc0838e8e88af53b4346805d2d5e5aec19685090e121f0c270870b0e0a42b42d189ad0a8e508c195841d096a022425e8d7125161244a1c8f470c8261f424784412eae38542f8873b157e2adc4b083fd0d2218b4831440d89224a2c192838d871a19e44d841b58d8a550446288bd11c622e434c84fb03690dae45f88bd106622e48d081b51bd501163108044818b031424c836b215a51840ae85471232126432588bf117a20cc8d691a11ab90fee19980d708da18eca6593dc86d703142a3891902b612f485681811a02115a18dc36d0eba2082122c029220a09149994279865a0cac7a340fd896a0174a1190ad057205f47a340c5aa060174b57836b2d76108ca7680890932151cc4881591292031476893492f1d03164fb89f5065a07ac1bb837d13e667fc503831b03de0a24a5e879c808f382c062823901fa126413c8f9f008e4f4213cc03d2cb2049413c928b09de3a7c2e88e1d108e0b6213cc2791d3d0f8602183df9d6662bc7bf413980623ac207ec57d21ce4a3c14380fd1da9031606283e081fb010cc578eb2818b04e424c80fd018a3802158ca7d1d6504e653b844f0272096411c8d4a84b31b143218499005e09bcbb28fd7238e20e441888330eda1d944de88e3104622fc26295410a92004c21d843904aa096444e88b3056224fc47a83df0c621a5a09cc13907c303f46ab413982720f845398e0a87c300bc24c868d0d8203f47a287890b9207ccc14873e827300bc1f081df027239ba1f0c3e101fa35621f0c5c9005e126407e95bd1c5d0cfe0978e8a856f192c6268de8854f05e4aa28021272212e429f8337307e44dc384840c8097642c4154047a7aa0b62022d2e51f19002e005804b07f611841f080451f4217440728df321ce00f404d828b215a04940ae81a710ba46e48d988c327a234ac804404580960f840178ea30ba24fec09a8835106e0adc3fe91b901ca489c37a8c83054e069c19f8047008a0f5c88342a785060a9a1f0c3e11d464fec41988bf2d265182230ca7f07f7002c0b1800b0096151c1fd846123c21a12230ce9f207e151c25e868521f617cc076985e87f7002c0258e9f207e0b0401793fb026a0f8e41a88370ffa46e41edc0e50dea530c0d3404b8a8e012c1ed83e307f635cc22cd4230572540c85694ed096a0174044803d122648bc996802b30fe495c23690d929c50fee6b9857d05da3b9424a8e8d045a3b5a1f1c3db07c335cc9478f0c87b70f6c53f94ed215a540c0ae8f03005e125c7b086492eca04bcbd543db87b600bc1f094ed2846) (q (ReplayFast.packedGroup 6 0x564206422fa0b63f2cc03909d22c5029625a805d011208bcb4f8ef9007e215c052422f9ad6415ca768eaf1f22126401794f281f718949458289007e5aeca819423047a0cfc21a860e814b0a249458625310a1ebc882953c80e701cc01780a501f64144110d1292ec903ee01794ed1f2a175cbb28833117e2e7c26440a5a77e01ce25e8de5267a365ca7695031bbe360429790ad02ba377c362849908ae522446288bd11c622e42c74047808e109c039868514fe031c25e80a51e623b8a052c0c714fa3aaa039c0fb0d09011e023800b1ade02940398e071c1e14cc01784b109323834110825b303a00fc806862523a665fc97284912c3e49745bd894684434ee439f84251e89084671385d708b501ce0058047014a35bc77b8f09056201cc01780ffaa663a7a039c0731e0d037e01795331f2102966b7831f1ade037c07f8211014a09bc15740a589621b14021849b0cb200bc25e96092d025584a0d88bd04b608ac152908f060a0c2405286ef02ba20048ca42119e121784806803f0d8a010c24d802f2d0255d4ab0941b0a9e096c20e8411084644f411582a501ba4c3c110822f12bd03fe07f95b504210abe0ce8fa0842300bca998ea281ff03fc021849b04de458c418908f30ee0a941379163106622fc32c84c3256e1b04367822b1e22579421495d281ff1784362849b06d21074aba40df9ade126c0178b9f01bd038613792b710aa19246d382b3055e0d14070886880e7178401f828925161894d0482dd27b649741818237047a072449881cc808f011c34280c700e603ec9df8e5081f7031cada8ee480e71a1406384bd00e6393c7258f31042238aa039c68500e6031c25e902120463cc453e8fb880e71a14063802f04be12f42df8073205a3cc4ade8fbc80e71a1412f82e904be03ec26240478016011c07f8073063f4efc707407381fe01cc12f837b1e060c7cb0497e91d390c7e1f08ed1083a1b1432c84bd063e55d42f686ee87c31b1401796d686f7097c33282e98d8200bc5be85bf05d10da6362802f27721d341418ea8863f010c01793b92abe506c13ec25b272903fe6a580ff14e635ca07fc6c51ae501ce5cf8072819716fc65f407380e600bc12f80de80e7354c11c8de4808f011c039827d097a1b040658d71005e1b0412f8e6f08fa1cfc12d80fe81970a3429896a52d521e4c317865127b6594c49a814d0bee0a3420f97e70196576c1e4427d8d82097c13e831e81ff03fc260431f9bc600bc8278e6508c20ba45be427d851a1b0412f831f04fa130218fc28d097a16d46808e15083a1e2440f881b2b8e0dea13ece631bc21b0407f4073808e0da418f80731daa00bc12f847d0aa103fe46087fd117a423c0178d0e80e71b0416e825f09023d1402186c1017600bc75986fb04fa20c4419873f211e22fc2da819d014a057407f848509060504b67977d00e503fe1f080fe890b596c241c8672d623c22240c02f084a53641efc787084a1a1cb6093db0af6093e092824e863f35c436084810f0e07cc6ab80430906096c24283df091a0c7a1efc04307be36bc6f68d9f00624c421efc3df1bd24c64759431f885217b440d881f250a0c7c35c44859b4a221c6e144838d8212043c381f3092a1a1cb60848327b6432a241c4831bda4d3c6cf448380860f7c9a78de889031b04038c4bd1bd201c46fa43699cc637841b4848522c50da6418908f30ee0ad482b4073906a1ff4418908f008632dc8d5404780e60da40238d7108f3141422dc02f2f7253247064369808e41546b884bd0a06497c377847d04be00bc9dc825b09fa3832065d5cb224634fc1824047808e097c25e80cb03d6049441d8d6e83d71e4c14686d70bee131a065c793051a097c0a680cb098e16d426288bf117a20cc847916303d6474c8068625043907aec0e9877056a53d20d4d65306d213dc27a935924e5032e0a68793090616d426340479bc20a3412f84bd098622fc45e8833211e468409280470be6340443186e91efa2afc0658ef50f46212c7ca40cba0a63e5cb0b8e68808f0a3425e841d0352011c70a80ca83534a147be87890799032e20e8047097d01ce03980cb1daa00bc12f85aa819735646fb847905b101ce06581eb035201cc017825f097a116c24084258b6a1ba4212929b27b64b7222dc02f04be1fb4b4141a980e600bc12f84bd08b612042da87870dd21094990958281c712f407181a92bc5116e29c808b04be12f426288bf1066458c12d93c723a640349608625291617dc10e845b157101ce017825f097a01cc27584810dd21094ac0981e810b12f4af18085092513ae0179683098a049445f88bd118220cc84787fd22c6096c9e391d3201a4a2c3128b7b008602948d58ca7043a057406e822b0ada1d240e34073805e097c25e81410a724b9c03984818b56578a039c1410a724b9c045825f097a131445f883322c6096c9e392c10c4a01cc240845b8ce2124422d84ea89031e6427b84f5043907ae0f580ca843b4b9434441eb84be00bc24293b88197120428681eb043a032c9c9854a83d7120c2a584bd007e0a249458625092a01ccaf193db34121a2492e8303222a07aa2a5c5bf1da237b46aa861d1b551526608857a8a1b143424185bf2ddd143624085390282120c2da94052cb613d43bd930300524d64a3384f509ee14e404593db0e1a124422d98928903) (ReplayFast.packedGroup 6 0x294143959d01bd02960528e0e80fb00f403e828724b2567409280cb2c12231c4308e09244a37e2065c6c5008664dcb0488bd211e4d44743407d80fa382a052c0432a6664ec0188fd080fb1b140219937027254ca001c03d014a376c07680cb00fa0a1cace800301bf383c24d9655117a2e247464003807a12c4143959d24b2049406594a304721264b0488c710c222fc42685d701ca000c0d68df91c02101c70885df02022c841bc8b3a80fb037c03e80e180623ada06fd609117a423c16c8e0a819700f46ed8ea3047237ea052c0a51df500565cf90e7050e029473380151f990296b0488bd211e0b64731407daa66383a023c047014a35bc00580cb01be0b0406380e123763a7c25e805f018e00bc03e94be81c33a7c01780e1030214fc82480210082047437a8125265d03860638183033a60e40ae80e11d3d067604484bd2092005c909969083073a7c063802f0e32175c1f191a081bf12f400580471ade029406582c100be45ac06f819d2f0a12f402f82c122d6067428284bb011200bc39f84c1117e20cc8d0812512b608440998ed5306214e424881eb0305084609284bb0112017c7c98539092260bc44981eb8ca64034c2c85492f0215da0cec15d097a017c0c083933082038607285d72271037e02380a5001635bc06580e101be125c77f40df805e037c4da8f9881c720cc8cf40e1858200bc74f9765106a20dc3fe91b922d6060401785d730aa0f6a06fc26f2da5032e25e816308ee466c00b80b302c603a4223844909ee13d489891fd01c5029600580471ade29dc25e805f014a032c06f82111c4a09bc07285d7005e458c39f8835106e20cc24b88c9237222fc73591911ce62294435815d202604940d340df814a032c06f84bd00be00bca9980e104d63b5423c84bd00be116c07697b90baa25149cd8fa681c35ee442a40df81be010c24d802f01c1037e24d802f281e0a04418819d2f5e1cfc84786cf0b7e464c7d193e11f31032e06f8e62814b0d5c06580a5005e07ac1108e6a83d7126c017826f05d61cfa052c1eb014a093c0178e732f165d92127c02f04de5f320f5ceb31c16503c418908f050248c436086cf03d63c2a065c4bd00be032c77c422f897a017c77c41eb893661dc1329192819707ac06581df005e398c8268d9516f9032e0178e63209a3acc24d80ca83d700bc731849b008609bc1e197b720b1038ea179171058212ec04484911cbe1afc37187de814b403401f85e10dc62ed4214886b0f621ddcb848501284e47acae385573281021669f8740808f011c53b407d917e20ccbb28ee280e757fc27f9364808f011c0058073014a0acc6b7807d010a3c2425e8089096a0c240f58499045e16d4212824f01c61b24785424f851a1e4c26e422f897a022425a830903d600bc11794d9056217dc127940285631ba41ef422f896a0224157987d088a08bc86c821da2d60cccb7f41eb89ee13d49ed92d10922186c29c85610ad2159c0f5833f043a1a0c19299d50ea2582c18087b8810b12d4184805d01125aeca819423065a09e4152831f03d208bc784802f097a12641578425010a578c364928d1ec508bec3e90db088901f6017807d07c212d402e80890a0a130439f88bf1182096c41987fd23420494bdc822f305e01bc01f822b2dc6284429c939f092205f4158846d220a180c1048657087a65f2117c3e10a0a00bc39f8553045e3c3203ec3e1096a017404496bb05d2508c856832d08460ac4236837b31aa50e4248870700fa0da21f0c4992ec50dee23e873e86d3096c7da814d183e158c1b54309a01a474c16e82890c4a0c24b4c997f06410d160728d5e867f1e1c374833f0af665f4c09853533ed0cfe27b84f527b64b4430d929a83d30a343c9814d03d10c7e02e808909ea0304284802b087e5342184c03f047a6822159c0fb1e0d0abe945802f0e7e130412d88bf1066468409286752a3e4f1a117c499005e060e2eb982d0e7d03ee25a80890a6612449ed864f0a6612d402e8089284642b4c6a846d0a021674968878d0ae902960398659014a00bc0c180fb05d24efc7d08f03092e171c4c940fb830608bc07d826f1f42458c41988bf29764182117c659096a0224b5d9423215a0cb415282b1045e09bc8b1883910463f52117d7db0d31060e32c84b500ba02242998491045e00fc85681830302299c157846d220a180c9fb802a855f0604806803f0a6653b425a805d011214042ce845d30fe0abc7a69777087a4cfcabf969702a108bea7680fb1e11029611782b31ae6196405282e9807e12d402e80892d76508c856832d056211b488298d50056204c24842b3845e12f41598d9b267a37ca159d6bb065a37cc3629423054a42b432c84b501120ac434c890311c621bc46294892df236aa158c5a327c90abea4e87530ae908be6f994ed014903ee0178659097a126499e86c511264ee2052c4bd267a357a039c0731ad60294b5580fb1df2340411784c1007e0a2431288bf106646843888919215a5a5c0bf817d184660accbb422fad5600bc680873f098222fc41991a104ce5fcc7b340fb814a08bc07d8ef8845f508c15296bb08460cac1969503014a35ac25a805d011208bc996833f30fe00aca119503067e42b415284b5011214242d187050e121c2c270807d287261f422082af1e423aba157c4bd1c2a16fcbab8ed11106)))) (q (q (ReplayFast.packedGroup 6 0x1f142f3800305a60b2c0fb8a5b143a296430a99af2206236c530892326e61484527892f13a109e625e800305a6017c112c2cb03ee297a10ec1df05a60b2c25e822b03ee296c52f86150dee23a446d87c511de248ca9d88a314ba298488299b483ef0aa40fb41dd8d9a10541679057093600bc26f4173897a000c169800700be0b2cc8a8247143a045c17486f70bce28ac0b9953f14460b5c0c181c7b22a0b4c1658a1d05b207da0b9c2d30532286c2e4844a822f0b4c165841505c6445c51b40d180ba12d4044991f245e508c873832d2a86013452a8ab881870b4c3b9829d322a091c5e740bb8e225a1205bc2d30ee60a74c8a8a38800f3c1c02e84b500060b4c25e805f05de001c01e80b717b6189494582952aee63ec006846d09c216143d740b780060b4c25e805f017600f4b71805d096a022406180d108da26b408b93db09ea124428485a326de02da08bc03d00ba022401584b529c6038433a811732a9034605d803d00ba12d40448605005605cca7193db01a212420b9c03d2dc612d4044867521b6436408bc1450439030e061800305a6091cc8a84bd00be02ec2f983691a02045a061c00305a6091cc8a84bd00be151c05d85f31a02030c08bc0ed1616039e0728ea2818712f402f803d05a602ec68085f3322a017425a80890d9a531c60288c511c6030c23689ad0056077413c8333065e087c99281170315030e366849901cd02ee01e8172800f0bbc0038071897a000c169805f011200fc291400da20a41dc31d820b04120cac39882930641001e177800700060b4c1239915097a017c02e84b5001a0cfc058942331125d7ca31936f048a062c195843f2ca60c74215829906361aec50d87d71ac9003625e805f1e1212f402f805d096a022400182d309321b34006807127b613dc27a8491182215842b385690c36131c34182992a7e02ec23690750b46071a05dc089096a4f6c248853909ee3044302806b0c6a0c7c8b5832d138d01c600182d3048e645402e84b50112030cc3e846d135a5cfc86e84bd00be4dbc28487050e1214d4aed8491017616d42f682af0dee01c205dc57530e61e1cca68679064a02ec5ef8bcf06fe2f5a070c44d271600aa061c4bd00060b4ca11806b80be6354a1c90db044a1c0c39e82c92de20a6419483e90f260534200400d8d9a1264184400785de001c00184bd00be003407085c9099222fc4198356801b0b3c7598e2d20c1001e17780030d9a126425e805f298e003445f864b1502001c437862d0185003624c9915298e22fc45e88c110de1ff4035800d15024d24061433f897a17cc6808a2a85df0bbc04e833e86d31b348da94d31ecd0cfe19f84bd00be3c2219fc00305de508cc8a82a521ce1b3424c825b22a10bbe25a808910ae12f402f800305a6508c17780ff0c4a4a2c1e88f09007e017425a808909321b34a6388bf118a21bc47196cb0c5611b428087af085e096c9a1802a85df12f402f80fb05de0cfc82b4357aa1e35ca19fc4bd28460a94177805f1be60e8475942ef81f6000c24c86cd05de0c268da8a811b510bbe00186cd313a22fc8da972b1ac10baeace987e830700bcbd7818285d30b4cc8a824714590b6602199111b5e35fc6f242cf8d9a37ca0c1d163106622fc20a990d099217240c142b3937a5c7a158c6cd018e46d47554281818e12f402f8ee4812f017425a8089012e508c856946331124e4492b832b2869099684a8eb2849f0864992400b8b92002a11cc643259a516a117c2d1066203c4c6e4221810e12e442b818111320cdc9a291f884230b3c8ec41eb857a50b208ec14b117650a404384b7231e04748ba419d846e65da0c1c49b0932399a09cd8dd05a1047604394130ca612cc0a594290bc222ec9b6918f0a0221aa080c05d09760224a09942332821ab4a9e40ff896a0174806803f01124a2c8e993db25a21244bbb80d190260cb419880d1121903f621d84391049000e0018ec281d30534b2140df8a5e4992023c1410bc205c4a1b977f1175000e0018cf0801716fc69a400394ee000c023800b01bd029eb8380a681bf00f406f822f01d24dd469984bd00be058c75a9259024a383425e805f2f723a84745849b0bae0052074c03d1a66058c25e805f26ea383401897b9093649342298ea081bf00f477b80df26ea058c705803d29463acc92c81250736126c744804302be4f4c0258ed281bf34cc0b18e0b006203fa025d99f107d000e023800b00064a3c2c490e70516244c07480c71d5600f49ba804a81970c9427b872e8097031c7728ecb1d025f649144003808e000c856942321ce244c947922f04b60a2c179998f05ea04940258d3301da032cbdc8ed513ae27547cf837d06ee101c4f489d30f060c92065d0ad02ba508c15280cb01be03942eb81a710ba21bc7ea40df8d8a27c2065cfa10d8a54c453c8a89117e3dfc1be97b2809703f422c91e08007011c005800301d2031c7018d331d3e00f4a5180cb028a496402540cb818e3a0476581290936031c74085d70195000e023800b0005032e072801582be4c4c9a8400380060054705839b1226126c01e80cb25e6039406f80e105de493206fc0e5292a00c475940cb9e1a376cbdc9495014b00c475a407d80623aba00ac07d002a4a3c732407da51e416a00ac9130086439c947825b110e3f2a001c03d0006097c00a839b00fa) (q (ReplayFast.packedGroup 6 0x4ea45d2400b80f2000a003c32b01dd000e6788a770006001c369800b012201ac005c003000e1b4c04484b501a2002c13d802f230e4ee441c847b137a199c30580e1201a51e427a89812d25002e00580d1096a02240018007009a403403b81011bd2123424b95230c16261ca3c4077809a077c0058003018e001c36980ff1be5013600580d1009a001c00186d305a6196425e8247322a3acc13a817301860a7403b97470bda12345e640d181a2038400180070da6461c41988bf099200bc13d93b9229e1d8c41c8e39092e5a04026832701fa04ec8269423239a038a09dc00700061b4c48580d081fb5c6482b40e1800e000c36999151d665b7c86a40d1801601346f080d101c237cc00180070da65c6445f819f03be098c324971f10ea428c91c87630eda1d946e08df50842038c6f480fd0c59038e02e942302f247643d885e7123a3c4c47585ad0a7a2ea4a4e40e18006001c3699719118a238c45f886f033e17240ef80e081a312d402e8003322a3acc003800304ea1b4ca7b9718809b013400380030da601ac048c27b005e5ebc705406b8016000c0688006809b508c152806b009a0244806800b0006001c3698d9b04f600bc9dc9681092e3e840808f9880d7000c00386d304c619248ce88bf00d62302068c3b51aad02460058003000e1b4c0488d9b12163e42048c0d10016000c00386d31bc209ec01780e3012103460058003000e1b4c4e188bf10664fec6b7404d8016000c0038659016d002e53b800b00060ed4003400b9c1601346998e9f0016060c02685872b3e34cc2598003000e1b4c2eb919d01ca22fc46288bd118e067c71c886123fe021c00380030da61924851860b29c6484c8b480ed12f20f3a026c183038e002c02e991f065a439ca1194ed0966021c00180070da60b4c32c84bd01a20134cd48c9308da50ec09d41c79d3e071c00180070da6175c8ce88bf2366067c851860b29c613bc769887d1ded071eac68183800e000c32c991505a63f4c0c140fba0320f5479e400b81f6000c699817303be071ca6388bf118a067c43788e30932000c06380070da6002a0ead87d14ce436c30b41c781da12f4003865900060b4c37986d301ce279207dc17301f6077c00180c7000e1b4c07f905683073a7c0038241000503ee0ef8003018e001c3699719117e23140cf886f11c603ec7844173800e196400184bd05a61bcc36982e881ff126407f94c6822f10d427c865709c6124207fc8bf118a067c43788e3001503ee24c800ba1465c7c38b92a300165b2a070c499018e001c00186d32a460aacb8f93792d961db4005c1d500150356948931c812f211cc2e407184b60b8404f8125190501ae43787fd04aa0014b0a400b91e254e2003c0c7000e349406380071dc6001c140806b013a002a035c003000e0ac2019c0412a89002e00382810006001c06399ed1acd001e003800b19e500363398a34801700cc04e800b000e12f402f800d000601ac66e8d110f92126c12e82a922a101ae0018cdb1d660974cf194c68067002c00384bd00be00340358033199d01ae0018cdd12d2334a019d9ed0005002e005800719e5002e00584bd00be000c169803d00ba12d4044922f284662248738245329e025ca71400b800e33cc0058071011212d402e800b097a017c01f928b0c4a000c16980ff28460f44c7d943908da140421791fb28c5002e00580fb097a017c02e84b500060b4c019879300d602c4a1198892ebe4dbc122818b087e58e2035c79300ba12d40a690dd00be017425a936f00d611b44078508806712f402f80890016003400180fb038e017425a8033284614e4152849102e64f6cc6a846d135a038401693b9199d00ce00181c700ba12d425e805f267200340b981828017045c00181c70066002c25e805f001a000c16980d5057233048bb800301260e2452540d5897a017c02e84b50112000c16985f301625d744318a4308da19cc06a4033897a017c006800328460a940b994eb0066071e1308cc08067333ccc593b9006633e208bc003038e12f402f9423054a045a0e3c2d303ce330c1388cc4822f05cc00681171a6d060e66796b3331505ce00680030932334c68887c921a9045e00182d30986454445f8f711066566c667400d80061b346a140079e0e001c00182d3097a017c1658173013a645412398470006001c25e805f02e60034169809d022e645416594d3030634cc0e3418380060b4c04e8247143905ce0018007097a017c0b980430936060c0fb941882e712f4001800700be05ca0e3c2ab04ed05ce6ab99ed1ce10036006809d02e5060e3668f0882e7000c1698247322a001c149411784ca1052006c1170006001c25e8173089e017c01f862503ba087414a825f001a0aa426188bf10664b4c6a5400da516440c312803f00060b4c00384bd00be0b2c52f86f70f8a63ec0068381059d045e00384bd00be000c1699915048e045c0e38261030505ce25e800305a6001c02f82cb089e05cc13c803f0c4a4a2c0ee821d052a66bc2d89103055e089437b87c503ee0b3e52d8a6114ba274438983490bf61842112c2d304490abe94584bd00be665a14ac2d3052712f402f82cb03ee287213cc003322a12f4169805f048e0b4c1658a1d01da273415580e682e712f400182d3000e017c227817303be00fc312928b2582077410e82790dee) (ReplayFast.packedGroup 6 0x4e418640fdacba648ca6786ed08de0b3421e8ef7266203f4074874f1a610b36a67846f32461bb4b2e84ab0bca00fc34694791dee403407e853307a20b340a68377041b0824949820c86ef0bfc18082f5041649c419081cb0652169ca0f82b506ed0f460ec80270956403407e84f50a665a6c24840c9819203c219cc5ef08521bb41ca97de83d300fc34681e9318211d4b1f9989172257bcbd3909f00aa1a3411f808331c6034410297d10672577416883f51e0e09bc77b8eff0bd62ef2068d7a71dee3b8477f8f0b0bd6034427f85c1056a0bd462343cf801e086a1cdc2b512e5071e0b8853f038d0316253839a80a7014c25383cf018a3a421e7c0531abd0f0e373992280a735bc2de80531ade068c753406b8dce5e72029cd6f0562014c03541a99a4e34a40d48d22872f0c34042c085072b20741ca881e867f258c3a880eb22aa0faa151c04f094e350469d86431ef501ae151806a85b729ec67842a39dee1a3449e81e9318211d4cc480390dd65e9cad484352bde4744208868d0f763bfc1518ee70f460b6c65087e918e50a8e253804f09fe3dec648868f192906a60d491a8838f513c19f85ae83533dcc97d411f8ede01a644d806881c700bc92640d18bd6136a029c0530a8e07dc035ceb314fa33c2029c54703ee014c759868d00d605cc7bb8007055a3e0c5a9907a80d71a3400785eb08ea661c26d806b029a0342035c00f331201acc5e95ef08ea17ac26d963f0072099c07182a304ce1a348f18ec281c719f437398e11481034665c97c480d7591c00740539d66038c0d4806b0072051c29c854703ee03440b984752c7e62f491f860100a62d7401097fe81a314e4253841d023e574406881c70502091412e97d30f460e5a0d4c0e31d3e05040d482b081c70f0c071806b8f260a340358173064e1bacb3240e39d3e21c478382b11dc23a2423a98bd086e5e9c77f80e31e150f0e74f82b12c8e17ac34684752c7e6624c5e81a92f4e56a426d95ef0ae62d2437581bb22161eec177c2151e15071e01c847523a106a62f584752c7e661c26d97a72f8a26ec38398f4828b12b402f410783ee000c6b740d98062010c11892c481230394671406782be2832001c0031c1600960c9868d01220ac448980d900ce0ab4083922d108a38e4012959f1ffe2f6cc599026804b567c5ed8f07004a3b4a083d59f1a3e34945ed80251a8102460c9868d1226024403382ad020e5554c5e8bc503120b2c5054107ab3e0b3c1208bdb004a0a02033c9131d85000e705814503261a340d481c70006036475983c300ce00f4c648d25225e20fc43781068007091c346800305960bbc50e41c78352064c34681c701b23acc1e18a0f1a4a4bbc81343c39a363f8c0728031273246ac5a88ff4838f091c34680030de6410451641a9979606a41584145a51e382c15881c71d663c1c9aa8ee0809b00d4867937529464be4c5e8475331258fc02683230ae6442c26d83710dda0c0486b8144876b00fcc5f846f2a021404c9488f2874312a423498f3002e54021cdc2b5216a51ea1c9c6e71a590b7637582dc870312a423788f3007e62fca80861f09c21424199863b19450dfe698837bb1b605a476c4377933e268428b897086d317a4c1d435782ca0d5a1b0c5d914550d5e0af8d8283fb07f497e43498dda58f219fd36b06c10c9e23a962c80cf010c91680e5006208c40334323acd615bc917431fa4920892184c6c70c860ab4027912f2ae221043d088ab296216a2166c5eb2f8a0b34ba081c88007000c49342ef800638d2175c0031d290b8e00186d885b3000c39b42d780061e9216ac003208d0b3e0018ecc8573000c6ec42b180063bb2157c0031f890aae0019010852b000c81d429380063e2a140c0031ddd09e6001903284ef000c81b427580063bc2138c003207909960018e8284bf000c7a5425d800640e2122c00320890906001900e8473000c68a422580063ab210ec0031f8d07de77b821d1d3d05163dd87b881b312a404389b9007a62fc23795010e5a55bc27a80d90a1217740fb92870cde285c2ff86f12b3e47ac9b687ad0eee0514aca889f2d921d0440c4007aad257d4b2096450bfa001cc9a421d9a6635ba0fec827056a41c2048c057006a021cb2084710122187c0fc81fd20ee0bac235421b800633aa071c4a70b82038a0fbc4b10a6612420f4d8c12e65079e04384a9006a015c239986714cd077637691ce83ab26e4c5f803d2a020686c7d81a0838f12a401e9971245d06a697c998908ea15bcc82418380063ba20bac0031d7905ce0018e988277000c6b4410188ea287a07fd0fd251103f62ee84ab0a6656542d4817522e6142c07498212661038e297823881c30cc4ae740d18bc24f8a001c00314ed033e278893e801712cc7ec863300ae11c48bc8039010e21e4b3587ef147607fc88995ab05a9000e0058003097a033c007894e819f002c53b8003097a017c063c05708e2427c43840c39db208b47b140778bda01da048d5f52c8264d430f80068017031c005406b851a1e4c20e8c1f035208ec0f484f700d50136970832509ee52d2005c00b1dc1001e2388039009a001caf480cf065618ec10d400780ae11ac23390d90912001a03cc089096a0754b714077828214e4b2d9405308a4c0c3bb84f524e247ac6ea406b883a0534b6188bb191e3904191404daade))) (q (ReplayFast.packedGroup 6 0x6414035871f037e1eecc6d90628273027409d40ff8326028407f4011813a004207fc0ff1226004207fc0af03260284947805281f702840c981f7011a0042057c0af1e0d030e0a49456815f08b416d803d210a15f40c9808d03ee190c2a380c300ea129c34681d501fe04e407d8ed11fea02bc9164139836a346a07fc68d045a0b6c0508193011a07dc2a381d521ce096c01e90850afa190c04380c300ea129c489825901fe04e407dcc4d01f504e676890630b965f5c47d90c524363a1a07fc5ef08521bb407f830d02720cbc10f9793032109662538258837717ac26940c381860b6c11680352a523b54c338193011a07dcaad92f91af601d4b1f998908ea24f431381f9040210d43ce80830c260dc40dd86b90b6e417a061c19305b602340fb822d2ab64be401a95291af6030c321825b024a08b403a868d2c7e662423a893d0c16189c0fc84ef086a47a430987410f3a020c26d81bb0d821bc4333881911ee23ec3d088cd218a0cf49218ff48187244c08040758326028434682d105b602340fb807501861794177965d013a0f0cc37824705d20ab416582fd05f60c0ec8a8a1c85f70bec68242fd9db23dc42e58bd285f7214467b42e980ea030cb2e8ec2818701d416d986f01860ba403a82db05f6099409e92f7063d0bee916883f10de50ac16740c385b601d4947817480eb030c1168f07299e1794255846f00ea3b820dacd1f316a23dc0da973119d10ba6168821a81870b6c16882e9045a12ac2f2992305de15f40c9808d03ee030c75c85470d1a075491781251d8a010c25386431d761fdc79640c383ba030a177c5e502e214fc09e9553314d030e0c9808d03ee151c3cd90e705ea030c76a8f0f0b961dac15a8c4a81870bb40c9808d03ee151c3cd84a7320e030a116c2db0afa0b3c14082db032602340fb84a705da08b413242e985b615f41688d4105b6064c04681f705a2129c176825885b7064c050801085a3630415842cd810e0c1a151c06505d10026a75800884af10641b54255807e1dc2126c437116108febdc8cf2846f12749cb4145828a54ba117c46f0741033616980cc842f122c3ed42158a820dba106d94700bd08160a293a084070cac36f41ed8a8253ea0f4d3a700bd074e841805e838f42e402f41a9b2be017a0ced8a100bd03f684c805e81c71b7402f40e189ee616206dc49d1ef5032601f96cc810b13942174075886e1f442938308802335bc00885bd1d85018e560960f156900461588d6f0022014a02ac7530f2900460318547007e129c34680e30702015404280750c4a0a2494586eb03e636b493f819d09de10d43b194f924c2190485e84e5083a5e5ca7881d30b6a08ac07082d101e20fd4b1b81c3024a57342af96ad119e4fb484584370022348c8bf8cfc80eb1a3403180e3010a02ac02a803f0a8e0e0431c807511e6111c30584ef086a57bc3dd80c901f902aeb0590d728f101d603180e30d1a0e040428f0b0a8e01d421e80ab0996134419f86c31e0d02ae2e58aa11576144428f8aa93096277a03ac06301c61a341c08055010a3c2c01f85470c7251e421a95ef0f7601d40ce80ab294a1344c6d841d0822108c0dc81c12b86083419a94310052036a055c5cb0d1a04e455b8abf0d2a291203ac68d0a8e10d43dd8f0b050a01d43cd84d131b606e40df95c305fa2dd417d846280eb151c142879b1e16172c03a4085870217bc21486ed010a51e412691030e460e5a042c6270109015601f85470d1a129c23a963f331208fc5c898e731c6427cbd380830c4e187c86b84ef086a007c0208e5d09f21eec3ca91d1022e138c02a82052a920c1493884cf054a58dc10a839120c6490c467908f015606660b38e8e80ab427c02a91e92f4e08fcc7384a7050a066430984cf0f3e636c061906a83335e9c17740e38a8e129c34685e509566304b2e9923299e0ed437681c701c60edc0cc843d19e23c2c2e58aa11576147c1cd4199807e1a340ce81391e16172c15a8a5881c7151c2538285060245240ac9135039207340ae80dd01c635148d381988193129c06440fd854606a2068c5cb107902162f7808481932a5454c8a91153a146434a897280c707a407e80631dee1894313868d070200fc2f5808531c2032410180d1083a07b448381bb32f63dd4a1241ed8a0e139cc10857481a307b413780d083db129c15a82da81a30ff478740c9807e1a3431385eb010a63841c08625087a57bc8f78b4909125e4c09c80d1019229047c78c14819308f40f680c8809f013c0218ce8840745643dd87590ae9021621486ed010a5f7c0fc830c827334fc11740638d1a07a477b80630d1a0e04a3c95ef11e617ac80684f506ee080ca1284870272582c10b8dad182a290210bc68d05123c1c77f8f0b0d86085a101c5eb004e073caf784a70d1a1bb437584cd2c161d448c7965b059a08dc10382f90606080c15a8cf112e6145c52b423784b60ad43258255104621149408cf080c751e41c0803f0bd6403427a8377041a0ce4a12848904ae08f411b82fd0192072c0e6924f24ae018a12bc20b0642570c12b433985fe0c0410592712f320b32126c03f0bde10a437684d9090e0ce440e881f049a0a2414286b0849b0e5440e881f061a1d3c12692be86ef1074b4b898d2f5211fa166d2710642570c6ee4139885244140eb900d257e1ddc40f91031806) (q (ReplayFast.packedGroup 6 0x433c1458155004a020c06cc3a329c5031e0018099007a026c0928f03269e33d204cc0031ae5003600280c7000e086c0c1813b007a00340928098801b173407280ed001a217c132400d810e07fc072914d001a0b3c3b78225050e095407f40c78be6097410d81832c2e20fc25285c30a5225849c14099813204dc14582ce801b453409582ce800f001c76280070562052400680c72bd6000c81698bd182e4192006c00701b2003467940d9829205cc1588007031a1b9406c8d27182e58bc69e40d9895a00bc97e8829104e20cc0c789771e7e0364c178ed504d6626a0c7c02f25fa209c45380e5301240847ad92db295e022c32984fb01c233fc3c8822c831b000c6a3902d01ca00bcc0492fd16a241920b9c149056212a4003846f01da08fc1a4948f0006351c837802f0bb260245a585dd20c9052600382b1029257ac00190688293001c679992d20a9039e0738c17209e64b469e40e7a036349c1889020800f0ac407784ad000e039c01c963f331211d4af5872d031a05240b9861f01c2063427c8ebf1476492c75d41738562001c07780e70292057c09395eb031a11d4cc484ad014205ccbc88ec90bb26334a098491031215842b48b7282e7662427795eb0e4a063c2e68172831f3ebc9848fde82e7049c925852d17063eaa0a4d5eb1cf9039e00380e7001a33c2073c0e719bd04e64bb8830820f1354080c6e10be903e6c968d0281df000c784400d824e00bcc064007856203bc003963f33121cb4256808b001a14e4906400d801a57ac75f400dac7e6624396860b2bd611d404585470b9a04d4c7d92b300220524a3b826f01f1001e077808b056258fccc4872d0202187c00384ef0562000c2a39357001a3c0a080c2b10202001e0018efb000e62f47728c171e0504061588547127903e6549936081df33c4073c0e5111d0366045814724262352062c0e519e1029ec968cee810763ec9ae407181ce33d2029c455115a232c292401188e2015c25984672bea13849be400584ea000e0088e9f00a6004434680a1000a0234158800302e653fcaad963f08ea19f408382cb09ae12ac5098ff100a63aeccb78ec080070ac400280110d1a02840b98003331258fc396847525f2556c01e8087020263ec21a84f9052207c40fc84e5022e055404184ab01de0ca40c7836d2f3d00362558116800b35bc05382b1033205cc5c88a0f1dc2028405382b100a60314002868d317e140406c82ad08de12acc5f80712c2213542ca84910596098400640d98956063407c963f19c903166b7868d0562029c0628b912e6603645078ee081b30ac434680c52e66014c0a440c58d1a004402982b1014e03b40cd81a301b2170c0b2937b018a20fc4218139106646e489592f11d66189480691d332fe305c76541a3800a014c68c8c171a25066e254846f2c221354373822f0bea06d4310861b0cde4364608891106560cbc84d819b0866255a053cd6f0b7a029a0c8c4ff1acd05ce0028cf0814f014c6b780a71d8905267608c171d7504e60028d3681b3001469d40c5826a17340b2937b26ae031442191b926810316253816511ca4dea038d9c712a1009625590b0800b052407280a102e601c406c8eb3000a009477b407180e205cc04e8053027205cc15a81071fe2019407280110d1a0642038c0a102e6031401281991dee001691688410ffa4bf400280e500de210c8dc883f10de01c20ccc0531d8503160b980e502720ad408380c5245a036441f8841108621bc3fe91b925fa01bc002807125463f2a038c07121550316072806500a6004434680c50323173407681d5015e014c7598fe300620662062c043018905ce15a8d6e820f02842a38106818b3fcc0628fae827300440b982b5034604e40c841a3834648b441f884110de1ff497e800503ce0e1487341e7a45a20fc43782ad26f20ae20d1c17500a7068c174805305a207f40f382dd1a81014e16881a303fa014c0a482db05d211bc69b8d25026a173405393711a8220fc94586eb03e646cc9f942e985a207f410d42db83460b440fe80532582029c6a042d180a60ad60a480e5094e0e6a13fc71d2a49096607285cd242108b6c17934f1e0107f60d181e705622e4478341f78ed23d920f3c053014f129c15a8f1b04de001400080a68347014c0d18eb2836b11bc222844927b6158400c8910834311bca8081a1089106662ac820e80a735bc94780528323010c11280310321014e6b78f0700a605240cc90e70516244c02181b5018a3aa20dac12b1d650666029814912260284083807d0086064625381fc8293004474f412b8ede04dc2e6803125fa20a48d9827f301e157a07fc26d165103ee97083250e62538a00ac12b002902be4f2807593b213444ef406bb23a3b62029c053122635ba029c053056233c42a380351add014e0508d6f020e060c6768035a8be0402008c193014202bc008868d01fe0284158819300a60b2c01a806501f6151c03a803d03aa091c842806b1d8214a42db8e7d1d76059c9c2406b855a0c0a01ac0af006a027416d4035829233c434680ff01420ac40c98053059602bcc33868d03ce556c97c803501f6151c03a963f331211d431c867d0cee1a0421a990500d61c7c3dd81bf0366636c0cc8bc2829301d467780a1015e064c02982b100ea03ec2a3868d2ab64be4b1f998908ea19f433b8681086a) (ReplayFast.packedGroup 6 0x348c7c692db038e20c440a40a98c9a017c04584ad092214e42a08045015102be00293070c9a017c04584ad0922149c2a0853900ce003409b8091014617340718ccd1f1a1a0c3b180a91b924b6c41388cf041e157c01699f48153038c02f864d0d0653e4a3740a3800a4d3c0008cc080cf00341ba80050c9a017c04584ad092214e4983809100ce377c69a8f8d005e071c12d827e80cf2464033400182ca17349ab819501464fe442d80012682558a051c4a501c6423c45c80a90b220a943d0820480cf4d3c676400d800a193402f84ad260e0034033803d33763b44cb78ecb1f1a26e2033c00d01460014326805f011612b424885390a824c1c0ce85f5020e019c7688789008a5202033d96f00cd0036002864d00be022c25684910a724c1c083800c814f58fccc4862109f1028e00280918c9a017c2568f8d2c7d0206c7d8116800b00140774071818e4a9202bc69d122101360ab85d313ed005666599a11a41004625684d50202425a006c04d2099001e20d835e800b001416980a1056200440068007033603b40408057047e33cc77c8ee30b9a128400a8e8b212a4a0c75a8843313246e429540578102015c07280710b9a3bda038c0af07fe1b44785405799d201c43708056810300f404384ad08de26e4a8094770e5a13e427184e12a5a119401290d70d562d242d985b502ba3c1c03880e50346216c84782a9169d01c60958cec800f021c25685330bba001a02bc5e322de4942006c0110562015c00680711e0233cc77c934f32de049409b8ee31daa5624012407180e23bfc60b8ee080e300341588011000a015c076803d010e12b4050846f1372540439698fb09f248f427184e1092211948bc869d0082134c2da807101ca02040c48bc515e1020607284ef31320204092934f209a0264768408189ca138c6d197fd266501c667686fd19dd00361588011000a015c07680a131a206240068f0119e605940b9400d8102003403880e5012217640cc40919e0a305c773400d8bd201c4072800d1dfd0206237950b19e1015e256870f0179004615880050022015c6b880811df260c40488cf307fe09642048f0e812358fccc498fb086a1fbcb1192951dc5020602b8d710562004425680050a660aa404080ed047e58bc4a291e513a10206154963f331211d439684f52f224c6c7878e8b308210242ec80a280af0ac4008800500ae020407683ff1dee17340488317325a33da048cd7502920662040d63f331211d4396947709f21384b11808133423b7418b8ee6810335d44928d6a80af0ac4008800500ae54342378d6f04f627b4031d9a119d1015e25682d32c7e662423a84f52426063423a92870d8258fc30580a101220374c9a822b0ee9004615880571ae23c0400880e71df264accc4401180ae3c0415880050022305c771401188de0044076823f13b1015e158800500c6015c0838ef700ce0d1ccb780a680cf013c6b38edf19d204d4072931480af58fccc4872d09f21384b11805680c70ac4002806300ce015a038c0cb19dd019e050846f031e02040c480671aba01c466f4081811665a2031c2b1000a004402bc05733420d1a02bcedf094a018a008c4752f22662427a963f0e5a00e416988712c46015c9d7850922260204008917d03f607e44b799d1019a23e44cb41a3834e06ac092958911f1066e169847507fe24f4ac6866083331b4405740e7820e039c6b84107895a58442378106809b305c80c4007b1a2484c90794e30e4e021ca09865303fe17742998007126601343cb418fac221a74117418d829e1edc8f58998829f177429992092b2902462ee956908e602445df941324821a8c4ba918b2b2904ae4928cf68197305c674409988062342048d5690d3a2efa038c27b13d9018e77186191acd013637096c9113e1d04b84400d8b86059457b4005800a3b0a003c14f2b3e4d2c2bd4005801a000c0488007010e01342998099000a244ca2c98d109561774b17807101da593c248803d0196439cc70972907460bfc18094e3231e277c03189d313ce27341b285d93049026600198bd04e901360038091001a000c050804d01da63440c48003245e049404c934f02e6057c7ae4099800633d2026c91328b2555402682d504e2087416786db04bd001e04880070131024615895eb001a0244095417381ca272a048c0ed0dca12b426c962f2c9e516448980a1007a48bca4798e126ea15bc0c494e302de141c5e28173047e03940488ce719de1b6c66f417395fa2bcc2888af480a713fc029414981ca3302005c00b2e9d02f623a84ad212e04048f3400d801a3b0a052c75304a900d63d885e30179009601e89b933265402006c00d000e0ac401289130069009600195eb1be500360069055001a0a040068025047e03b448990e7051633cc76a922f024a173405289d913be46ac265882d059a46e44f48c8306fa0e3c4ea89d312560c6a012c00d000e35c2006c00d000e009425686e5029205cc489803d01da026c86784d9024a0a2c1668ced0b6a039403e934f13ca27a48d5865d105a27848dc92e1035a274c3f1838f00d505ce0a480071ad5052600380250dca12b40958913007a03b404d90cf09b2049414582cd19e203949a780c713d102f695d9251091622bc05e85ae8257001c6b740ff80623582063c76f0ece01aa012c0c70132021c489803d0136))))) (q (q (q (ReplayFast.packedGroup 6 0xd4021803913f23a2201cced90ece1b442e58e7f0a5a00e42ad40438f363ae44fc8e7c806b04947f88ecf1d0a3bf41b18035112a069201cc2b311ad003eb9499d50921002e00a8001001600e408e81830072000400a800f05da002c08e808703fe0b3c1b8826513f2442415d4039802a15f4000400f802a021c005800f00ca12dc00095511a6602940c180390002554404381ff06e20b3c4fc82648073244caa8808703fe04f40b8980b2bfa0db405f91eb293a541c042400f8002003c16983ce806b0aa4bc3400f802a0004007857d05da021c00581ff06e248bc48982cf1a6612dc1668bb5006a468c132400b802a002c00082ed0afa48bc167812504ba09940b3804b295500d63b4876f04ed002e10d8015010e00046bd98670016060c12e85b702010056783800100720ac402780ef00c603e40958015005e00d40218069230e20d43fe8831114e09ec017885501261b443b380e6812700bc8158f630942510c6bb812f0a5a145ca364069b3424062021c0971d9100d60178043000203bc370803500d209ec8c38855106a20dc80c8f3d0ffa431408f889b150e3ffa034c02f1e4e3f7c0659881106a20dc3fe90c500d10056158803900c60004c6080f901de013c0958d1b015e005413d83890ece172c0498839106e26f486291ed247102be00098c101de02bc07f8d1a815f0004c6080af19d104ae07c8063000200e4158804f01de63046638db91b9637846c284a1337d041e5158a2f0a3614542908a27145259a44e640f980c6000401c82b1009e03bc2f284b708de134c3608d6f01f2041c0959187107226f4ba28ef6825700bc04bcf2d012e3fc2083c039056211bca3b8f0a81f300e41588001318233c2031c00100720ac407785e5096e14cc07c8d6f00c6041c8c3883121a23b82083c02f1d7604e4bb24063800203bcc60806319c903fecd08d2881f30ac4c7c8000809f179425b808b02e214fca2781ff123660fc027801b0342034a077c6e53245037638297ce812f04bc3b385cb12b900e601c8f06801f003c11c404f895a17ac07740399dfe129402780390c323b0a01ccde9012e013c25285290072037466392371ac5037601c80970276013cb1f99890c1613bcaf78db901ba098c2dd40dd88ea000449092a11ba100e604b85470276013c01c8cc1134a36e204bcd6d0276013c00084a501f2333c08380dd1b6a371caff8097115d037609d84ad000217ac06e800101de03fc2e0814481ff37449538d8a81bb04ec00085eb095a013c37080dd1ac603fcc8a845e81bb00043f080ef1ac603749538d5c820f000407c8ccf1bc200042f584ad08de06ec0779791020e091c07f88b7094a30745f781670b82362a083c46f2f2212b401f88f30c3e540427a80e1003e26bca1f846908ce170429086a520ea3b240c38b2c81f312b423a91ef1bc1013e07c812b05621b94af5948f009e3bfa073c64904de3f5a027c04f020e3b82027c04f01ce33a2095cd6d0276523c07c95eb0256333a0a2cd6704a63572095ce1f1b95042687e8e2081f3000407c82b10dca57acae2948f19da3b7477a8107808657fc45488af106620bc4239163228609f496341018482094c13240f9800204ecae28d6a81df022ca0280910ca60382073c64901b503766e48dbd021235f2065c7630ede0842063c4e3248902be3708035895a00d202bc9b908de59ac396803d010e12b427c81a109c6015c23240a998522c6c28c8c2a807300e40d09622814f1a7c0a785a930421384998400180023a7a048c08b0a721242030c0e30c9a071c1e28682801b0cac89893c28003000c0008f08800b1bacb544001801a0014326805f01c612b40008087092200f4048922f00c205540338297315a538ca8080cd282d0246326805f095a021c24880e30a66019c9c694e280cf138c03340618c9a017c2568087092215940ce4001800a003403081530e22000404880ed01521e3c05380af0339029e02f80e30c9a019c27082bf2a59024602f864d014e11d44c1952c80030284006818900c21c440a9800500be12b432680c701da02444bf8acf092203940a4852719da000467740c780be12b4071864d14de029caf580392c7e11d45c899890e1223b433481a909c643e49e58491282e0a641b9801f08860f2a05ec9b11db102be4a3805f095a1934248859513f502a61ff805e814767ec248409182be05941ab80f91e9d0186002805f01c658bc00280a1001a028c05e80ed00be12b4071864d0312031c0a8806108620674b0881970922586c29b80910d05018602f84ad01c619343c780cb0ef6018400c80a9019a071c22680af0ada25ba066c8ed0cd25052054c05f08de54042b681a880c3017c256864d0922586c05485350ace0182065c64d01c61a0c30d8621182215ec21e80fc818f02840068189000a017c25680e30c9a1e4c341961111da19a45e2894b028902f602f84ad01c634b2057c0e321ee0bcc10240a980be12b4071864d0922586c10b85672f6206a2051c0050c9a017c25680e3001a028423a998903524a1c2b785610312028a048c09111d9028e2488983137e263a048c7bf042e0cbc898400d81de022c002864d00be038c25684910a8214e49dd800c80cf53e43e784f8801b0034002864d00be022c25684910a4e019c09b8091014602bc054864d00be12b40719307325a) (q (ReplayFast.packedGroup 6 0xee3e28165059e439c01e809b013a12bc9478087048e3dc403d81ff1da200ec07186730cfe19f43a8849129c621e42b4960b09a240142db886c807707fc0b282cf013a00f49478f71048e1f1404d84af010e21dc8bd803b008603ac102c3f7339907fe0b282cf013a00f49478f71048e1f1404d82210d6a10c40ff81c5ac5e055203dc165059e02749478f71048e1f142578eb9010e1a34365807b1da2215c35a8431008607fc0e298e9007507fe3e281650086021c257885721ce19cc33f867d092221e42688a6531d616948fc407ba51e3ae4346809d00f507f67d98d1d27323ff20f8d40b0f8607a61fb91f880f73acc03d900883cf488402c818b14d907560b2961d0d6a15120ddc63d042d06d658a8b0f0d222c420d6cbe90f962f9a0d5d14d23c106a63a988190eb264c20d2c7532949068e39480548337019c2484053893a014a0ccc6ed2389065e9a3926e832b1cb49f5418d8dc60b0425d919b23f2500402c817f2b41062629f8181097202240a191c90921061e32488750a5a4c7a0bdc5b113910006000887a82e700047274171800239420b3c0011c8905960008e0a82bf0004736414b800238f20a4c0011ced05160008e3e82730004735412f800238ca095c0011c99047e0008e7280ff000473a407b89461b2c03d405180a208ec1fa920700fd047608e8b1f1872147c617411d823a2c7428c8c32823b144c2888b268223170cabc410998ea31dc288851318fa57545a0410185d666e207fca831516144454240fd81e203e654f8aaf0a3e2772078c0f1154a14644ed40f18a2614444f34027a7f620dc8dc8026819f025424e84ff0b6e14a441888371172581486282370b1a1914323924323aa156c1f280cf284103be4d987511959039e0008dfe819b12bc1019449184605f42fa823d2c99032e27f92b125ad02e62688c94815f124444280970b510286384853d012e66b42d440978a7a64c2049c70b0cae54b2031c64300c501a63a9983680c71b0c78b4057a7b65a92027d40b103100ee16f830d1d7100e6297824c806b0b5405c82aa804f17349114025825e099200cc4b9316d004e130802f094614a496a950f00264a5a00ac11306c900365248db88017052cc9e4003a4ce2a42000c0031e120004050800b0c9a017c07184ad001a021cc9191cf007658440258682801b002c00c805f095a02840008025217a0054326805f095a06a423780e30d0618840068740804b017c071864d0bde1c7a00cc00b0032067200fc7930ace4a2c14c4019801603f4005805f0142000400f8039003217bc2f285eb095a038c326846f019a1134394802500c2009a012d3d90049009e000800b0c9a038c02f84ad003e17ac2f285ef014200e400c846f08ea009c02780cd089a00d4c7d994a807300e407e404b80be12b4071864d00ad00e602f85ef01c6179432684ad0922085c2f5846f019a00e403084ed329618f4197941480731934071805f095a17ac2f285ef092211bc06681c70096019c01c404b98760eec0124039804e017c2f785e5095a038c237864d019a071c02584750bd6113401a801b03d24224ca591b722ca046a013c05f0bde12b407185e508de193406681c708ea17ac9808109051a5054012c4ed3295007e005819d001603f400f80630016017c00085ef0bca17ac32680e30d06505c256846f08ea10f44768669122e1efc3848507004a06fc01c4025930a022c1c8896322a6259a00fc0630016017c00085ef0bca17ac071864d0d061894a0b84ad064e523cb038109051a23b421e87bf0e12141c04580270032007c01298911309018e005864d00be038c25680010bca17bc341961100af23b433499cc8077017cc3780e3095a50948e79923010e19343a990e9228e05ec05181c7210a04f4c33828f0036013c08d80350b4200ea00ac0150f1d013eba6873280971af44d581e880770d040f44035a82a256401a403992fa183201ac331065200e2012c15901161244088802a802b1e0402f84ad01c619343f8874103d24224c78400b800200540058025124234cc2be80350bca3be43cd8ed51e1e1dacc814035800200540128921008634cc01a857d0f36002c76a803d210a48bc01d804b1d8a0004787876b0b961014be4404b9a6624842be879b245e12b404389130dca57ac78784d9021206fcce698da8087582c86b94e28077413c82e8f531756406a01ac0572c210096140800b802a00040058035004a03bc7e940258076005401a8001001615f46998025245e12b4166893d0086538c43c95771fa60b4c37284d900022484b0584ef024a06fc268804b31b63b0c08487be809733dc78288d31dcd010e873825b245e12b4699857d059a24f401e90851242021c305816f2216435c2a284911fa61904372810909b267342da81bf31b63b643b7866b11f6431490d8e8e807700d4000801511120054000800b1a6600ec0778ebe8077005401a8001001615f46998025245e12b4166893d007a4214490804329c621e4abb960b007613643728ebe807700042da81bf09a200ecc6d87bf02123fc2021c0150002002c6998035127a009491784ad0afa0b3401e90851242021c86b8fd30dca042426c99cd0b6a06fcc6d803ba0a63d5c129901c807303c40e14035801600540008921095a021c489803b21e664f4ac690851bb6096c092879b001e) (ReplayFast.packedGroup 6 0x537c78441898312626a11cd68f02c908de0448709012501ae0358164845f0a2c6f7408981120592116d61b0d0504de13d8a3e813304dc04c42258bd612b407691693311029eb1785dd0a6612ac4c880a684434ca4934421db1b625f4ce641c584de071210dc2b10dd6584203dc4af011202c481a8c23058601ea10bd889286a40d210ac16d0ca908463d18b5e8317096c128877282330fc408c818a841b1c04c1a420988de62a20ffc6e503f107f60cc84af04061b9416084d923f2580c2cf908683f312bc26c8d8d0406623404482c1233647e400b91692332580a0ccc4ab033107a601b837283ab593cb1785dd0dca02ba0e4c45103e5071e1018789051a570420f983d224e1944124835b2455060e3d185c1188505e63a990c082eb02245e3414f863605fc1f791f880d301a4b0d413b895e529a004c00902c9040623780af895614cc05780a10126142c0a783310f7903a60a6825680130ac400486b480bf093c19a40259bfa3322004c4b9004a0ac4a769391234a56b40ee967f02f252a400482c8804b017c01293e680bf179c5b882b0804b179c0bc85ad0f6a0024ac3967e80134bac0bc93e7002e017402c81c72d2245cc0e4800901d2005497593e7002e01749da8fd3038e5a44c8f98fb00b245cc0bc8089004a438c3538e3b0e5a1cc498e4025801248bc0de81bf27ce005402e92eb002e4ed47e981c7219e647c0218477089208040fc835e801303a49f38021276a4bac0f486b504360094a178008804b017c0c18175050204ec0128101005e075412241e9a7ce016402e8179123e46940e441db86a60e640b441d58da207120e4c5e72791071e1ff86b4838b1924bbd40e99c621784044986d0a664f9c02c805d02f2142c8b9870501d224cc2ba4025827600940c141bb921e08220d6c3e7074a0c6a0d0d0eb0e7657843a18b030e022c4c19487cd0f7e2c520cdcea5026635d20cac0e51d49063e2458487289205b401091f902460fbcc1f418984ce3efa071c1ad0fca1f646094097895e022424586af012e16ca00fd0bf0c9a074c0718089002a012c0e3801f0d05061e21a8c7882ef0114226417389165a34033416b8b8205aa0b8c08909ee13d40ca92d103b6624a0b5c7a30d8203220b3c0e3289a02ccb0881ba82bf12bc8f7414b866e0604c5883f323f20f7416441498bd2013c43b4145866601649104141830a5af209cc2f505160712097c4af03020cdc44c82a723f104ae257853f03022a9a08fc6e72389039e3de818503d1032655f8a9d09a22b1a04ec6e50619022e1b1818680ff008cbee842d04962e641d9931c80f303240d0407788de017401f807911e5002e005975480d75a3403b80e6809f05342f586f1197257449d684210a6e01fc02781c8808f011c0b2806b00ed01fe0a6904b039a437cad7949080ef40bcc7c87f31d8a3b0475d864919ca00e473e406b82ca17ac3f9996b0d8212bc0448047311a571417a83010ea240d48fc9423002e01040bb98e100d601dc142847f00fe3c1c043c763223223dc4538eff25ae3b8203fc14d0bd65f140b5976a80ef0a847688ed9201a170441e87530f2d01ae1fe8df480a337a4c928dca808f5a34035805101ce14e40a095532d1a17acb2d9649008e01fc15091dd1da260ac03b98f91db24564cb19817028901fe02385eb2cb6501412d83bb08fe0da43bf91130f76011c2f5968d0272021c03f98f9302e05ca043d68d008e04e42f5814103920574b2d87632d1a047cc7c971711ee22e42c9812a80a301ac2f5965b2d1a059c1dd865b00a2057a035c5eb2cb650143948141095a57140488eb923fa0ebc6d140518afe17acb2d940502825a34028844f00d6052c0b39649077611fc92f877f09ea1ef4a668c350292170427f8ca918ed01ae2f5965b280a1ca404584ad132202448c789a9042a47f2028d68d00a212b4ae28091031e04ba028d8f902e10056158803d02ca4a3c01d8375010e12bc04e809b00a2439c6c6806b29c60754b0e9335031203ec0cd801510ee1a0c2da85f50c9a07fc81a91f9008205740fe8ee1041a3e646848f231f2108367598ef70fd62a8c69d41fd9eee3fd47f88aa31fc5005625783750ce61b9c24884310029075603594e302ca439c01e809b095e00ec1ba808703fa19cc37384910ad2138c21a81d502a907f60438165095e00f404d90e700d6538c0cd809d00760dd407d800f10ee15bc0fe419b8cf219fc2b9819a83b7008c0ed922081971274065406b82ca12bc04390e70cee124401e809b0cfa21dc2b28d8d00760dd403589290cd2165c44091cf1f1a0552035c165013a00ec1ba80fb095e021c8738677092219f443b803d01361594340806b001e07f60aa81bf06c901ae0b284af010e439c33b8491007a026c33e88770aca00ec1ba961d0312043c2fa81ff23f100ee01e9633007a059416784af0136014401d8ed90dce473c1c9815502ca01ac85f82cf00a200ec76c86e710ee12bc94784e9072619340fe87f51f1a52020fed94b11da1d1a035c2cf00a200ec76c81650dce21dc03585b5095e0e4c8e7809d251e13a40ff91f902ba3b2c7bf81fd0a524e1468f41ff82ca1b9caf884af0726473c01e809b251e021c03d94a901625bc401081550246122c9ad90e080f74dbc0568d492442042c10f802a80a300f40b284af2306472c106847500a1))) (q (ReplayFast.packedGroup 6 0x452095c87702c9015e0b2802902da05f400284af047603b402b812b0122066c0bb41c79f421b0c7cf404581da33c4022989b02e703940b9417782ca12bc048800502ee083439d419b802e0e8c226417782ca6344257800521ba08f417882f305420d7c1e096388257059408ac093095e045202bc165047605b4014817d012612bc1019675015a015c08ac5f509b1015e0b28089047612bc10180ed02fe024c3e0800519e20244c6884d9299608f4106873b00ae051c20b997d0cae1c2c284846d01d6059411d80ed19e23c140ca8df5139e224cca28fba80af0224048820d0e760e8c034893706860654a41906a805305940b68093095e13642fa856f005200849f7814f02ca08ec2578203012605b40be84d90bea15bc01480ad008242cc21f809b0ada582c0bf87c119e20cd420b830b31b60c3412d8195045637d401792a900d900a60b284af012605b426c85f5012242cc21f800500520454aa6848e80530594257817d02fe0014049816d09b217d411e90dd0a7215bc859843f013610f42b68d8d2c161f04090802900ae059404d84af040604ac10e97672fba0bcc1a18387327d04ae0b2823b19e23b640cd81950255015e0b2960b047633c420b94f131b600766fa8eb320d63e8c17b902a800b05940bf84af0dd6659cb16809300ae05f40b6801d038e17d4002843d2ca504ce74b80bf9b1a059200ec16500ae05b474f816532ce024c02b816d003a17d40ae85b50dd608ec6788d8d039205dc01780bf02663bfc91a8eca82ef02240b28057012636349a6996702da00742fa823b095e03b40e998d10ea233c40728df502e7372c6f98de909fe084205fccf1008a4f1cc4d40459f8233c200ec165311a015c0b6817f095e58b437581d30406363431f801d087a011400a815b2666122c033404582ca623402b817d01261bac0e9817f095e080c01480bf312613e421a8413066a1ce40f88754803b059402b80931b1a4d3425781ed003a006c0bb401d82ca015c049817f1b1a4d340f681d3095e080c31f8015311a05b4cb386eb008a11340ad8017003a4ccc86e98930916150ca03868303e20bcc4038754808b07b4022405782ca024c25799670dd602c4010801726ce015c0a7811b024605cca26977082e7059429c85f502e64d6c226405782ca12bc058805902fe1bac1018057048a53c419a40578dd6015cb29424582ca12bc0bf86eb016201640e3828d32ce09143438651031e17d2122c165095e05fc37580b100b2071ccb3823b051a00841018249061e51541224249874e0ef20e3c16503a608ec0e3982b30790916bf185f482ff059425782bd02fe47e2120c02f218d08260448165097208240ea42318c4a091a097c12f3279027e04f8164830b059443b82f905fe557481a409f813658ec04f409d813a0592097c165001204ba04ec2c1013904be09799b0827347e4178835e80fb0504000401989a20064ab3850f154900662888515154100060b281850012006405d8cf1000212e48fc80b1002e433c04d8155027200ecac68297077203b4123807d1df23b142e6824080fb059405d84b9000247e400480190162005c867809b02720554ac68247030a33c485682a500760ee41df83c5075a03b403e85cd04623a9c120c075044508c64ea89e913a6275c4e6876d0ece08c418a407d80fa3b7475786ff2df106160b28009003202ec6788001097247e415280b1002e433c04d8155027200ecac6829700823a4c7508e91046200c44b596f8800333c400480010077039474f4001817648bc0b28185001203b467880bb272200642bf815506ea563401d91e10412439c1d683c5077e0ee41208877048e0914a71816f0a16241c021872123b61f141ff87f90e820cac164800104926454585824f8a1e2c22124c0ed19e23a4c7f885cd09e648ec59d8315166100065ac8b0716aa2cbcc8a82130d2a0002122c08902ca21dc9c89173048a169434f808302e909160b284b90b5214ec27c872306be206499f80b30de109060b280190012055405d90e707720f1410491e106ea00ecac680ed2722178c2cf859902ea0904c7d8083016618f41fd923d015a21e426886b68483439cb3594e309a2245c0218223058d08f64848164844727944eb82e7139906060f483c88177002406981ad01760d140c041ad828203b205dc009003202ea0c4c12f02c906060a08cf081a700240698e9e82833f0c0b240d38032034a095c16504764c32069c16500123f0c0768cf101ca023488e96848033025c049801902c903167ed877d2e4d025e0b282b1044608f40c482c528e204ac04984b90a7e060400481750d42025c069929f024605040d6831b075a03b406289cf13d2275c19d89e4847f2c945758b2916322cac58083e50e8a1f8cc8a82e2847b53ac0b241898112059411182c5056251c4678812b260e024c29f8181097200240ba86b30d42025c069929f024605040d6831b02860eb40c480ed2722142c382873b31b606544e74239a722142a111c165030212e48fc41899d4209bc6c7414187624ab2049c2b102ca022425c818123f20b0411c8059002e14fc0108141044604bc94f812502460174020823b19e200240ba803703320c6c35787bd07620e941d584fb0a1645cc076870501264a2c226873b142e0d7cc6d822b032a37d4017806d1052209c41988a70312) (q (ReplayFast.packedGroup 6 0x48bca788918805b33c482f99451be100860108165047600a437684af09b217bc06d402182ca12bc101804500521bb4016964d003605fc02b841f061602b4010835b00bd00860b284af0126006c01080290dda00b402b841f061602b408584d90bde08ec02282032c9a16c406880cc821705940f892850eb2048a068c1650052006c0108d8d095e1bb40498a53311a4af41d881230a8253e407e40cd82ca00a4376802d095e13642f7823b008a080c0bd964c80af059401486ed095e0114101802d21ce006c0a7805708260c2a02bc16500521bb425784d90bde0084c4680ad02b6046a016c16504b6006c0208d8d095e080c01486ed09b217bc049988d008a00140bf823b005a47e40ae8413061a08ac19a982b06b6015c8a6922f059a043c40b81750eae07c202bccf11d6600c403688291066626c6f48dcb1bc22a8c6cd402d82ca006c0108d8d095e080c31f80290dda13642f7809314a60b4c3e2804502fe08ec05682f3005a015c091854303e203b40688b4716862d1457780cd167d034616980d115fe2bec57c8aed01ef1d2c1ec82d681a327944ee89e313d603362c5869120c1015e0b283ad029d00b63e2811b250a1af440b833506ba2b3c56c8ae315c22ba457383d70e8a0b5a00dc165011212bc01486ed09b217bcc46800501ee08ec86e801b029e00b448980a500ae0bcc17880ed01b624640ad8ad715c62b9c5688ad907a6102c1be88912bbd015e0b284af016200a437684d9311a024c066402d82ca006c257820300521bb426c85ef311a001411d805701da036c01640578112059425780b1245e00f4087810b00564d8c0ba402d854224640ad893715a5006e0b284af21ba02c40ae8d8d00521bb426c85ef0b6a024c529988d008a001411d8cf1229a006c092810f01da036c0ba820d047a020ca7883a3089a00b402b822b05e22d8408e935f1125015e0b294f1083e16d411d8cf1061e0efc1af87350ff63acc770805300ae3e6417b80531bd1006e0b28029083e12bc10186ed09b217bc022817f04760344187801b100e0f04076835f0669006e0b28029083e12bc05886ed09b217bc049804502fe080c19a801b02ca01142a1811903e20f2c1a888168037059411d80051b1a00a437684af09b217bc06d80ed01a25fec20f830f229a0dd4101863f311a0b4c0ba83a30106113400d81210752621c5688ad515be2b84109823481b700ec67840d182ca00a420f914d095e43740588d8d0dda13642f7809314a662340228005047616c417880d1078e04640ba823d29e259e46788779100e1e1432b870b09f2047444980e5310e2b7456d851115c903460b284af008a0d3411e40918b6e14a412040758c86036a038c5c31e4500a60b28093005212bc16091f902da059437281ff0bea04aa014c165095e0114101802902fe0cd404980bf14a63c2c03a87c1000a08ec67880710b82034408a961d02da108c8fc82f5028e134404897e30f36053c4cd95c72c160edc0b4993f184e30a42898b1a81230594257817f047633c400280930f8200a403a8f0b017e294c03880d1022a05b4a2480210b82108c0a380910a8613448fc82f5002e0d3c0de811b03ca5b0ca528446828f05940b6821503961e6c86f883c822b045405c8f82822b3e947c28e1f1f2903460c985f502ca08ec67880e5032617040689843205103460b285c1095e294c11d84ff01da2d6a038c165017e3c2c03a8093000a08ec67880710bea3e6407285d9209a417c80f8767266e37a48a680ed0f362d8a038c09300ea41340b28029095e05b48fc82f52892008421180931e1601d40bf87c1000a03442688091022a070cbf181130f363b440388c71185a0de4632411582ca12bc0bf816d2892008401480910a8613448fc82f5002e01d41a781bd02360794b61913b089103460b2816d042a072c3cd90df01a101d6014811502ca5a347d1816501263c14b46823b19e203942e18074822b059401498d12d1a05fc04987c1047633c46c6813f02d63e642ec811481731e8c27f80b9302d04fe8308df31f42651481440538092014a08ac16519e25a34072807581da01d202bcf9b2042419407289eb041e279441386912ad901160b2805902fa02c2014c165095e00a40588021002e04ac022805717aa15bc22640578112059402284af005247e4058812b0046005c0108203215a18fc0bf80930f8200142fa844d2c16024424585430c12529402b811b027e06fc0de81170e6249ec1af82f106f5015e0b284af005202c40958045002e05fc04985f5089a001401080910a865294b0581e5083a015a048c089024600dcc1f404582ca12bc00280290162008402290d7025605fc04987c1216605d40488543087a17d4b0e8115023604fc0df932325c20a841bf411582ca022404984af005202c409580050042011404885f502ea435c0bf81e5083a0454381805500ad04560b28089012612bc01480b1025600140108045012217d40ba817f03ca10742a090d702f2015e10e8f0a808b022424585ff024600dc32b402982ca024c002817f095e05740be816d0052015c08a809109b205dc09281470ae251e40b2823b01da17fc86b84af09b216d448987c119e2195c3848d8d0a12066c1f581c7008a30540b9419b9e0a37d47d19945205505de0448165095e0244002997d1f9e51e208ac16502da) (ReplayFast.packedGroup 6 0xbc0284029805202fc140402982ca08ec6788021005e01a403a809305560a540248009052600a409393370dea09e4414889710660abc133989a812701d4049800920bd024e0b2807500d208ec6788021005e027441a87fd1f3e049c10790210126009c37a803382ba00ca04ec16500d208ec6788021005e565c7cf409382ca0224257807520aa075482f40758afe01d414080438036010a03acf0d1dc6059411d8cf12bfe22a4034852f259d01a60028f5e80c7059404484af2c9e0084002823b19e215fc2e087a309fe65145298751195617ac73c4051824e0882021c6e5020100d60b284af004208ec67890dd01260104a204021806a059415880212336005c00d81ff013900d60b28035056212bc01082c123f205748cd804103a6006c0b18051040600146c38dcd1b3a4cfc06f8dea806b059415880212336005c25782c123f2006c3728005006a58bc04e80ba804302240b28051056212bc0028063002a01a403a808b018607740f48ed50f36027c21199bd00860d3c4d881bd035e008443b404382ca01d404f84230562018c25781dd0186244c0668185008603ec1af40cd813e01d403182b102ca108c25781dd0186244c91790e7008603ec0d98138813f05941588075011612bc101927a80eb01a403a806280d3018c00a80511e1a05940288063056204ec00a809f28b23c0411d80ed19e25ee4257964f000a3c3c0448165001e3b543a894db0f462d9459e80691e2a2db42038383168e2ce4cca90c8813f0054104807c80c701446b882b100c6597c05d40639bd2059400282b1095e080c3759967013e17ac02e964f0b6a08ec67880d900c603346c2406382ca0ac4cb3809f0bd6001425782030dd6372c02ec165095e017485694231a92018c06b9072819b57fc45688e109fe14bcbc48bb71b41027e10d8d731ace059415899670b6a001411d8cf1013e377c6c0852f176e4e146f38161020a365a04fc16504760adc678406382ca022425790d9299608b4066405182ca0ac4031810501de027c00d8d8d0012001411d8cf11be601446c2410582ca17bc5b840ef8562018c6fa809f82ca12bc04582031226030c0ee922f21ce010c07d80ef05ea0bc41798877037a027a077c165095e022c10191f9036206cc0d78185013f0d7c93d408b82ca12bc0f5401b82ca50bc372800910ee248400d407182ca058c0fe406380c6022c04f406380e2018a045c0710562022cb17806380c635b2049c165095e0014049407181160ac4b0881650562022c2bf810101de018c11d8cf11bea623406c864300e20414085407182ca0ac40028063011615fc08080ef1bea623411d8cf1021e35f46c080711cf1043e0b280630562022c2bf810101b2190c11d8cf10a5e093408740d99b3e170c06c410f80c6359a085c0051b0904160b08d97189a364a080c165095e080c00282c1233647e402c911a81df05943e2857f0116018c15884af09b2294c2da80d90d861e8c0c880ee81b30594002823b19e236246cf89011b9d022e044816505621b9437684af01161d4403180d881b705946c682b081b337a46f9816b1be9022e04482b101161774376950d0dca1964080409f80c602ec158408b80c60ac405d82b10dca1bb403180051bd2366c6f98df51b0a3784388864309460584c2991d480c70ac403181650112244c0458021095e027c37286ed0cb20014873828b06023aa4007815501b20d9418e999b266200d206cc08902ca12bc3a9856b0f2e08340ba408b9226022c75494590355034606c831301a103665b38b270cbe2daa068cb171666197c59a408b8cb2022a066c1652872180c056d1b702e9022e917816506ea21dc00280ad02a9018e0b282b10cb2022c43b807500c6005c04d80ad8aca15bc0ba8165122607e406c406382ca01d4b1784af28b2593c81a919b054a3a7cb7c886f120621cc8e180051da602b47468e8f00c63a1a056c26902520d8c36d839d1e090276002822f219d024e81a830d23f201645c2408b85620014744808902ca022ca2c826903a200840ae84af013e049432c8d8d03aa3b4c1b1944510e6213c082852f1dfd022e0b284af013e0494376800500fa055414590cf002e40d415296f910e6431477b8eff23aa3c2a03ac00523c101b6098826d0115017e3b7864906c60e7c47f88d90cd6603c2ae4057b396059201ac32d265500b60178196800b00141584029806a0592010c165095e02c48fc801705ea433a00dc165095e080c3728163058247e4b01863d0e0e194cb25400582ca00a4376988d012612bc11d8cf109b217bc00282c123f20574010801b02ca008400284af008a00a437684d9058206341018413013a08ac8fc815d233601042da988d012608ec67880e5005a3abc7918eb0805b00c40368827114e4b5c77f402182ca3634770401b9f2216d47918f98800b059401486ed095e13642f78d8d311a024c002823b19e2006c0208021024a48bc0168f9f1f063e4409f80751f3100b60b2802100ae00a4c468125245e36340498005047633c4016805f015a04d4ca282f71f9102b60b28029311a0084092922f1bc205940028029311a36343768021024a48bc25784d90bde08ec049802d00be10dc678813f1bd2127c4d1405f9b9604d480c402d805a373409a901a80af05942578045040605fc19a8029311a1bb426c85ef024a)))) (q (q (ReplayFast.packedGroup 6 0x1c1158247335e541c0ef88f328f211bc88184ef01660e64013825b1dc201243ff8d6e804f001401d80d1004e3fe41308df0800f001400f815b02a6018401485f50dc258fc076868d19e2001c40895c7100e1fec01c810d075a081c3b9803b047d00e60448165000a12bc0ad81531022571c2fa88070072124432087352c7e03b409285b519e20f2412d829d007e23ccb88931d08de073c81a82a5000a49f401d8ee13136088c0298db6807300142a0811307920a7492d9478800f00140b2963f01da007c0a980290bea1b840ad80610f8a1a346788047007600e4b88802300f60c640034039800a0a743b980391d65011e002803f053a1dcc759803b00732c045938b23164a64541198046803f007cb1f8038808f1c4c16c40398bd217bc0768cf1310e00ec4e4401f82ca00a400f84d10892111400b90350d4205d42b084350bea512463c401f82ca00140448029095e00e4a3c946f089a294c00b9889339a011c112801f053a1dcc02687030e760472026d94b3026578408e404782ca022400284af311267340588a530bea51240dc81b703d2010cca5864d053a1dcc4f79891023a30c41e3404382ca194c05640398112059425780390e0e038421a403982ca00a425780390bea02248b44039811205942578033006a00a4b1f85eb216650bcb0898fb087e582cce6994b031e00e40448165000a50bc0f480b3323e0cb4021829f0632103c1e5404381120594002832d03d206ec01180b1037208741e68ec907223b6406281db03c100e6002829d0ee627bc1a18390806b02240d2403382ca42fc326856100cd00a601485dd00f900a6004963f005251e4a7180ed01760224002809700122354998986d02a21e2caf083c50ee6040a014c089242601f2013cf9f20aa37c44ca905e80430014604401b96422c8c5958b1716522c7c2c098e4800b00a400280271d3d00160b282b1003612bc85e8005083a06e401a91f8800b059415884af0116080c93d808902ca00cc06d82b1095e006c002808b03d2041401c90e5069a010c14683c7079204943b180471dfe059401082b1095e006c85e85b5047633c429482410ab6233c45395ff04ce3aaa023c1650562006c375996b1ded010e023808902ca0ac425780050036022c0f486eb32d600cc010808d047633c40ac93c73122010c1c687631da20244767404782ca0224158801b020a1baccb584af000a07d4021c08902ca0ac400d86eb32d60014010808d31220564257808b03d2041410e80bc8073006c15886eb061a59c401ac2a502ca08ec6788021005e0014744928d1da500ce0b282b1095e080c00d86eb217a074c00282890066017412196ba80670594044801b05620a2401386eb095e42f411d8cf1251607cc0e48dad0ea619040199261020a3a6c74e8c4d1d2d00ce0b282b1095e006c85e86eb03921894144912704065d5ca78927b0be9009e0b28089056212bc101801b0dd642f40e98021011a00141698193004e0a2489381e90052017431f81f303924f2c2fa87c50f1220342e98157009a27d45018a0901ee2802014c01b0562597c03e40279d66059415880bf004e0084133823b19e2064c00d81d3005e0234002813f0052615404a40298042099c0c9801b05621bac41c883510461ff499382a50069009e0b2823b19e2039401082670326006c15884af217a16d4017808d000a597c388989b106a20dc3fe91b90dea00cc0d3401b8562059404480510086009c00d8009095e04143a880bf0052001411d8cf1008e190c0318f051dce313401c406380123bfc0b286c30c8616d425780bf14a6008404680050f46018c2c18edd06ce475448288d7119e005c4de95ed23522704305998080c71e8c05c862280a3010c01380bf003600a402381650c8621dc08280091dfe02240b284af0ea2294c002823b19e201440319817007300e47ab406382ca0224257875102d64072028c16501121d4411d8cf10b6e3134c218ee6808f010c01380bf003600240148ee50c923c0c0b28005047633c462680391ea9010e0218027017e006c7728029004e006c02180470a4e00243248165047633c41268f02808f0594cb586c1020a02fc0048021047633c401781750c823b94024804700a20a0c0318039025a07dc7824063800a3a32028c165000a08ec67880511e69011e0b2996b0d82002405f8021029a021cbe2404382ca00a4321802732d61b0408280bf0086011c0b28021047633c4017828300c648547b24063804200141c54047811205942578005004e022c0f485eb00360024082875105a6080c0148021011a09bc02380690306018c768406982ca3b64031c0e924f5010e013801b0052059411d8cf10c86018c126804280c7041405f8005008614bc0318f628087002477f402782ca022405f84af0042009c0ea80d2804f059401480430c8600140138e79047633c409980391f31014601c8ed0808705940448027017e010c7c280051cf212bc0108029047633c4017864900723e740cc81d51f523e540e38f6b0389009e02180bf004e40a40288028808702fc0388042804f00a4013805182ca08ec67889430041009e05f80051e7a0594044823b19e2039401486430d1a008405f84af005e049c028808f106a20dc3fe91b90dea0104058815d004e069c2da85d916e24094057901c80a3059411d8cf10042) (q (ReplayFast.packedGroup 6 0x14257800728ba11bc26c800b0dce009c360963f1d923fec7f1802914a602e47fa402982ca00147648cf100124e447bb80e50bb2277c06490df01e65f92013c08902ca1d4405080e6804702240b280050016517400384af09b211bc113947902e21b9c3f3803f2c7e008c0208085004e07bc33f805b0f52665403f402782ca0014014402382ca0014257800709b2002c01186e70fce00fcb1f9507003a009c1cc807f286219fc3d4402b84e6286a00fc16522e64e44af74017802e2c2a00dc51d0a2e2fda00bc24f160d002e0b2800528ba58fc0058007095e1364378801b002e00f421f9889016248843b9829d2f26040c8258805003e571c028401f863600aa00dc165000a12bc003802328ba58fc00584d90de211bc226917300360a6c87380c5003e0ca418d8a4100570014062829b19e2571c8258805016e612200fd1011481006e0448165000a12bc003802328ba11bc22691730016006c05890352442087c195802b2202495c04d80388037059400284af000e002c26c86f12c7e33c402d801f0652106c16491f90036018c3b9829d00a21cc46478067009e00ec4e7406781120202031c165000a12bc9178bcb1fa6050c03e81e680a30224b3c8180803f00140b284af004613643789101066a006c0b2999500cd006e002808919721ca4040400b800a059400384af09b21bc401f94790036002c011801f22020104028806300b62e6419a83b30782019eb73881907f247e2031c165011212bc10b4051810a13941b480c080830594002820b263a075c910401f82ca00141958319263a4882005c165000a006ca3c803f28ba001c25784d908de089c0058023003e026c14f8029b2ee2e64910401f82ca12bc00f80d53111008e0b280050289007e0b28089066a016ca54822924ae50d2005c165000a006ca3c803f000e517425784d90de211bc113963f19e20cb419591732442008c98e8b990fa60144398834f053e48bcae488190052020c005801e805305940ba9723018d006e0b28005011251e4003945d095e1364378846f2c7e66bca83910322e6007487a839904960d4c00d802728620a7c0d4800502ca48bca3c8007095e1364378963f19e2664440c81f10012007e01d801e804f00140b2801d000e12bc910401d82ca016c10c90348037059404480052b1a66bc8b991032a0e08ac25784d90de233c41958353069a0d6491080412862096c00d801d029608dc0f48027197253e2013c3cb024a1ffc1a2801e803b05940028089095e079c1b498fb086a045c3e187291031006e0028165001205240e683c5086a64e2003c08902ca0014b1f8cf1095e00a4003801d003650bc490887701666734031822b048e4394cd790f50732092ca3c90e306a605b40e681250eb610d463c84910d424374020943104b6198c3d4802680c700140b28089000e006c0ce801d095e018c01f9479323e019c53a9271053e47d41a592c328925ddc0e680e102b1019e0b2808900c600fc00d8921000e02aca3c8877033a50bc01484af323e0c6420c820b263a0854bb681d9016240d40f481af01c21a841e580dd0145018e0028007033a00743b981650052006c25780071b1a248400e963f02ca294c0ce806302ca0224002819d285e33c4ae390df21d657840e5816d03d202dc14e984880c7001414e8a4080c337846cd8de91b961734072807280bb48d480c4051807e5f72026c00506560cbc2194047811205944b6820523f1006e0448165000a00a425780071b1a294c0ce8991003a58fc67880ed0076011c87295c701561d0caf08329339a0a743b9801b1601011e0b2963f19e2001c6c6803b01da00a42578a53003d00e614e87731481007e4f389df0a2a277200ec16529c648bc3ad800502ca48bc003899121ce0074ad394e309de00a44dc95ef10ee582c354963f19e25de43d48f05032a33c400f85b7006b01cc815401f9f2e044480e401d81120594002922f024a538c003899110ee582c35490e704b6005401484af1fa604f4699857d014a55dc63c80b503621ea400f400782ca02240028029095e001c00a887921ce538c91784d104b615bc092801d1fa604f42be81bf285e248405580a5339a636c00fcf051db2005477e8e8f1e1e14a402f401d81120594002963f0052001c00a887921ce26e4a71922f003a15bc257829b014a134467880ed003e08ac01d8ec302ca15bc2da84af044659b498e80b102ba3bdc77f8f231dc1007e002963f10f203b491794e30ade17d426889b921ce16d4678801f2a0e440ccc688170f4200d40728e971d3a3a6c0248529019500d691794e30ade00cc27780150b6a3bdc7838e9f01323b4a019c0051d85007e01d89cc803b00142688cf12b1a0ee41e283bf01da091c00e801f006600ec1114033800a0fb458699b31621007e0028c0b19e100760028a31322a0fb45b49951166d001e0448165000a007c09280292c7e33c425780070bd606fcaa1942f124206cc05999cd0162005c011804108921134268960b006610d4c7d994b006a063cc6d81591d920074b8881bb0456096c013c7ff124235d200ec0b719e1001e0b28005003e00a4b1f8cf1095e03b4003856f0aca17a4a3c946f217e0a743b98a53048e0074759811d0076571c0d08b1703c62c8a003c00502ca007c0ad806106ea00a42fa86e10f8a58fc076812519e2) (ReplayFast.packedGroup 6 0x6e0b28089000a001c87380172b1a48bc257800109b21b04312861f0c4e004423780a1031239e4386853b046e1a7c37080a7015626ecad387a91f4e00847cb40018282000400d402180da3b6200dc01109a2006c0b28017002211bc0038625095e294c00280231eed007e5fd8c010a2614445888c031819006e0a08cf10006366c0b28005000e005c87382010282245cac6922f002211bc0599131095e294c2688627087a1104076801b0d6e24a4162801f1a5a15c4c7095a7043a3a9200fc15503da47f200dc165016612bc02388030ff654643d9835f02aa011419a4017800a02240b28007002210f4237814119e212bc0108247003e0054873922f02de442c012801309a2005c00d8bcb053617d4076814307720efc1e28545008618a4390881706be1ecc359805700b240d200dc00502ca005c0088007087a05046788021048e12bc237801f002a05bc012801309a2442cab281f101da3e8401d81b4802f05940028011000e10f40a08cf10042091c257846f003e00540b78025002600062ee800080272ff43908c03002e006c0098bf8804b059411c8a52802305046788003002200f46af401182ca0224a2e84af004a007c191803509220124097801080930594003802528ba111c3968625003e0c8c30f80f50cad00d60b28007004a5174223872d003e48bcac683230c3e4acc0aa4025888e050467880031b360594a2e80070e5a12bc26b8a1702ea158427180152216009403e8544804b001491790e7002a5b5200fc14119e2366c001c025003e0194003803500061894c8a8040806b059400484af1b1a294c032800702be17accb5843d0032010486b8721100a64548b385748007059400484af1b1a294c03280070082645401f8627000610f401a88770032300c0248aa113b6145c54f40498092143c28989de80932aa428e89dc803300645548a9f0a362aba01ac1650112001c6c680650082645401f8003087a189c00484af14a6182c2f784d121ae011c02a8035009240aa01ac99b07d607040df86d101e2118c01a9054809300bc835906320b209ec09b84ff019e00d654f85551561000e0b28009095e3634529800728ba111c2da85ef09de002c86b80470fba000c01a9062808305940028009095e3634529800700820124512801d221e43d400189d8809305940028009095e36345298007087a013400e910f21ea092c1a9890701e203fc26882e5155901060b28009095e36345298007008210f4024804d9452289c28785130a2228ac4e68a2f0bde437a024c005003a245c88790f5023901060028a25122e28f2014c00500ca03b4bdc8b1b122e2c1200fc0bf004a023400380290c4a645400f40299d4200a47488007004a461c41c802f0c165b82014c029004a461c41a87fd005e00e401d94e11f0500e60b2803f08de01e4a684029800e182c01281371f4100960128029011200140b28d8d000e24840048ec9009600e42e585c100d63fba01cc165000a36347f1808902ca00146c68007095e00245298921008e435c0258ec9005a00e4a2e843d000a059448380091fea647c27f83551952042201cc005001217ac7fa8e1f1fe100b60028ff8805300147bb4025800a3ddc012802782ca0014013944d1ff1009e0b28005001212bc6c68a53004e3fd40b28005095e00240238ec91fc600145db98170a5217ac7f84025804a009e0028ec6804b05940028659005e001c3058643004a65ac027968d0d823ae4137866711fe46fc04a812d1e5900960b280051b1a3fc40028643001200946268eba804b00147fa401f800a3ddc7c18d9b1992098495440138a262ffa005c0890345001e0b2801311e6001c6c69479003e13bc00584d10b6a58fc67880330052009400a922f2b1a15bc013961d0106061c0ba4027804e008e7c18f9900464512013c0e5004e01cc80c902701323ffa013d04d20be0264768402582ca00a4019801311e6001c6c69479003e13bc00584d1004e58fc67884af008200e401285e900c200bc0249337005a407a024c05d209900960448165000a00fc67880ab0ea20094cca804d00fe4882020c165011200a4019801311e6001c6c69479003e002c268803f2c7e33c425785ef01561d44020802581d641b48158df5004a13fc7824025955a2a1417380248083059400285ef095e06e4cca80b1295201fa01cc13f1f06366c7cc84ff004a2aac55682e70d961a445428fa310062aca014c01311e6002c268963f2c5e0002009c0130065009e0b297730c7e016c81a4013800a0594b1f8cf1322a091c6c68013004e00a47c1402782ca02240038d8d2052002c25780090bde1d4480f8a332055004eb1f8cf11d6600c400380490026009c95c802b82ca12bc6f986c70d9637c46fa811f289a37a491a8d9a804f00146789915048e0054013802300530394b004027800a00547e940239f421b1c7cf4013800a002cb1f8cf1048e645451284d10545002e0b2800528ba001c25784d908de089cb1f8cf1001600543738027005200aca3c802302e237d483690590176004c782402b800a1b9c6788247322a00ac6fa902b20da28ac08380250a2e582c86f850f160d00ae0028cf1322a091c373803900123acc01583611b3500e60028cf1048e05942578a53322a1b9c759802b1be6372c05c8de8805700ac51581070cfe43ac071402982ca))) (q (ReplayFast.packedGroup 5 0x34b41c1880b13d1004e6b78005800e00143128001028233c400c802f00663c1cc528ee0800b05046788005322a00ca002c001028233c4ac280050026005401640198072006a00ac1412f5a33c2002c001028233c40098007000a064c07680151399004e0008193028233c4003801f002610f400c8261005100660c980ed19e20014a8240138002064c0a080ed19e2001c009800530ad004e011801f0002064c0a08cf12f7203b40108007004a17a400c8027221e004a013c19329cd0096011801f0002064c0a08cf12f7203b400390d701fa00660a08007003200240b7850708de2c1200cc003007e540400c4023803e00040c9814119e25ee4010802f11aa0494955806e8043001c01086250c1621947594021803e00040a08cf1005e489c414883327f2415200fc14119e2461c41a87fd244e0002002c005046100760a78164803701dc0b2401994a60592007c089001d005e04480a4802b00141f64011b32a0592006c00523ad002e0028430801300141234003895e0592000c16500120004001922f024a439c12d8d332c3a15f477b8e891da614b402f400980060054783400382ca001404484af00020024008945d0bde011c00c9493000e02cc529942f002e435c0af814119e2000c00d800b001a37d431380550fb9006e00281650112091c0fd891721ea092c31380a906a60154062805103165f8c8fc80372bb5002e0048bf117ea2fb4288851917d62c1400581b717e62ecc3e3858b1e0900660028165002e0004008945d0bde1bc48594017800a0594257800100120044a2e85ef008e001c85990d7028233c40018659046219ec00b8bf117ea2fcc3e38df4802300140008009028233c40018007002200646dd80270c3605940b390be803300140b28089000e050467880030022005c0008009095e11bc529843d1be2372c31282310c42513400c8eb3009600c401540198026134400f4017800a00343128df0802305940028089000e0504678800300220034313865900020024257801b21ae011c6fa8017003217ac268805507d500660b2801b0002001c86b846f001212bc529843d003221da00dc005028233c40018db902ca00042f788771242001c0a08cf1000600442378dcb001212bc529843d0c1637cc6f484ff2bfe22a40cf90a505c200645d18a84802f00143688db8802305940028001001212bc2378a53000e10f40a08cf100060134020801d134e43d461280f88003050467880031b3600140b284af0002136400380170c4e004421e846f028233c4ac6801b14a600840d689070e6a1d04195832903ce4cd401d8f831f323e442db80528043050437080ab29cd) (q (ReplayFast.packedGroup 2 0x40c980ed00020504678800300126454c2b4003801600140078d6f0006001c3128375002e00040c9814119e2439c917820102aa00741b28011001a5cf2007c00f0025002e002800b1ade003eac68ed2801700040c9814101da33c4072803f000e000c1ba84030026439c9ba89d70402003c00589d313aa) (ReplayFast.packedGroup 0 0x15880330282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38483 : (runProg 6 (evenMask 217) (s38483,get4 s38483 0) p38483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6217 u10 10) u52 52) u74 74) u116 116)
  have u89 := (R (R (R (R Z6218 u10 10) u52 52) u74 74) u116 116)
  have u59 := (R (R (R (R Z6219 u10 10) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R Z6220 u10 10) u52 52) u74 74) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3299,Z7703,(R u1 Z3 1)⟩,⟨Z927,(R (R Z4763 u8 8) u72 72),Z927,Z927⟩,⟨Z1618,Z5393,Z1618,Z1618⟩,⟨(R u121 Z2523 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z191,Z3550,Z191,Z191⟩,⟨Z1114,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R (R Z7179 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨(R Z639 u5 5),Z3818,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1242,Z4937,Z1242,Z1242⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,⟨Z1506,(R Z5092 u36 36),Z1506,Z1506⟩,⟨Z2388,Z6926,Z2388,Z2388⟩,⟨Z3195,Z7455,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z7788,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),(R (R Z4787 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z5457,Z1648,Z1648⟩,⟨(R u98 Z2584 98),Z7074,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨(R Z1146 u85 85),(R (R Z4869 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5787 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2836,(R (R Z7199 u10 10) u74 74),Z2836,Z2836⟩⟩,⟨⟨Z669,Z3854,Z669,Z669⟩,⟨(R (R Z1356 u74 74) u89 89),Z4959,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u44 Z2242 44),Z6850,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),Z7312,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z789,Z4394,Z789,Z789⟩,⟨Z1527,Z5171,Z1527,Z1527⟩,⟨Z2420,Z6945,Z2420,Z2420⟩,⟨Z3211,(R (R Z7484 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R (R Z7812 u52 52) u116 116),Z88⟩,⟨Z1029,(R (R Z4805 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u98 Z1754 98),Z5492,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2700,Z7122,Z2700,Z2700⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3691,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1184,(R (R Z4891 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6714 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2859,(R (R Z7233 u10 10) u74 74),Z2859,Z2859⟩⟩,⟨⟨Z701,Z3884,Z701,Z701⟩,⟨(R u27 Z1400 27),Z5005,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R (R Z3102 u108 108) u116 116) u123 123),Z7368,(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z822,Z4719,Z822,Z822⟩,⟨Z1544,Z5221,Z1544,Z1544⟩,⟨(R u44 Z2441 44),(R (R Z6988 u52 52) u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3262 u123 123),Z7541,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3475,(R (R Z7844 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u21 Z1098 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1801,Z5659,Z1801,Z1801⟩,⟨Z2768,Z7158,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z574 44),Z3754,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1212,Z4916,Z1212,Z1212⟩,⟨(R u121 Z2093 121),(R (R Z6749 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2893,(R (R (R (R Z7261 u10 10) u52 52) u74 74) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z728,(R (R Z4023 u8 8) u72 72),Z728,Z728⟩,⟨Z1447,Z5039,Z1447,Z1447⟩,⟨Z2356,(R (R Z6903 u10 10) u74 74),Z2356,Z2356⟩,⟨Z3155,(R (R Z7393 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z896,(R (R Z4745 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1570 27),Z5366,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,(R (R Z7023 u52 52) u116 116),Z2465,Z2465⟩,⟨Z3278,Z7655,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R (R Z7728 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z932,(R (R Z4767 u8 8) u72 72),Z932,Z932⟩,⟨Z1626,Z5401,Z1626,Z1626⟩,⟨(R Z2537 u97 97),(R (R Z7048 u10 10) u74 74),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3574,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1134,(R (R Z4855 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1897 101),Z5749,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2804 u102 102),(R (R (R (R Z7184 u10 10) u52 52) u74 74) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z644 u5 5),Z3824,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1250 u72 72),Z4944,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6789 u52 52) u116 116),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7288 u10 10) u52 52) u74 74) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z772,Z4178,Z772,Z772⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨Z2395,Z6930,Z2395,Z2395⟩,⟨Z3199,Z7463,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7792 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z985,(R (R Z4791 u8 8) u72 72),Z985,Z985⟩,⟨Z1652,(R Z5465 u36 36),Z1652,Z1652⟩,⟨(R Z2589 u116 116),Z7080,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3644,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1985 101),Z5820,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2841,(R (R Z7204 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨Z674,Z3862,Z674,Z674⟩,⟨(R u91 Z1379 91),Z4964,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z6855,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),Z7337,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4542,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1531,Z5187,Z1531,Z1531⟩,⟨Z2429,Z6953,Z2429,Z2429⟩,⟨(R Z3236 u59 59),Z7488,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3410,Z7816,(R u1 Z92 1)⟩,⟨(R Z1039 u116 116),(R (R Z4810 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5568,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7139,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3727,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1196 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6723,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2867,(R (R Z7237 u10 10) u74 74),Z2867,Z2867⟩⟩,⟨⟨Z711,(R (R Z3979 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1404 27),(R Z5013 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,Z6882,Z2332,Z2332⟩,⟨(R u57 Z3112 57),Z7374,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4733 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1548,Z5282,Z1548,Z1548⟩,⟨(R u44 Z2446 44),Z7004,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3266,Z7552,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3508,(R (R Z7849 u52 52) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1814 u97 97),Z5691,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2777 u38 38),Z7162,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z608,Z3775,Z608,Z608⟩,⟨(R Z1222 u8 8),Z4920,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),(R (R Z6755 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2900,(R (R Z7266 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z749,(R (R Z4042 u8 8) u72 72),Z749,Z749⟩,⟨Z1483,Z5045,Z1483,Z1483⟩,⟨Z2362,(R (R Z6909 u10 10) u74 74),Z2362,Z2362⟩,⟨Z3173,Z7406,Z3173,Z3173⟩⟩,⟨⟨Z908,(R (R Z4749 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1584 91),Z5372,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2475,(R (R Z7027 u52 52) u116 116),Z2475,Z2475⟩,⟨Z3282,Z7662,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,Z7773,(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R (R Z4776 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5415,Z1640,Z1640⟩,⟨(R (R Z2562 u34 34) u52 52),(R (R Z7052 u10 10) u74 74),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3591,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1138,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1138,Z1138⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5764 u36 36),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2811,(R (R Z7188 u10 10) u74 74),Z2811,Z2811⟩⟩,⟨⟨Z651,Z3829,Z651,Z651⟩,⟨Z1307,Z4948,Z1307,Z1307⟩,⟨(R u44 Z2226 44),Z6804,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R (R Z7292 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z776,Z4226,Z776,Z776⟩,⟨Z1514,Z5127,Z1514,Z1514⟩,⟨Z2406,Z6935,Z2406,Z2406⟩,⟨Z3203,(R (R Z7475 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R Z7804 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z4797 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1656,Z5474,Z1656,Z1656⟩,⟨(R (R Z2618 u52 52) u59 59),Z7107,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R Z348 u72 72),Z3661,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1161 21),(R (R Z4881 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1995 101),Z5848,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,(R (R Z7210 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z681,Z3874,Z681,Z681⟩,⟨(R u91 Z1388 91),Z4984,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2299,Z6860,Z2299,Z2299⟩,⟨(R u121 Z2982 121),Z7347,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z806,(R Z4578 u36 36),Z806,Z806⟩,⟨Z1536,Z5196,Z1536,Z1536⟩,⟨Z2433,Z6973,Z2433,Z2433⟩,⟨Z3245,Z7509,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3447,Z7835,(R u65 Z115 65)⟩,⟨(R u21 Z1051 21),(R (R Z4814 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1782,Z5594,Z1782,Z1782⟩,⟨(R u101 Z2734 101),Z7143,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3743,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1200 u85 85),Z4905,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2054,Z6728,Z2054,Z2054⟩,⟨Z2874,(R (R Z7243 u10 10) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z3994 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1424 91),Z5021,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z6893,Z2342,Z2342⟩,⟨(R u121 Z3136 121),(R (R Z7384 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4737 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1552,Z5328,Z1552,Z1552⟩,⟨Z2450,Z7008,Z2450,Z2450⟩,⟨Z3270,Z7559,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3521,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,(R (R Z4840 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u98 Z1848 98),(R Z5715 u36 36),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2781,(R (R Z7168 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3786,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1228,(R Z4927 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2118 44),(R (R (R (R Z6760 u10 10) u52 52) u74 74) u116 116),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2907 u116 116),(R (R Z7270 u10 10) u74 74),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z754,Z4066,Z754,Z754⟩,⟨(R (R Z1498 u85 85) u89 89),Z5065,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2371,(R (R Z6914 u10 10) u74 74),Z2371,Z2371⟩,⟨Z3180,Z7426,Z3180,Z3180⟩⟩,⟨⟨Z916,(R (R Z4754 u8 8) u72 72),Z916,Z916⟩,⟨(R u91 Z1591 91),(R Z5379 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2482 u108 108),(R (R Z7031 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3291,(R (R Z7674 u52 52) u116 116),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3313,(R (R Z7783 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),(R (R Z4783 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,Z5436,Z1644,Z1644⟩,⟨(R (R Z2567 u34 34) u52 52),Z7062,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3602,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1142 u85 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5772 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2829,(R (R Z7194 u10 10) u74 74),Z2829,Z2829⟩⟩,⟨⟨Z660,Z3837,Z660,Z660⟩,⟨Z1344,Z4955,Z1344,Z1344⟩,⟨(R u44 Z2233 44),Z6824,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),Z7302,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z781,(R Z4330 u36 36),Z781,Z781⟩,⟨Z1520,Z5143,Z1520,Z1520⟩,⟨Z2412,Z6941,Z2412,Z2412⟩,⟨Z3207,(R (R Z7479 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3378,(R (R Z7808 u52 52) u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1018,(R (R Z4801 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5485,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7113,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3668,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1180,(R (R Z4885 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1999 101),Z5852,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2855,(R (R Z7227 u10 10) u74 74),Z2855,Z2855⟩⟩,⟨⟨Z691,Z3880,Z691,Z691⟩,⟨(R u27 Z1396 27),Z4990,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z6873,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3091,Z7364,Z3091,Z3091⟩⟩,⟨⟨Z813,Z4666,Z813,Z813⟩,⟨Z1540,Z5205,Z1540,Z1540⟩,⟨Z2437,(R (R Z6978 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3257,Z7534,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R Z7839 u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4819 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨Z2753,(R (R Z7148 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z558 91),Z3749,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1205,Z4910,Z1205,Z1205⟩,⟨(R (R Z2061 u72 72) u102 102),Z6742,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R Z2884 u52 52),(R (R Z7247 u10 10) u74 74),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1428 91),Z5028,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),Z6898,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7388 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5352,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2454 44),Z7013,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3274,Z7638,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z187,Z3539,Z187,Z187⟩,⟨Z1110,(R (R Z4845 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z5730,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,(R (R Z7173 u10 10) u74 74),Z2788,Z2788⟩⟩,⟨⟨Z621,Z3811,Z621,Z621⟩,⟨Z1234,Z4932,Z1234,Z1234⟩,⟨(R (R Z2166 u74 74) u108 108),Z6765,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2911 u116 116),(R (R Z7280 u10 10) u74 74),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z759,Z4095,Z759,Z759⟩,⟨Z1502,Z5077,Z1502,Z1502⟩,⟨(R Z2379 u102 102),Z6920,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3188,Z7432,Z3188,Z3188⟩⟩,⟨⟨Z922,(R (R Z4759 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1598 91),Z5383,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2487 u108 108),(R (R Z7037 u10 10) u74 74),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3295,(R (R Z7682 u52 52) u116 116),Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,(R (R Z7719 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z929,(R (R Z4764 u8 8) u72 72),Z929,Z929⟩,⟨Z1620,Z5394,Z1620,Z1620⟩,⟨(R u121 Z2525 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3564,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,(R (R Z4850 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5745,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z7180 u10 10) u74 74),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z640 u5 5),Z3820,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1245,Z4941,Z1245,Z1245⟩,⟨Z2209,Z6774,Z2209,Z2209⟩,⟨(R u121 Z2932 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z768,(R Z4150 u36 36),Z768,Z768⟩,⟨Z1507,Z5093,Z1507,Z1507⟩,⟨Z2389,Z6927,Z2389,Z2389⟩,⟨Z3196,(R (R Z7457 u52 52) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,Z7789,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R (R Z4788 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z5460,Z1649,Z1649⟩,⟨Z2585,Z7076,Z2585,Z2585⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3619,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1147,(R (R Z4870 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1972 37),Z5789,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,(R (R Z7200 u10 10) u74 74),Z2837,Z2837⟩⟩,⟨⟨Z670,Z3859,Z670,Z670⟩,⟨(R (R Z1357 u74 74) u89 89),Z4960,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6851,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z796,(R Z4474 u36 36),Z796,Z796⟩,⟨Z1528,Z5174,Z1528,Z1528⟩,⟨Z2421,Z6947,Z2421,Z2421⟩,⟨Z3219,(R (R Z7485 u52 52) u116 116),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3386,(R (R Z7813 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1032,(R (R Z4806 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u98 Z1758 98),Z5493,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u37 Z2703 37),(R (R Z7124 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3692,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,(R (R Z4898 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6717,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2861,(R (R (R (R Z7234 u10 10) u52 52) u74 74) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z705,Z3888,Z705,Z705⟩,⟨(R u27 Z1401 27),Z5007,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u123 123),Z7371,(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z824 u72 72),Z4722,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1545,Z5230,Z1545,Z1545⟩,⟨(R u44 Z2442 44),Z6990,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3263 u123 123),(R (R Z7542 u52 52) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R (R Z7845 u52 52) u116 116),Z139⟩,⟨(R u21 Z1099 21),(R (R Z4824 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1811,Z5661,Z1811,Z1811⟩,⟨Z2771,(R (R Z7159 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z582,Z3756,Z582,Z582⟩,⟨Z1214,Z4917,Z1214,Z1214⟩,⟨(R u121 Z2096 121),(R (R Z6750 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,(R (R Z7262 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨Z729,(R (R Z4034 u8 8) u72 72),Z729,Z729⟩,⟨(R u21 Z1455 21),Z5040,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2358,(R (R Z6905 u10 10) u74 74),Z2358,Z2358⟩,⟨Z3158,(R (R Z7394 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z898,(R (R Z4746 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1571 27),Z5369,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2469,Z7024,Z2469,Z2469⟩,⟨Z3279,(R (R Z7656 u52 52) u116 116),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3305,Z7770,(R u1 Z10 1)⟩,⟨Z933,(R (R Z4770 u8 8) u72 72),Z933,Z933⟩,⟨Z1628,Z5402,Z1628,Z1628⟩,⟨Z2541,(R (R (R (R Z7049 u10 10) u52 52) u74 74) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3575,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1135,(R (R Z4856 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z5750,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2805 u102 102),(R (R Z7185 u10 10) u74 74),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z645,Z3825,Z645,Z645⟩,⟨(R Z1251 u72 72),Z4945,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6792,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7289 u10 10) u52 52) u74 74) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z773,Z4182,Z773,Z773⟩,⟨Z1511,Z5115,Z1511,Z1511⟩,⟨Z2401,Z6931,Z2401,Z2401⟩,⟨Z3200,Z7465,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3353,(R (R Z7793 u52 52) u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨Z989,(R (R Z4792 u8 8) u72 72),Z989,Z989⟩,⟨Z1653,(R Z5470 u36 36),Z1653,Z1653⟩,⟨Z2594,Z7086,Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3645,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1152 21),(R (R Z4878 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1986 101),Z5822,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2843,(R (R Z7206 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z675,Z3866,Z675,Z675⟩,⟨(R u91 Z1380 91),Z4965,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z6857,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),Z7338,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4546,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1532,Z5189,Z1532,Z1532⟩,⟨Z2430,Z6954,Z2430,Z2430⟩,⟨Z3239,Z7503,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,Z7817,(R u1 Z99 1)⟩,⟨(R Z1040 u116 116),(R (R Z4811 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5570,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7140,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3729,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1197 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2042,Z6725,Z2042,Z2042⟩,⟨Z2868,(R (R Z7239 u10 10) u74 74),Z2868,Z2868⟩⟩,⟨⟨Z712,(R (R Z3982 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1421 91),(R Z5014 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2335,(R (R Z6884 u10 10) u74 74),Z2335,Z2335⟩,⟨(R u57 Z3118 57),Z7375,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4734 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1549,Z5292,Z1549,Z1549⟩,⟨(R u44 Z2447 44),(R (R Z7005 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3267,Z7554,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3512,(R (R Z7850 u52 52) u116 116),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1103 21),(R (R Z4831 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1815 u97 97),Z5703,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2778 u38 38),(R (R Z7163 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z612 u74 74),Z3776,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1224 u8 8),Z4922,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2109 121),(R (R Z6756 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2901,(R (R Z7267 u10 10) u74 74),Z2901,Z2901⟩⟩,⟨⟨Z751,(R (R Z4046 u8 8) u72 72),Z751,Z751⟩,⟨(R (R Z1494 u85 85) u89 89),Z5051,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2365,(R (R Z6911 u10 10) u74 74),Z2365,Z2365⟩,⟨Z3174,Z7408,Z3174,Z3174⟩⟩,⟨⟨Z910,(R (R Z4750 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1585 91),(R Z5373 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2476,Z7028,Z2476,Z2476⟩,⟨Z3283,(R (R Z7663 u52 52) u116 116),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3310,Z7774,(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R (R Z4777 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5417,Z1641,Z1641⟩,⟨(R Z2563 u52 52),Z7053,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3596,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1139,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1139,Z1139⟩,⟨Z1958,(R Z5765 u36 36),Z1958,Z1958⟩,⟨Z2813,(R (R Z7190 u10 10) u74 74),Z2813,Z2813⟩⟩,⟨⟨Z654,Z3830,Z654,Z654⟩,⟨(R Z1329 u25 25),Z4950,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2227 44),Z6820,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),Z7295,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z777,Z4246,Z777,Z777⟩,⟨Z1515,Z5136,Z1515,Z1515⟩,⟨Z2407,Z6937,Z2407,Z2407⟩,⟨Z3204,Z7476,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,Z7805,(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4798 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1657,Z5478,Z1657,Z1657⟩,⟨Z2632,Z7109,Z2632,Z2632⟩⟩,⟨⟨(R Z349 u72 72),Z3663,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1162 21),(R (R Z4882 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1996 101),Z5849,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2852,(R (R (R (R Z7211 u10 10) u52 52) u74 74) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z685,Z3875,Z685,Z685⟩,⟨(R u91 Z1390 91),Z4985,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z6862,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,(R (R Z7349 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z807,Z4634,Z807,Z807⟩,⟨Z1537,(R Z5198 u36 36),Z1537,Z1537⟩,⟨Z2434,Z6974,Z2434,Z2434⟩,⟨Z3246,Z7516,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3449,Z7836,(R u65 Z116 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4815 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1786 u36 36),Z5596,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),Z7144,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3745,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z4906,Z1201,Z1201⟩,⟨(R Z2058 u102 102),Z6729,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2875,(R (R (R (R Z7244 u10 10) u52 52) u74 74) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z3998 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1425 91),Z5022,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z6895,Z2345,Z2345⟩,⟨(R u121 Z3137 121),Z7385,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4738 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),Z5333,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,Z7010,Z2451,Z2451⟩,⟨Z3271,Z7560,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z176,Z3522,Z176,Z176⟩,⟨Z1107,(R (R Z4842 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1851,(R Z5716 u36 36),Z1851,Z1851⟩,⟨Z2783,(R (R Z7169 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R Z616 u108 108),Z3787,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1229,Z4928,Z1229,Z1229⟩,⟨(R u44 Z2129 44),(R (R Z6761 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2908 u116 116),(R (R Z7271 u10 10) u74 74),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z755,Z4078,Z755,Z755⟩,⟨(R (R Z1499 u85 85) u89 89),Z5066,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2374,(R (R Z6915 u10 10) u74 74),Z2374,Z2374⟩,⟨Z3181,Z7428,Z3181,Z3181⟩⟩,⟨⟨Z918,(R (R Z4755 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1592 91),(R Z5380 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2483 u108 108),(R (R Z7032 u52 52) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3292,Z7675,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3314,Z7784,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R (R Z4784 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,Z5441,Z1645,Z1645⟩,⟨(R u98 Z2573 98),(R (R Z7064 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3603,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1143 u85 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5773 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2830,(R (R Z7196 u10 10) u74 74),Z2830,Z2830⟩⟩,⟨⟨Z665,Z3839,Z665,Z665⟩,⟨Z1348,(R Z4956 u36 36),Z1348,Z1348⟩,⟨(R u44 Z2235 44),(R (R Z6825 u52 52) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),(R (R Z7303 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z783,Z4342,Z783,Z783⟩,⟨Z1521,Z5144,Z1521,Z1521⟩,⟨Z2414,(R (R Z6942 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3208,Z7480,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,Z7809,(R u65 Z67 65)⟩,⟨Z1021,(R (R Z4802 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5487,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7114 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,(R (R Z4886 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z2000 101),Z5869,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2856,(R (R Z7229 u10 10) u74 74),Z2856,Z2856⟩⟩,⟨⟨(R Z694 u10 10),Z3881,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1397 27),Z4995,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u123 123),Z7365,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z815,Z4670,Z815,Z815⟩,⟨Z1541,Z5206,Z1541,Z1541⟩,⟨Z2438,Z6979,Z2438,Z2438⟩,⟨(R Z3258 u123 123),Z7536,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,Z7840,(R u65 Z126 65)⟩,⟨Z1095,(R (R Z4820 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1797,Z5636,Z1797,Z1797⟩,⟨Z2755,Z7149,Z2755,Z2755⟩⟩,⟨⟨Z560,Z3750,Z560,Z560⟩,⟨Z1206,Z4912,Z1206,Z1206⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6744 u52 52) u116 116),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2887,(R (R Z7257 u10 10) u74 74),Z2887,Z2887⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4014 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1429 91),Z5029,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),Z6900,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),Z7389,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4742 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1564 27),Z5354,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2455,Z7014,Z2455,Z2455⟩,⟨Z3275,Z7640,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3540,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R (R Z4846 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z5734,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,(R (R Z7174 u10 10) u74 74),Z2790,Z2790⟩⟩,⟨⟨Z622,Z3814,Z622,Z622⟩,⟨Z1236,Z4933,Z1236,Z1236⟩,⟨Z2170,Z6767,Z2170,Z2170⟩,⟨(R u57 Z2916 57),(R (R Z7281 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z4107,Z760,Z760⟩,⟨Z1503,Z5089,Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z6921,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3192,Z7438,Z3192,Z3192⟩⟩,⟨⟨Z924,(R (R Z4760 u8 8) u72 72),Z924,Z924⟩,⟨Z1606,Z5386,Z1606,Z1606⟩,⟨(R u57 Z2490 57),(R (R Z7038 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,(R (R Z7683 u52 52) u116 116),Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3301,Z7721,(R u1 Z6 1)⟩,⟨Z930,(R (R Z4765 u8 8) u72 72),Z930,Z930⟩,⟨Z1621,Z5399,Z1621,Z1621⟩,⟨(R u121 Z2529 121),(R (R Z7045 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3568,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,(R (R Z4851 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1895 101),Z5747,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2802 u102 102),(R (R Z7182 u10 10) u74 74),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z642 u5 5),Z3822,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1248 u72 72),(R Z4942 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2214,(R (R Z6775 u52 52) u116 116),Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R (R Z7286 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨Z1508,Z5095,Z1508,Z1508⟩,⟨Z2392,(R (R Z6928 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3197,Z7459,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,Z7790,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z5462,Z1650,Z1650⟩,⟨(R u98 Z2586 98),(R (R Z7078 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3620,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1148,(R (R Z4873 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z5793,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2839,(R (R Z7201 u10 10) u74 74),Z2839,Z2839⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨(R (R Z1358 u74 74) u89 89),Z4962,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6852 u52 52) u116 116),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2976 121),Z7332,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4526,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1529,Z5176,Z1529,Z1529⟩,⟨Z2424,Z6948,Z2424,Z2424⟩,⟨(R Z3233 u59 59),Z7486,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3388,(R (R Z7814 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R Z1037 u116 116),(R (R Z4807 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5547 u36 36),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u37 Z2706 37),Z7126,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3694,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1194,(R (R Z4899 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2035 u8 8) u38 38),Z6720,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2862,(R (R Z7235 u10 10) u74 74),Z2862,Z2862⟩⟩,⟨⟨Z706,(R (R Z3974 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1402 27),Z5008,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R Z6880 u52 52) u116 116),Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z7372,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4726,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1546,Z5231,Z1546,Z1546⟩,⟨Z2443,Z7001,Z2443,Z2443⟩,⟨Z3264,Z7543,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7846,Z141⟩,⟨(R u21 Z1100 21),(R (R Z4825 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1812 u97 97),(R Z5670 u36 36),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2774 u38 38),Z7160,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u44 Z583 44),Z3757,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1216,Z4918,Z1216,Z1216⟩,⟨(R u121 Z2100 121),(R (R Z6752 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2895,(R (R Z7263 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨Z733,(R (R Z4035 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1470 u25 25),Z5041,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2359,(R (R Z6906 u10 10) u74 74),Z2359,Z2359⟩,⟨Z3166,Z7399,Z3166,Z3166⟩⟩,⟨⟨Z904,(R (R Z4747 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1572 27),Z5370,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2470,Z7025,Z2470,Z2470⟩,⟨Z3280,Z7657,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3306,Z7771,(R u1 Z11 1)⟩,⟨Z934,(R (R (R Z4774 u8 8) u36 36) u72 72),Z934,Z934⟩,⟨Z1629,Z5412,Z1629,Z1629⟩,⟨Z2548,(R (R Z7050 u10 10) u74 74),Z2548,Z2548⟩⟩,⟨⟨Z247,Z3578,Z247,Z247⟩,⟨Z1136,(R (R Z4857 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1902 101),Z5751,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,(R (R Z7186 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z647,Z3826,Z647,Z647⟩,⟨(R Z1252 u72 72),Z4946,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6795,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7290 u10 10) u74 74),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z774,Z4210,Z774,Z774⟩,⟨Z1512,Z5116,Z1512,Z1512⟩,⟨Z2403,Z6932,Z2403,Z2403⟩,⟨Z3201,Z7467,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z7794,Z35⟩,⟨Z992,(R (R Z4795 u8 8) u72 72),Z992,Z992⟩,⟨Z1654,(R Z5471 u36 36),Z1654,Z1654⟩,⟨Z2606,Z7087,Z2606,Z2606⟩⟩,⟨⟨Z343,Z3647,Z343,Z343⟩,⟨Z1158,(R (R Z4879 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1987 101),Z5834,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2845,(R (R Z7207 u10 10) u74 74),Z2845,Z2845⟩⟩,⟨⟨Z679,Z3868,Z679,Z679⟩,⟨(R u91 Z1381 91),(R Z4969 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6858,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4550,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1534,Z5190,Z1534,Z1534⟩,⟨Z2431,Z6956,Z2431,Z2431⟩,⟨Z3240,Z7504,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R (R Z7833 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R Z1041 u116 116),(R (R Z4812 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5587,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u101 Z2729 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3739,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1198 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2043,Z6726,Z2043,Z2043⟩,⟨Z2869,(R (R Z7240 u10 10) u74 74),Z2869,Z2869⟩⟩,⟨⟨Z713,(R (R Z3986 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1422 91),(R Z5017 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,⟨(R u57 Z3124 57),Z7376,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4735 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1550,Z5320,Z1550,Z1550⟩,⟨(R u44 Z2448 44),Z7006,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3268,Z7555,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3517,(R (R Z7851 u52 52) u116 116),(R Z165 u36 36)⟩,⟨(R u21 Z1104 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1817 u97 97),(R Z5713 u36 36),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2779 u38 38),Z7165,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3780,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1225 u8 8),Z4925,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2112 u97 97),(R (R Z6758 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2905,(R (R (R (R Z7268 u10 10) u52 52) u74 74) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z752,Z4050,Z752,Z752⟩,⟨(R (R Z1495 u85 85) u89 89),Z5056,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2367,(R (R Z6912 u10 10) u74 74),Z2367,Z2367⟩,⟨Z3175,Z7410,Z3175,Z3175⟩⟩,⟨⟨Z913,(R (R Z4752 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1586 91),(R Z5374 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,Z7029,Z2477,Z2477⟩,⟨Z3284,Z7664,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3311,Z7775,(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z954 27),(R (R Z4780 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z5431,Z1642,Z1642⟩,⟨(R (R Z2564 u34 34) u52 52),Z7056,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3598,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1140,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1959 37),(R Z5767 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R (R Z7191 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z656,Z3833,Z656,Z656⟩,⟨(R (R Z1330 u10 10) u25 25),Z4951,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u44 Z2229 44),Z6821,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),Z7296,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z778,Z4250,Z778,Z778⟩,⟨Z1517,Z5140,Z1517,Z1517⟩,⟨Z2409,Z6938,Z2409,Z2409⟩,⟨Z3205,Z7477,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7806,(R u65 Z62 65)⟩,⟨(R Z1011 u52 52),(R (R Z4799 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1658,Z5479,Z1658,Z1658⟩,⟨Z2636,Z7110,Z2636,Z2636⟩⟩,⟨⟨(R Z350 u72 72),Z3665,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z4883 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1997 101),Z5850,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,(R (R Z7212 u10 10) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4987,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2307 101),Z6869,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,Z7351,Z3052,Z3052⟩⟩,⟨⟨Z809,Z4659,Z809,Z809⟩,⟨Z1538,Z5199,Z1538,Z1538⟩,⟨Z2435,Z6976,Z2435,Z2435⟩,⟨Z3247,Z7519,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R (R Z7837 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1787 u36 36),Z5601,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z7146,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3746,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1202,Z4908,Z1202,Z1202⟩,⟨(R (R Z2059 u72 72) u102 102),Z6736,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2879,(R (R Z7245 u10 10) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4002 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1426 91),Z5024,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z6896,Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z7386,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4739 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1558 27),Z5341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2452 44),Z7011,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3272,(R (R Z7562 u52 52) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z181,Z3524,Z181,Z181⟩,⟨Z1108,(R (R Z4843 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u98 Z1857 98),Z5718,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2784,Z7171,Z2784,Z2784⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3789,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1231,Z4929,Z1231,Z1231⟩,⟨(R u98 Z2148 98),(R (R Z6762 u10 10) u74 74),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2909,(R (R Z7278 u10 10) u74 74),Z2909,Z2909⟩⟩,⟨⟨Z757,(R Z4082 u36 36),Z757,Z757⟩,⟨Z1500,Z5072,Z1500,Z1500⟩,⟨(R Z2376 u102 102),(R (R Z6916 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3186,Z7429,Z3186,Z3186⟩⟩,⟨⟨Z920,(R (R Z4756 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1596 91),(R Z5381 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2484 u108 108),(R (R Z7033 u52 52) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3293,(R (R Z7678 u52 52) u116 116),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3315,Z7786,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R Z4785 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z5443,Z1646,Z1646⟩,⟨Z2574,Z7070,Z2574,Z2574⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3613,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1144 u85 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1969 37),(R Z5783 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2833,(R (R Z7197 u10 10) u74 74),Z2833,Z2833⟩⟩,⟨⟨Z666,Z3840,Z666,Z666⟩,⟨(R (R Z1354 u74 74) u89 89),Z4957,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u44 Z2236 44),Z6833,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),Z7304,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z784,Z4354,Z784,Z784⟩,⟨Z1524,Z5146,Z1524,Z1524⟩,⟨Z2415,Z6943,Z2415,Z2415⟩,⟨Z3209,Z7481,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3382,Z7810,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1026,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1026,Z1026⟩,⟨(R u98 Z1752 98),Z5490,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7116,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1182,(R (R Z4887 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2011,Z5870,Z2011,Z2011⟩,⟨Z2857,(R (R Z7230 u10 10) u74 74),Z2857,Z2857⟩⟩,⟨⟨Z699,Z3882,Z699,Z699⟩,⟨(R u27 Z1398 27),Z5001,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z6875,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7366 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z816,Z4710,Z816,Z816⟩,⟨Z1542,Z5214,Z1542,Z1542⟩,⟨Z2439,Z6983,Z2439,Z2439⟩,⟨(R Z3259 u123 123),Z7537,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3470,Z7841,(R u65 Z127 65)⟩,⟨(R u21 Z1096 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1799,Z5648,Z1799,Z1799⟩,⟨Z2764,Z7150,Z2764,Z2764⟩⟩,⟨⟨Z565,Z3752,Z565,Z565⟩,⟨Z1208,Z4913,Z1208,Z1208⟩,⟨(R u57 Z2076 57),Z6746,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2888,(R (R Z7259 u10 10) u74 74),Z2888,Z2888⟩⟩,⟨⟨Z724,(R (R Z4018 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1430 91),Z5033,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R (R Z6901 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3149 121),Z7390,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4743 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1565 27),Z5356,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2463,Z7015,Z2463,Z2463⟩,⟨Z3276,Z7652,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3545,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,(R (R Z4847 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1882 37),Z5735,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2792,(R (R Z7176 u10 10) u74 74),Z2792,Z2792⟩⟩,⟨⟨Z628,Z3816,Z628,Z628⟩,⟨Z1238,Z4934,Z1238,Z1238⟩,⟨(R u44 Z2172 44),Z6770,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2923 57),(R (R Z7282 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z761,Z4114,Z761,Z761⟩,⟨Z1504,Z5090,Z1504,Z1504⟩,⟨(R Z2381 u102 102),Z6923,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3193,Z7439,Z3193,Z3193⟩⟩,⟨⟨Z925,(R (R Z4761 u8 8) u72 72),Z925,Z925⟩,⟨Z1608,Z5387,Z1608,Z1608⟩,⟨(R u121 Z2516 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,Z7699,Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3302,(R (R Z7727 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z931,(R (R Z4766 u8 8) u72 72),Z931,Z931⟩,⟨Z1622,Z5400,Z1622,Z1622⟩,⟨(R u121 Z2532 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3572,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1133,(R (R Z4852 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z5748,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2803 u102 102),(R (R Z7183 u10 10) u74 74),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z643 u5 5),Z3823,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1249,Z4943,Z1249,Z1249⟩,⟨(R (R Z2217 u108 108) u123 123),Z6776,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7287 u10 10) u52 52) u74 74) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z771,Z4158,Z771,Z771⟩,⟨Z1509,Z5098,Z1509,Z1509⟩,⟨Z2394,Z6929,Z2394,Z2394⟩,⟨Z3198,Z7462,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R (R Z7791 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R (R Z4790 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,(R Z5464 u36 36),Z1651,Z1651⟩,⟨(R u98 Z2587 98),Z7079,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3642,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1150 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1974 37),Z5799,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2840,(R (R Z7203 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z673,Z3861,Z673,Z673⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4963,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2276,Z6853,Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7334,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4538,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1530,Z5177,Z1530,Z1530⟩,⟨Z2427,Z6951,Z2427,Z2427⟩,⟨(R Z3234 u59 59),Z7487,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3390,Z7815,(R u1 Z91 1)⟩,⟨(R Z1038 u116 116),(R (R Z4809 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5559,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u37 Z2708 37),Z7137,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3696,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1195 u85 85),(R (R Z4900 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6722,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2863,(R (R Z7236 u10 10) u74 74),Z2863,Z2863⟩⟩,⟨⟨Z707,(R (R Z3978 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1403 27),Z5011,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6881,Z2329,Z2329⟩,⟨(R u57 Z3111 57),(R (R Z7373 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z826,Z4730,Z826,Z826⟩,⟨Z1547,Z5234,Z1547,Z1547⟩,⟨Z2444,Z7003,Z2444,Z2444⟩,⟨Z3265,Z7544,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,Z7848,(R Z162 u8 8)⟩,⟨(R u21 Z1101 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1813 u97 97),Z5677,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2776 u38 38),Z7161,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨Z1219,Z4919,Z1219,Z1219⟩,⟨(R u121 Z2102 121),(R (R Z6753 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2899,(R (R Z7264 u10 10) u74 74),Z2899,Z2899⟩⟩,⟨⟨Z739,(R (R Z4038 u8 8) u72 72),Z739,Z739⟩,⟨Z1476,Z5044,Z1476,Z1476⟩,⟨Z2361,(R (R Z6908 u10 10) u74 74),Z2361,Z2361⟩,⟨Z3172,Z7405,Z3172,Z3172⟩⟩,⟨⟨Z906,(R (R Z4748 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1580 91),Z5371,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,Z7026,Z2471,Z2471⟩,⟨Z3281,Z7661,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R (R Z7772 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z935,(R (R Z4775 u8 8) u72 72),Z935,Z935⟩,⟨Z1635,Z5414,Z1635,Z1635⟩,⟨Z2559,(R (R Z7051 u10 10) u74 74),Z2559,Z2559⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3589,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1137,(R (R Z4858 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1903 101),(R Z5761 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2808,(R (R Z7187 u10 10) u74 74),Z2808,Z2808⟩⟩,⟨⟨Z648,Z3828,Z648,Z648⟩,⟨(R Z1253 u72 72),Z4947,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2224 44),Z6800,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,(R (R Z7291 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z775,(R Z4214 u36 36),Z775,Z775⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨Z2404,Z6934,Z2404,Z2404⟩,⟨Z3202,Z7474,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,Z7803,(R u1 Z36 1)⟩,⟨Z995,(R (R Z4796 u8 8) u72 72),Z995,Z995⟩,⟨Z1655,Z5473,Z1655,Z1655⟩,⟨(R (R Z2616 u52 52) u59 59),Z7092,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z347 u72 72),Z3651,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1160 21),(R (R Z4880 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1988 101),Z5847,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2847,(R (R Z7209 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨Z680,Z3873,Z680,Z680⟩,⟨(R u91 Z1387 91),Z4970,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R (R Z6859 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z7340,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z804,(R Z4562 u36 36),Z804,Z804⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨Z2432,Z6957,Z2432,Z2432⟩,⟨Z3241,Z7506,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3446,Z7834,(R u1 Z101 1)⟩,⟨(R u21 Z1044 21),(R (R Z4813 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z7142,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3742,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1199,Z4904,Z1199,Z1199⟩,⟨Z2045,(R (R Z6727 u52 52) u116 116),Z2045,Z2045⟩,⟨Z2873,(R (R Z7242 u10 10) u74 74),Z2873,Z2873⟩⟩,⟨⟨Z717,(R (R Z3990 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1423 91),(R Z5018 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z6892,Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z7383,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z830,(R (R Z4736 u8 8) u72 72),Z830,Z830⟩,⟨Z1551,Z5323,Z1551,Z1551⟩,⟨Z2449,Z7007,Z2449,Z2449⟩,⟨Z3269,(R (R Z7557 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3519,Z7852,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1105 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u98 Z1845 98),(R Z5714 u36 36),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2780,(R (R Z7167 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3784,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1227 u8 8),Z4926,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2117,(R (R Z6759 u10 10) u74 74),Z2117,Z2117⟩,⟨(R Z2906 u116 116),(R (R Z7269 u10 10) u74 74),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z753,Z4054,Z753,Z753⟩,⟨(R Z1496 u89 89),Z5058,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2368,(R (R (R (R Z6913 u10 10) u52 52) u74 74) u116 116),Z2368,Z2368⟩,⟨Z3178,Z7423,Z3178,Z3178⟩⟩,⟨⟨Z914,(R (R Z4753 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1590 91),(R Z5375 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2481,Z7030,Z2481,Z2481⟩,⟨Z3288,Z7673,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,Z7782,(R u65 Z19 65)⟩,⟨(R u91 Z964 91),(R (R Z4781 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨(R (R Z2565 u34 34) u52 52),Z7060,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z290,Z3599,Z290,Z290⟩,⟨Z1141,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1960 37),(R Z5771 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2827,(R (R Z7193 u10 10) u74 74),Z2827,Z2827⟩⟩,⟨⟨Z657,Z3835,Z657,Z657⟩,⟨(R (R Z1331 u10 10) u25 25),Z4953,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u44 Z2230 44),Z6823,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z780,Z4326,Z780,Z780⟩,⟨Z1518,Z5141,Z1518,Z1518⟩,⟨Z2411,Z6940,Z2411,Z2411⟩,⟨Z3206,Z7478,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,Z7807,(R u65 Z64 65)⟩,⟨Z1016,(R (R Z4800 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5481,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7112,Z2639,Z2639⟩⟩,⟨⟨Z352,Z3666,Z352,Z352⟩,⟨Z1173,(R (R Z4884 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u101 Z1998 101),Z5851,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R (R Z7213 u10 10) u74 74),Z2854,Z2854⟩⟩,⟨⟨Z687,Z3879,Z687,Z687⟩,⟨(R u27 Z1395 27),Z4989,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z6870 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7362,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z810,Z4662,Z810,Z810⟩,⟨Z1539,Z5201,Z1539,Z1539⟩,⟨(R u44 Z2436 44),Z6977,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3251,Z7533,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R (R Z7838 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4818 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1788 u36 36),Z5604,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2748 u85 85),Z7147,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z557 91),Z3747,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1203,Z4909,Z1203,Z1203⟩,⟨(R (R Z2060 u72 72) u102 102),Z6737,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R Z2881 u52 52),(R (R Z7246 u10 10) u74 74),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z721,(R (R Z4006 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1427 91),Z5026,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),(R (R Z6897 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),Z7387,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4740 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z5348,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2453 44),(R (R Z7012 u52 52) u116 116),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3273,Z7637,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z182,Z3525,Z182,Z182⟩,⟨Z1109,(R (R Z4844 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R Z1869 u108 108) u116 116),Z5725,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2786,Z7172,Z2786,Z2786⟩⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,⟨Z1232,Z4930,Z1232,Z1232⟩,⟨(R u98 Z2160 98),(R (R Z6763 u10 10) u74 74),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2910 u116 116),(R (R (R (R Z7279 u10 10) u52 52) u74 74) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,⟨Z1501,Z5073,Z1501,Z1501⟩,⟨(R Z2377 u102 102),Z6917,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3187,(R (R Z7430 u52 52) u116 116),Z3187,Z3187⟩⟩,⟨⟨Z921,(R (R Z4757 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1597 91),Z5382,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2486 u108 108),Z7034,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3294,Z7679,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3316,(R (R Z7787 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),(R (R Z4786 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z5452,Z1647,Z1647⟩,⟨(R u98 Z2577 98),Z7071,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3614,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1145 u85 85),(R (R Z4868 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5785 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,(R (R (R (R Z7198 u10 10) u52 52) u74 74) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z668,Z3841,Z668,Z668⟩,⟨(R Z1355 u89 89),Z4958,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u44 Z2239 44),(R (R Z6835 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2973 121),Z7311,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z787,Z4390,Z787,Z787⟩,⟨Z1526,Z5165,Z1526,Z1526⟩,⟨Z2418,Z6944,Z2418,Z2418⟩,⟨Z3210,(R (R Z7483 u52 52) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3384,Z7811,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1027,(R (R Z4804 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u98 Z1753 98),Z5491,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7119,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z3690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,(R (R Z4888 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2032 u36 36) u38 38),Z5871,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2858,(R (R Z7232 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z700,Z3883,Z700,Z700⟩,⟨(R u27 Z1399 27),Z5004,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z6877,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7367,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z819,Z4714,Z819,Z819⟩,⟨Z1543,Z5215,Z1543,Z1543⟩,⟨(R u44 Z2440 44),Z6986,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3260 u123 123),Z7538,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3472,(R (R Z7843 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u21 Z1097 21),(R (R Z4822 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1800,Z5656,Z1800,Z1800⟩,⟨Z2766,Z7151,Z2766,Z2766⟩⟩,⟨⟨Z570,Z3753,Z570,Z570⟩,⟨Z1210,Z4915,Z1210,Z1210⟩,⟨(R u57 Z2083 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2889,(R (R Z7260 u10 10) u74 74),Z2889,Z2889⟩⟩,⟨⟨Z726,(R (R Z4022 u8 8) u72 72),Z726,Z726⟩,⟨Z1446,Z5035,Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R (R Z6902 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7392 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z883,(R (R Z4744 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1566 27),Z5359,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z7022,Z2464,Z2464⟩,⟨Z3277,Z7654,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3546,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R (R Z4848 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1883 37),Z5736,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2794,(R (R Z7177 u10 10) u74 74),Z2794,Z2794⟩⟩,⟨⟨Z637,Z3817,Z637,Z637⟩,⟨Z1240,Z4936,Z1240,Z1240⟩,⟨(R u44 Z2175 44),Z6771,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7283 u10 10) u52 52) u74 74) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,⟨Z1505,Z5091,Z1505,Z1505⟩,⟨Z2382,Z6924,Z2382,Z2382⟩,⟨Z3194,(R (R Z7440 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z926,(R (R Z4762 u8 8) u72 72),Z926,Z926⟩,⟨Z1617,Z5390,Z1617,Z1617⟩,⟨(R u121 Z2519 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3298,(R (R Z7701 u52 52) u116 116),Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38483 ok38483)
