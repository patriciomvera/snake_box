import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 9372026940224896368670) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 8781496930589865377800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411994799) (lf 130853695766576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 900812294652502150) (lf 13087604776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 882803942382665736) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107603027) (lf 8781532961585907662860) (lf 6107603027) (lf 6107603027)) (lf 16712114357)) (node (node (lf 18143619751945) (lf 900827140743299136) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466519) (lf 1071955127537877012) (lf 1466519) (lf 1466519)) (node (lf 16980385949) (lf 87970862596116) (lf 16980385949) (lf 16980385949)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 123156577386536) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 2023504) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 8781532972581023940640) (lf 134706081079461) (lf 134706081079461)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 9150593965840568942644) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 6493893502061884063756) (lf 44535120453701) (lf 44535120453701)) (node (lf 70926084186161) (lf 108864805060676) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 113811198697607) (lf 878297595049787416) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583834161) (lf 738667308125552652) (lf 7583834161) (lf 7583834161)) (node (lf 1745045) (lf 129751768203276) (lf 1745045) (lf 1745045)) (lf 1693423836756623476)) (node (node (lf 101715631349897) (lf 1135017070347386952) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 11006271524) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 8781442893991406600212) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590897)) (node (node (lf 53328528777241) (lf 105565599039546) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 17180917811) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 96768029491236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 892977) (lf 9372026958916594040896) (lf 892977) (lf 892977)) (node (lf 128656686547138) (lf 7231844329804901122060) (lf 128656686547138) (lf 128656686547138)) (node (lf 1007715) (lf 1062958370958999622) (lf 1007715) (lf 1007715))) (node (node (lf 46730922074131) (lf 1116999920575774750) (lf 46730922074131) (lf 46730922074131)) (node (lf 417811) (lf 9396215820) (lf 417811) (lf 417811)) (node (lf 15101255893) (lf 9445453619753585475598) (lf 15101255893) (lf 15101255893)) (lf 17114816699)) (node (node (lf 33537319477261) (lf 1117015865977405536) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528627387) (lf 16577331248) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329633) (lf 8781541973183208931348) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969537)) (node (node (lf 8265006124671624773784) (lf 131955623329876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 6051171642093026263048) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389533805) (lf 8781541981979301953572) (lf 8389533805) (lf 8389533805)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 7315365901) (lf 9372063014101892137072) (lf 7315365901) (lf 7315365901)) (node (lf 6375989263) (lf 7231916387398939181068) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 17180917840) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 1026927929101942830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 1071955127135223822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950537) (lf 107761669537806) (lf 16711950537) (lf 16711950537)) (lf 17249050813)) (node (node (lf 12684894365) (lf 95667712540696) (lf 12684894365) (lf 12684894365)) (node (lf 4094074909) (lf 13154803780) (lf 4094074909) (lf 4094074909)) (node (lf 15504023779) (lf 738678305187987488) (lf 15504023779) (lf 15504023779)) (lf 9482770506746634698944)) (node (node (lf 55528894308389) (lf 8855301930079440338968) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 6493992579054663139336) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 107763951239216) (lf 62129856929895) (lf 62129856929895)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 8855446054063609479208) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 9445615746041636225032) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762366017710) (lf 107764756545596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10470137988) (lf 13087801408) (lf 10470137988) (lf 10470137988)) (node (lf 1071953480082833550) (lf 999897532694511624) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 963886882651390098) (lf 8707754992490189996044) (lf 963886882651390098) (lf 963886882651390098)) (lf 16443547861)) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1368215) (lf 792721503333777440) (lf 1368215) (lf 1368215)) (node (lf 138553499222172) (lf 6493992585651732906004) (lf 138553499222172) (lf 138553499222172)) (lf 9408965512754617893054)) (node (node (lf 12819095695) (lf 109962840309806) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 140754065293392) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 999887084515360800) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 9372062981116543303732) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512069) (lf 78074720927756) (lf 13490512069) (lf 13490512069)) (node (lf 141303419363565) (lf 13153992772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 113261375774854) (lf 954870333587488792) (lf 113261375774854) (lf 113261375774854)) (node (lf 132504104607919) (lf 792710508217499660) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295802005) (lf 9445795892225754628108) (lf 14295802005) (lf 14295802005)) (lf 17249018101)) (node (node (lf 6789122479188201341064) (lf 1026937276360065108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622761) (lf 1062939679261089828) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 8707709960891962720276) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525313)) (node (node (lf 10625756967207516225564) (lf 109964048269376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 5460866824533992112136) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925227) (lf 103365099356196) (lf 1925227) (lf 1925227)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 499725) (lf 9150666034429723279432) (lf 499725) (lf 499725)) (node (lf 1941709) (lf 8781370831999322030092) (lf 1941709) (lf 1941709)) (node (lf 679987) (lf 8707863110767084290118) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 878307491728326696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 1062926485860220940) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 90169483231246) (lf 15101255881) (lf 15101255881)) (lf 14020102025499227619436)) (node (node (lf 10805813389) (lf 1080989267981631588) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026805) (lf 882808893070671932) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450596896) (lf 1071938082557263892) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304224751857)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 5903624711100845686792) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091627) (lf 122056797306916) (lf 139104396091627) (lf 139104396091627)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 135799618560020) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 96766418878476) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 129757271130206) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 1144021519413788718) (lf 2080579607) (lf 2080579607)) (node (lf 466983) (lf 792714906264010772) (lf 466983) (lf 466983)) (node (lf 1117015867253227720) (lf 9530114062) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980484285)) (node (node (lf 12684861581) (lf 131951596797976) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187741) (lf 108863664291910) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 7231916398394055458848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139)) (node (node (lf 125906229469349) (lf 7084360458003596869660) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 738665111048454152) (lf 1630403) (lf 1630403)) (node (lf 61030076833839) (lf 8191246178216592326704) (lf 61030076833839) (lf 61030076833839)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 8855301942174068244526) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211393167559) (lf 999873890375827464) (lf 118211393167559) (lf 118211393167559)) (node (lf 9372022478413690945710) (lf 8707755018878469062716) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112160656171140) (lf 15033983072) (lf 112160656171140) (lf 112160656171140)) (node (lf 1450033) (lf 1062947927477813256) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 9395896332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1040503)) (node (node (lf 88520954929289) (lf 1144021520621748288) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 10737836064) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8191093040436098662420) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841377)) (node (node (lf 8191210140627843072142) (lf 138550143057966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 1112519964743286878) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820014244) (lf 8781650066171335786528) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 828759099802173576) (lf 8855392024062220468288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876635) (lf 6493920523659648335884) (lf 876635) (lf 876635)) (node (lf 140753663541484) (lf 9445732872617296904260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10109185075051545919507) (lf 1144021517937393688) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 131953275027624) (lf 891811141905858572) (lf 131953275027624) (lf 131953275027624)) (node (lf 12618104419007622332438) (lf 81373390077966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849851)) (node (node (lf 102265185861778) (lf 1144030866671910996) (lf 102265185861778) (lf 102265185861778)) (node (lf 12953526425) (lf 846773490995847216) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446862) (lf 8191237155624174780436) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 7231754255613330292744) (lf 70922862469153) (lf 70922862469153)) (node (lf 909419) (lf 882795692287361060) (lf 909419) (lf 909419)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (node (lf 3288637453) (lf 8855446079352376918102) (lf 3288637453) (lf 3288637453)) (node (lf 5436465223) (lf 7231862344203410636812) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 130855172161606) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371454885892) (lf 1026927928699289640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 1153057303689166860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430052505) (lf 8191147080333092323342) (lf 14430052505) (lf 14430052505)) (lf 17249050875)) (node (node (lf 12684861589) (lf 1117019164512288870) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504349) (lf 12617441340) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821471) (lf 129752305074196) (lf 17248821471) (lf 17248821471)) (lf 141304224686273)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 8781316786604770230280) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127590605) (lf 140748495257636) (lf 139104127590605) (lf 139104127590605)) (lf 3473719))) (node (node (node (lf 9740205152083657170950) (lf 3539325) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468943) (lf 135805658841139) (lf 7449468943) (lf 7449468943)) (node (lf 1071978770998018190) (lf 7305757406889440149516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566565) (lf 130857722298476) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 98416223453204) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253129368) (lf 129751902421006) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 115457138711704186634747966)) (node (node (lf 52229017165839) (lf 136349911810076) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 13288128563) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 96767761055776) (lf 64328745918533) (lf 64328745918533)) (lf 3514795)) (node (node (lf 1026919682362613922) (lf 8855446047466539712540) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55531042054213) (lf 8781388844198808289288) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361578709332567638062) (lf 999895880608383024) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 8855274923874838855732) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486430125394151096454) (lf 130851011411976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70926084202577) (lf 129754989428796) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1216014783430647814) (lf 16644595832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62125695688745) (lf 639588116323221516) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916741) (lf 122055186694156) (lf 14295916741) (lf 14295916741)) (lf 2089207)) (node (node (lf 101715631349909) (lf 1026930679290298440) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639541) (lf 1153057305031344160) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 7305703368091958116372) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 16577822828) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 9445804910420125663264) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965370914) (lf 9298167925027583557696) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925325) (lf 8707529812508821061644) (lf 1925325) (lf 1925325)) (node (lf 958547) (lf 8781713136357328388164) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 900827138461597726) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 999897532962947084) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 7231844330904412749838) (lf 14967038151) (lf 14967038151)) (lf 17114833147)) (node (node (lf 12483543186) (lf 1144031966183538774) (lf 12483543186) (lf 12483543186)) (node (lf 16711622809) (lf 1112497971423395888) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915261587614) (lf 9445615752638705991700) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 141304359002337)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 76974940848136) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040943843) (lf 8781532974780047196196) (lf 16040943843) (lf 16040943843)) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 7315267597) (lf 9372026976508780085344) (lf 7315267597) (lf 7315267597)) (node (lf 6375989319) (lf 90169349013516) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 14898937936) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 878307492130979886) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 1112497969141694478) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101239449) (lf 7231970431693979353102) (lf 15101239449) (lf 15101239449)) (lf 141304224719085)) (node (node (lf 103914654638229) (lf 1135043458626453624) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 1112497972765573188) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843361) (lf 9445795896623801139220) (lf 1843361) (lf 1843361)) (lf 141303419248833)) (node (node (lf 55528088969251) (lf 138555109113976) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545760) (lf 87970057289736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399416012) (lf 8707709976285125509168) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440955))) (node (node (node (lf 756688309476966532) (lf 3309953) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221927) (lf 806222407751811080) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271052884099144) (lf 7305793435686459179020) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 7852564533)) (node (node (lf 10671546503) (lf 900827140340645946) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 9933086740) (lf 1515671) (lf 1515671)) (node (lf 1558312547588464722) (lf 6051252713483388846100) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 141304358887647)) (node (node (lf 10805829783) (lf 95668786282536) (lf 10805829783) (lf 10805829783)) (node (lf 1135012671898730652) (lf 1062958375723958342) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 130307497681093) (lf 103364830920736) (lf 130307497681093) (lf 130307497681093)) (lf 3211529)) (node (node (lf 1026919682362613892) (lf 9372026939125384740892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953940565910645915652) (lf 7231970428395444469768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192058031) (lf 122057602613296) (lf 132507192058031) (lf 132507192058031)) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8265006128515753967656) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 140749300564016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900812294652502148) (lf 13087653934) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 891811141637423112) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933395) (lf 9445615748240659480588) (lf 5704933395) (lf 5704933395)) (lf 16980549861)) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564839) (lf 1153057304226037780) (lf 1564839) (lf 1564839)) (node (lf 16980287645) (lf 8707583860102396117012) (lf 16980287645) (lf 16980287645)) (lf 9445881521099734106302)) (node (node (lf 105014166282383) (lf 125355600674856) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 129754385449040) (lf 4362592287) (lf 4362592287)) (node (lf 130307497435301) (lf 9445615759235775758368) (lf 130307497435301) (lf 130307497435301)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 9371954894725486215220) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 6936615359831718608908) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722499121) (lf 8707755023276515573828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198828687) (lf 878300893584719896) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124835161333678120) (lf 806234502648332300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443416773) (lf 130851279847436) (lf 16443416773) (lf 16443416773)) (lf 13872528070710259515448)) (node (node (lf 10805780617) (lf 1144024269602144328) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 12013830180) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 7231970434992514236436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889590881)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 17181335680) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 8707655926492527198244) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 499749) (lf 9298276011418640646208) (lf 499749) (lf 499749)) (node (lf 1679557) (lf 720652911562194956) (lf 1679557) (lf 1679557)) (node (lf 1007667) (lf 1071965570347958342) (lf 1007667) (lf 1007667))) (node (node (lf 46731190509587) (lf 1144021518340046878) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482931) (lf 16577036300) (lf 1482931) (lf 1482931)) (node (lf 14430150857) (lf 6493992582353198022670) (lf 14430150857) (lf 14430150857)) (lf 16846250171)) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 16845873339) (lf 1062946276330856496) (lf 16845873339) (lf 16845873339)) (node (lf 70925010214945) (lf 999880487445594132) (lf 70925010214945) (lf 70925010214945)) (lf 141304358904033)) (node (node (lf 1008911880453079196) (lf 123159664394326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 6936615357632695353352) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389501029) (lf 999889283538616356) (lf 8389501029) (lf 8389501029)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 7305703363693911605260) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 1071986461069115472) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1035935128356700206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 1153019920428040206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101141145) (lf 8781532962685419290638) (lf 15101141145) (lf 15101141145)) (lf 16980549869)) (node (node (lf 103914386137229) (lf 98966247473176) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 16577495108) (lf 8389107765) (lf 8389107765)) (node (lf 15772459235) (lf 90170691190816) (lf 15772459235) (lf 15772459235)) (lf 9482770504547611443392)) (node (node (lf 6778429477) (lf 8855446045267516456984) (lf 6778429477) (lf 6778429477)) (node (lf 565315) (lf 6936714436824497684488) (lf 565315) (lf 565315)) (node (lf 69826572574823) (lf 8707746005082144538672) (lf 69826572574823) (lf 69826572574823)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9371954888128416448552) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 8191246156226359771144) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855513644349823500462) (lf 8707746011679214305340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112160656171140) (lf 13423370312) (lf 112160656171140) (lf 112160656171140)) (node (lf 1071961176731410574) (lf 9127223304) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 8781541968785162420236) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 10330428900450345598984) (lf 1035935129564659776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023591) (lf 1112492472791433248) (lf 2023591) (lf 2023591)) (node (lf 138553499156636) (lf 6936714443421567451156) (lf 138553499156636) (lf 138553499156636)) (lf 2105473)) (node (node (lf 14966579343) (lf 123156980039726) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 14898937907) (lf 4228243487) (lf 4228243487)) (node (lf 1062975421309026468) (lf 10738073632) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 8855301948771138011194) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 8707502790911056789516) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107185) (lf 1062957271447371844) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113261375897743) (lf 1008913529116033048) (lf 113261375897743) (lf 113261375897743)) (node (lf 132504104607913) (lf 846775145632071692) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416725) (lf 6493920524759159963662) (lf 16443416725) (lf 16443416725)) (lf 17249018041)) (node (node (lf 10671595667) (lf 1035944475614822484) (lf 10671595667) (lf 10671595667)) (node (lf 12416622745) (lf 1062947929356861476) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 8781496937186935144468) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 10625756967207516225560) (lf 123158187999296) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567473) (lf 5903588682303826657288) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 8707709969688055742500) (lf 7449976939) (lf 7449976939)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3441009) (lf 1006706695) (lf 1006706695)) (node (lf 892989) (lf 9372026963314640552008) (lf 892989) (lf 892989)) (node (lf 1679501) (lf 9445453618654073847820) (lf 1679501) (lf 1679501)) (node (lf 111830139851395718072385586) (lf 8781650087062056714310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 900827139132686376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1071955127001006092) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 7231916388498450808846) (lf 16711950551) (lf 16711950551)) (lf 114852675792889672658419772)) (node (node (lf 12684894365) (lf 1117018065000661092) (lf 12684894365) (lf 12684894365)) (node (lf 4362575931) (lf 891816092325429308) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 1153002877057892372) (lf 1843423) (lf 1843423)) (lf 141304224751841)) (node (node (lf 303139) (lf 136354475212896) (lf 303139) (lf 303139)) (node (lf 141300197728417) (lf 6936642379230459625480) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127639781) (lf 8707863092075386617892) (lf 139104127639781) (lf 139104127639781)) (lf 3522869))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 135802974158899) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 8707655913298387664908) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 130856782774366) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 846775146168942612) (lf 466967) (lf 466967)) (node (lf 1008923978503880856) (lf 122055320911886) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 135802974240838) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 7305703374689027883040) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 125905424130181) (lf 8264952078723155656732) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 8191093033839028895752) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 108863462883376) (lf 69826438291503) (lf 69826438291503)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 8855446057362144362542) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023109831) (lf 9127460872) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 8781541995173441486908) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 15302418532) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1071955126732570632) (lf 3288719401) (lf 3288719401)) (node (lf 1745107) (lf 1062926485121794060) (lf 1745107) (lf 1745107)) (lf 974951)) (node (node (lf 10805780631) (lf 954873085252239432) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 12013797408) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034719) (lf 90169885884436) (lf 53332690034719) (lf 53332690034719)) (lf 70927023841345)) (node (node (lf 1318945) (lf 139649654702126) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 15838576691) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 129753110380576) (lf 1892455) (lf 1892455)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 8855401031261475225664) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486246157188972610) (lf 666609716033650700) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507124990128) (lf 129755526299716) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685166) (lf 1112497969007476748) (lf 131954281685166) (lf 131954281685166)) (node (lf 12618104422856248573974) (lf 8781316789903305113614) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615675)) (node (node (lf 10604478610) (lf 1008923977362178134) (lf 10604478610) (lf 10604478610)) (node (lf 16711688377) (lf 1112496871911751728) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926440472734) (lf 107762072190996) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 70926084087873)) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241712) (lf 7305541231908302716936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 8191237164420267802660) (lf 16040960235) (lf 16040960235)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 7315267621) (lf 9372026971011221946454) (lf 7315267621) (lf 7315267621)) (node (lf 6376005711) (lf 7305649320498383061004) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 140750776959046) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 1116999921246863400) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 882803942785318926) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 96766553096206) (lf 16711868569) (lf 16711868569)) (lf 16980599021)) (node (node (lf 1286293) (lf 1144040762276560998) (lf 1286293) (lf 1286293)) (node (lf 68723570860085) (lf 16577429564) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 130851816718356) (lf 15101321377) (lf 15101321377)) (lf 141304224555201)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 6051252706886319079432) (lf 141300197630113) (lf 141300197630113)) (node (lf 9298240007368016167116) (lf 8781713118765142343716) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506487))) (node (node (node (lf 9740205152083657170948) (lf 3359103) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049777679) (lf 140754065293363) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 103363488743436) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 140753327095916) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 1026927929504596020) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 135799618797588) (lf 1515699) (lf 1515699)) (node (lf 1117015867118911640) (lf 130851414065166) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 115457138711704186634616894)) (node (node (lf 52228882882575) (lf 139648446742556) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 13289021510) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8707655924293503942688) (lf 59930162274341) (lf 59930162274341)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 9150593952646429409308) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940565910847266882) (lf 6936768480020026228744) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 110621361578709332299202606) (lf 11811815472) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 9297996781644673400884) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466154191170060422) (lf 140746616209416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084202545) (lf 130854501072956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1216014783430770703) (lf 16913031292) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62126769446959) (lf 806222408020246540) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 8707863078881247084556) (lf 14295916693) (lf 14295916693)) (lf 2023655)) (node (node (lf 10805780629) (lf 1035937878545055816) (lf 10805780629) (lf 10805780629)) (node (lf 4362543145) (lf 792723702357032996) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451415) (lf 8191147083631627206676) (lf 69825364451415) (lf 69825364451415)) (lf 70927023743073)) (node (node (lf 53328528793625) (lf 126455917625396) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 15972810803) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 6936768495413189017636) (lf 131407143526599) (lf 131407143526599)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 401445) (lf 9371954901322555981888) (lf 401445) (lf 401445)) (node (lf 1695939) (lf 8781316788803793485836) (lf 1695939) (lf 1695939)) (node (lf 958515) (lf 9445804930211334963268) (lf 958515) (lf 958515))) (node (node (lf 1728659) (lf 954870333990141982) (lf 1728659) (lf 1728659)) (node (lf 434227) (lf 1112511163147206668) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 8191075022739054264334) (lf 14430036119) (lf 14430036119)) (lf 16980599019)) (node (node (lf 1286173) (lf 1026943873429831776) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 135801497845808) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 891794095449096212) (lf 1843297) (lf 1843297)) (lf 141304359002305)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 8707493781512778776584) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846282987) (lf 8191246171619522560036) (lf 16846282987) (lf 16846282987)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 4093943821) (lf 9298276029010826690656) (lf 4093943821) (lf 4093943821)) (node (lf 7449731143) (lf 8707601870102859120652) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 1071978764487606352) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 900827139535339566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 9529876494) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711852233) (lf 103363622961166) (lf 16711852233) (lf 16711852233)) (lf 17249050869)) (node (node (lf 10805813397) (lf 1144050657881211000) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311925) (lf 135802840023108) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821409) (lf 6493992592248802672672) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700960)) (node (node (lf 6778298403) (lf 139654620758136) (lf 6778298403) (lf 6778298403)) (node (lf 9445602264933595480224) (lf 8707583853505326350344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1135037413930598604) (lf 7305793455477668479024) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3350935))) (node (node (node (lf 900803497552822404) (lf 13087473688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 806225706286743560) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756686) (lf 8191237151226128269324) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980582645)) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 16577101844) (lf 2023609) (lf 2023609)) (node (lf 15101239501) (lf 6936696429023057936404) (lf 15101239501) (lf 15101239501)) (lf 141304358887615)) (node (node (lf 10805829775) (lf 102265856147496) (lf 10805829775) (lf 10805829775)) (node (lf 1135011022429913244) (lf 1153030368271532102) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 130307497681061) (lf 8707709967489032486944) (lf 130307497681061) (lf 130307497681061)) (lf 3227913)) (node (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7305757404690416893960) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203907735759) (lf 8707863098672456384560) (lf 140203907735759) (lf 140203907735759)) (lf 3178833))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 9150449844055423057960) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 107761266884616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773255855) (lf 8781713125362212110384) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 1112497968739041288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107619411) (lf 8191246158425383026700) (lf 6107619411) (lf 6107619411)) (lf 16980549845)) (node (node (lf 31338296188937) (lf 963877535526600768) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564823) (lf 738678303241830432) (lf 1564823) (lf 1564823)) (node (lf 138553499222220) (lf 8781370836397368541204) (lf 138553499222220) (lf 138553499222220)) (lf 9445881521099733975230)) (node (node (lf 122606352326799) (lf 131952670539816) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 130853897093200) (lf 8523358271) (lf 8523358271)) (node (lf 134705543946405) (lf 108862389141536) (lf 134705543946405) (lf 134705543946405)) (lf 3260685))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 9150666023434607001652) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 7231763265011608305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 70926083956785) (lf 8781541999571487998020) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 95668115988614) (lf 878307490654584856) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783081) (lf 738667312688955404) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295802005) (lf 140746884644876) (lf 14295802005) (lf 14295802005)) (lf 1693419988264583224)) (node (node (lf 12416458905) (lf 963886881576763476) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 11006828580) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 7305757411287486660628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 17181892736) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 8781442902787499622436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 303117) (lf 9372062987713613070400) (lf 303117) (lf 303117)) (node (lf 15906480325) (lf 8191075021639542636556) (lf 15906480325) (lf 15906480325)) (node (lf 811091) (lf 1153030364848586822) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 878297596123529256) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 1062926485121556492) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 6936714440123032567822) (lf 16711868629) (lf 16711868629)) (lf 1144052860663447738)) (node (node (lf 1279055281669775380) (lf 1144037463741677664) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1126004373065261234) (lf 1062946277069520944) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585337444088922192) (lf 9932767252) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304358904001)) (node (node (lf 1008911880453079192) (lf 131955757547606) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728441) (lf 78074452492296) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314408036) (lf 11006509092) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 3288719375) (lf 9372081032898448162936) (lf 3288719375) (lf 3288719375)) (node (lf 14966972615) (lf 792710505600253964) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1153051255569743952) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 1116999921649516590) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 806232304161914900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950489) (lf 8191246159524894654478) (lf 16711950489) (lf 16711950489)) (lf 139104664527037)) (node (node (lf 10537312397) (lf 109961363914776) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 1112519962998456388) (lf 8389107741) (lf 8389107741)) (node (lf 15772475619) (lf 8707601881097975398432) (lf 15772475619) (lf 15772475619)) (lf 9482761497348356702400)) (node (node (lf 125905424130211) (lf 9372026936926361485336) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 7231862342004387381256) (lf 581699) (lf 581699)) (node (lf 62129856897071) (lf 8781532981377116962864) (lf 62129856897071) (lf 62129856897071)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9150666016837537234984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 108860778528776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372026984762365821102) (lf 8781532987974186729532) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13691363460) (lf 14228676692) (lf 13691363460) (lf 13691363460)) (node (lf 8781505959783715618958) (lf 12013600776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 9445624755439914237964) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757)) (node (node (lf 88520954929301) (lf 1116999922857476160) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023575) (lf 1112496870838009888) (lf 2023575) (lf 2023575)) (node (lf 138552693850268) (lf 7231862348601457147924) (lf 138552693850268) (lf 138552693850268)) (lf 70927023841401)) (node (node (lf 122606218043535) (lf 131953073193006) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 14899634270) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 1153009474127659040) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211535))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 8855446063959214129210) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490495625) (lf 8781289767206029213708) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363505) (lf 122058944790596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927837191354310790) (lf 1026927927625547800) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105564995961000) (lf 1112492471449255948) (lf 105564995961000) (lf 105564995961000)) (node (lf 1761367) (lf 6936642382528994508814) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 12550660253) (lf 1080980471888609364) (lf 12550660253) (lf 12550660253)) (node (lf 16711622837) (lf 1062939679999754276) (lf 16711622837) (lf 16711622837)) (node (lf 122609976598687) (lf 7305793440084505690132) (lf 122609976598687) (lf 122609976598687)) (lf 70926621089889)) (node (node (lf 10625756967207516209176) (lf 131954281152576) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567457) (lf 6051162634893771505672) (lf 70922862567457) (lf 70922862567457)) (node (lf 893035) (lf 8781496945983028166692) (lf 893035) (lf 893035)) (lf 3277089))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 892941) (lf 8855446078252865290324) (lf 892941) (lf 892941)) (node (lf 15906480269) (lf 6493992581253686394892) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 9445732873716808532038) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 954870334661230632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 1112519959240359948) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 7305703364793423233038) (lf 15101255833) (lf 15101255833)) (lf 14020088513050675347516)) (node (node (lf 1319069) (lf 1135032463510175844) (lf 1319069) (lf 1319069)) (node (lf 68723839311931) (lf 12616958003) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 122055723565076) (lf 17248821471) (lf 17248821471)) (lf 141304224751809)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 666607517010395144) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091621) (lf 129753378816036) (lf 139104396091621) (lf 139104396091621)) (lf 3359031))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154436111) (lf 16576544819) (lf 3154436111) (lf 3154436111)) (node (lf 14966972559) (lf 8781442889593360089100) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 140752387571806) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 900827139937992756) (lf 5838659603) (lf 5838659603)) (node (lf 516135) (lf 1112492471986126868) (lf 516135) (lf 516135)) (node (lf 1117015867253227672) (lf 8707863079980758712334) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2089087)) (node (node (lf 18144022421519) (lf 105563585773596) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 999907980940656710) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 792721500716531744) (lf 59930162520133) (lf 59930162520133)) (lf 3318163)) (node (node (lf 125906229436549) (lf 7084387479601361141788) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 90169080578056) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567834702) (lf 8707755012281399296048) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 9372026949020989390894) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 122054918258696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856946257) (lf 12617121852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215997190170861574) (lf 15436636262) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7583703087) (lf 1112519958971924488) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 1071933684510752780) (lf 14295916741) (lf 14295916741)) (lf 974935)) (node (node (lf 10268893321) (lf 963880284506996808) (lf 10268893321) (lf 10268893321)) (node (lf 3825639465) (lf 10738393120) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 8707601874500905631764) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808625)) (node (node (lf 18144022470681) (lf 102266661453876) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 15839158380) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 130852622024736) (lf 61029808365639) (lf 61029808365639)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 385059) (lf 8855446067257749012544) (lf 385059) (lf 385059)) (node (lf 1695949) (lf 8191020978444014092300) (lf 1695949) (lf 1695949)) (node (lf 140753663541424) (lf 130855037943876) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1220755) (lf 1116999920441557020) (lf 1220755) (lf 1220755)) (node (lf 1080969475564880040) (lf 98415686582284) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038163) (lf 6493974567954688507918) (lf 14967038163) (lf 14967038163)) (lf 8523833435)) (node (node (lf 12483543196) (lf 1026938375871692886) (lf 12483543196) (lf 12483543196)) (node (lf 12416524441) (lf 891809487940640816) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 8707745989688981749780) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 116061638510497148122693696)) (node (node (lf 123708011454623) (lf 123158724870216) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241696) (lf 630578719991365640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726115) (lf 107763145932836) (lf 15906726115) (lf 15906726115)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 4094042125) (lf 9150666047623862812768) (lf 4094042125) (lf 4094042125)) (node (lf 7449747535) (lf 738667310071709708) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 8781713137456840015942) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 1135014319756378152) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859493557) (lf 1112496869630050318) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101239497) (lf 8707655914397899292686) (lf 15101239497) (lf 15101239497)) (lf 139105067180221)) (node (node (lf 1286285) (lf 1135039060579942512) (lf 1286285) (lf 1286285)) (node (lf 4094124061) (lf 1071960072789655603) (lf 4094124061) (lf 4094124061)) (node (lf 141302345490593) (lf 140747421515796) (lf 141302345490593) (lf 141302345490593)) (lf 141303956250849)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 6936696422425988169736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1135039063399416036) (lf 7231970450385677025328) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522871))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 61027123585039) (lf 806221308240166920) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396716473473078771784) (lf 8707709956493916209164) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 140753461313646) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 999897533499818004) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 140747018862606) (lf 6376087635) (lf 6376087635)) (lf 115457138711701987074490430)) (node (node (lf 52231030431759) (lf 98966650126366) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971869) (lf 13288529990) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328208785445) (lf 8781442900588476366880) (lf 64328208785445) (lf 64328208785445)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 9371954881531346681884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 96766150443016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203907735787) (lf 1062946276331094064) (lf 140203907735787) (lf 140203907735787)) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 8855301945472603127860) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 5903597691702104670220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856716849) (lf 140750105870396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105864873598982) (lf 17047249022) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477609) (lf 639588120886624268) (lf 4362477609) (lf 4362477609)) (node (lf 1745093) (lf 8781650055176219508748) (lf 1745093) (lf 1745093)) (lf 2023639)) (node (node (lf 10268876937) (lf 1080973874818842696) (lf 10268876937) (lf 10268876937)) (node (lf 4362543129) (lf 846766893926080548) (lf 4362543129) (lf 4362543129)) (node (lf 52232909938719) (lf 96766955749396) (lf 52232909938719) (lf 52232909938719)) (lf 70927023743041)) (node (node (lf 53330676293663) (lf 131953475846196) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 15973376110) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 7305703376888051138596) (lf 131407143297191) (lf 131407143297191)) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (node (lf 499761) (lf 9150666030031676768320) (lf 499761) (lf 499761)) (node (lf 1925327) (lf 9445399575458545303564) (lf 1925327) (lf 1925327)) (node (lf 974947) (lf 999907975236288582) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9395658764) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 87970459942926) (lf 122609976631495) (lf 122609976631495)) (lf 16980598971)) (node (node (lf 18143888187405) (lf 1035951072684589152) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091634) (lf 11811577904) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329681) (lf 108861583835156) (lf 70925010329681) (lf 70925010329681)) (lf 141304358969585)) (node (node (lf 864779649745649816) (lf 138551887888456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 8781280757807751200776) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 7315365925) (lf 9372063005305799114848) (lf 7315365925) (lf 7315365925)) (node (lf 5302181903) (lf 8781388846397831544844) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 15838576720) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 12013649934) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295834777) (lf 8781496933888400261134) (lf 14295834777) (lf 14295834777)) (lf 17249050861)) (node (node (lf 103914654638221) (lf 1144052856904466556) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575901) (lf 999906881429028932) (lf 4362575901) (lf 4362575901)) (node (lf 17248821409) (lf 6936714450018637217824) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700928)) (node (node (lf 3557105701) (lf 139654889193596) (lf 3557105701) (lf 3557105701)) (node (lf 9445602264933327044768) (lf 8781370829800298774536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135039063399366860) (lf 882802289357127728) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 13087506460) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458762415) (lf 846751500763291656) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756680) (lf 107761535320076) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16712114405)) (node (node (lf 1253401) (lf 1026927929907249210) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1062947928283119636) (lf 1564851) (lf 1564851)) (node (lf 16980386005) (lf 7231844334202947633172) (lf 16980386005) (lf 16980386005)) (lf 140204578824415)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (node (lf 1135012671898681500) (lf 655411) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 125909316706469) (lf 8781496943784004911136) (lf 125909316706469) (lf 125909316706469)) (lf 3326217)) (node (node (lf 3154452519) (lf 8855301933377975222302) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 103363220307976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735727) (lf 8781650074967428808752) (lf 140203907735727) (lf 140203907735727)) (lf 3211601))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 9371810772940340330536) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8781532959386884407304) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017742) (lf 7305793462074738245692) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 147336437276676) (lf 13087752250) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176731410598) (lf 135798813491208) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 108861046964236) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 10330428900450345598996) (lf 1008913531800387648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023615) (lf 792721498770374688) (lf 2023615) (lf 2023615)) (node (lf 123159531061404) (lf 9445453623052120358932) (lf 123159531061404) (lf 123159531061404)) (lf 9445881518900173848766)) (node (node (lf 10671546511) (lf 98967723868206) (lf 10671546511) (lf 10671546511)) (node (lf 4228341791) (lf 135805658841168) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260036) (lf 9445624766435030515744) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 9372026952319524274228) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8190993956846249820172) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577380161132323242032) (lf 9445624786226239815748) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 113260302033030) (lf 900827138058944536) (lf 113260302033030) (lf 113260302033030)) (node (lf 132503030849705) (lf 1112479277309526028) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 8781713105571002810380) (lf 16443416773) (lf 16443416773)) (lf 1693423836756623416)) (node (node (lf 12416393353) (lf 1008922877850550356) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 16577232932) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 103364025614356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889525345)) (node (node (lf 10625756950164884652056) (lf 131953878499386) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583841) (lf 5239505895649074839560) (lf 70922862583841) (lf 70922862583841)) (node (lf 9076870067985174806694) (lf 7305757420083579682852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 892965) (lf 9372081002112122585152) (lf 892965) (lf 892965)) (node (lf 13758931085) (lf 87970325725196) (lf 13758931085) (lf 13758931085)) (node (lf 811059) (lf 122059079008326) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 878300894658461736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 1062947927746248716) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 8191093037137563779086) (lf 14430150809) (lf 14430150809)) (lf 2072701)) (node (node (lf 10805813397) (lf 1035953271707844708) (lf 10805813397) (lf 10805813397)) (node (lf 1548349) (lf 1112519961656279088) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922144) (lf 1062930883168305172) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141304358772929)) (node (node (lf 1008911880453062808) (lf 126458870415456) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 8781289765007005958152) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057873125) (lf 1062939679261327396) (lf 132507057873125) (lf 132507057873125)) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 7449485359) (lf 135798813253640) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8191147079233580695564) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 1153052355081388112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910035) (lf 1135014320159031342) (lf 1677910035) (lf 1677910035)) (node (lf 9002857884217955877012) (lf 792714901700608020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711753881) (lf 108861181181966) (lf 16711753881) (lf 16711753881)) (lf 16980549821)) (node (node (lf 12684861589) (lf 123155503644696) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187765) (lf 1153057307447263300) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 8781388857392947822624) (lf 15504007331) (lf 15504007331)) (lf 3162371)) (node (node (lf 125906229436579) (lf 6862999529118679597084) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 7305649318299359805448) (lf 1614019) (lf 1614019)) (node (lf 69826572574767) (lf 891809488611885104) (lf 69826572574767) (lf 69826572574767)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9372026945722454507560) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 8707754990291166740488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372026984762097385646) (lf 108864268189756) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13691486349) (lf 14362894422) (lf 13691486349) (lf 13691486349)) (node (lf 1071961176664227982) (lf 16577003528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531287650685304852) (lf 999876089399083020) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 991351)) (node (node (lf 10268893333) (lf 1135014321366990912) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361316282518) (lf 1112497970349654048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 738671708118220820) (lf 1826911) (lf 1826911)) (lf 70927023841393)) (node (node (lf 122608365592719) (lf 136351119769646) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 16577708126) (lf 8523341855) (lf 8523341855)) (node (lf 9003074083391570215076) (lf 122056528871456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 8855337980866691924032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514207752328) (lf 9445372553860781031436) (lf 110514207752328) (lf 110514207752328)) (node (lf 141303419347121) (lf 8781650085962545086532) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880040) (lf 882803942651101196) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248672278) (lf 7231790287708884205582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315)) (node (node (lf 12550660243) (lf 1135023667417153620) (lf 12550660243) (lf 12550660243)) (node (lf 12953526441) (lf 1112518861339328548) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 882786896194338836) (lf 140202699579551) (lf 140202699579551)) (lf 70926621089857)) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862534689) (lf 6936606350433440595976) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255299691) (lf 7305793448880598712356) (lf 8255299691) (lf 8255299691)) (lf 3326241))) (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (node (lf 4094042149) (lf 9372026969911710318676) (lf 4094042149) (lf 4094042149)) (node (lf 1695823) (lf 6936714439023520940044) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 129755660517446) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 1008913530189774888) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1153019920293822476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 792711605111881742) (lf 16711868617) (lf 16711868617)) (lf 141304224768237)) (node (node (lf 10537312397) (lf 1144039662764933220) (lf 10537312397) (lf 10537312397)) (node (lf 4094124085) (lf 12617932860) (lf 4094124085) (lf 4094124085)) (node (lf 15101321377) (lf 8707863083279293595668) (lf 15101321377) (lf 15101321377)) (lf 141304224686305)) (node (node (lf 811043) (lf 139653010145376) (lf 811043) (lf 811043)) (node (lf 141300197695665) (lf 81372987424776) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057823949) (lf 130852890460196) (lf 132507057823949) (lf 132507057823949)) (lf 3408183))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243471) (lf 2023475) (lf 4228243471) (lf 4228243471)) (node (lf 16040714383) (lf 7231970430594467725324) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 9445804944504986124382) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 954870335466537012) (lf 5838725143) (lf 5838725143)) (node (lf 516119) (lf 882803943187972116) (lf 516119) (lf 516119)) (node (lf 1117010369560772760) (lf 8781650056275731136526) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023726687)) (node (node (lf 34636831121423) (lf 131951865233436) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 1112511167039520838) (lf 139100906021021) (lf 139100906021021)) (node (lf 55531981545509) (lf 8191147090228696973344) (lf 55531981545509) (lf 55531981545509)) (lf 3326211)) (node (node (lf 810740302977712260) (lf 8855301932278463594524) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 8707601867903835865096) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 8781541988576371720240) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 7084387492795500675124) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7896134315035445444742) (lf 129751499767816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856946225) (lf 122058407919676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1216014782356905990) (lf 16107724912) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35737416622121) (lf 1153019920025387016) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 1152998479011381260) (lf 14295916693) (lf 14295916693)) (lf 2040055)) (node (node (lf 88520954912905) (lf 1008916280780783688) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639449) (lf 16577200160) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 7231916391796985692180) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114341567) (lf 15838666860) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 140748226822176) (lf 61029808136231) (lf 61029808136231)) (lf 3522835))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 483375) (lf 9150593972437638709312) (lf 483375) (lf 483375)) (node (lf 1679555) (lf 81373255860236) (lf 1679555) (lf 1679555)) (node (lf 140753663525040) (lf 140750642741316) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14161191059) (lf 1144021518205829148) (lf 14161191059) (lf 14161191059)) (node (lf 131954281685160) (lf 135799081926668) (lf 131954281685160) (lf 131954281685160)) (node (lf 14430134471) (lf 6936696425724523053070) (lf 14430134471) (lf 14430134471)) (lf 8523833403)) (node (node (lf 12483526802) (lf 1117010368419266646) (lf 12483526802) (lf 12483526802)) (node (lf 16711622825) (lf 891809491229130800) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621381278) (lf 8781532965983954173972) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 141304359002361)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421873) (lf 8190984947447971807240) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846266603) (lf 8707745998485074772004) (lf 16846266603) (lf 16846266603)) (lf 3506473))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 7315365937) (lf 9298240000213807661152) (lf 7315365937) (lf 7315365937)) (node (lf 5436465167) (lf 8191093036038052151308) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 9445804931310846591046) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 878300895061114926) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 891811142040076302) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 8781442890692871716878) (lf 16711950549) (lf 16711950549)) (lf 16980598973)) (node (node (lf 1548445) (lf 1144046259834699888) (lf 1548445) (lf 1548445)) (node (lf 4362575925) (lf 891820490371940420) (lf 4362575925) (lf 4362575925)) (node (lf 2105569) (lf 8781713109969049321492) (lf 2105569) (lf 2105569)) (lf 141303956250817)) (node (node (lf 2751766563) (lf 139654083887216) (lf 2751766563) (lf 2751766563)) (node (lf 9445602264933595545776) (lf 720650712538939400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080994218402152652) (lf 103365904662576) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 1112466082901360648) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791076936) (lf 8781496932788888633356) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852564565)) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 12013699092) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 9445795893325266255886) (lf 8255168603) (lf 8255168603)) (lf 141304358985951)) (node (node (lf 10551960982613844549654) (lf 131951999451166) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1135012671898730676) (lf 16577511494) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13134604257418382426148) (lf 7231970441589584003104) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178761)) (node (node (lf 1026919682161262724) (lf 9150666010240467468316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 8781442887394336833544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735783) (lf 1071953475720052784) (lf 140203907735783) (lf 140203907735783)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 8855446060660679245876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 6051171644292049518604) (lf 1646665) (lf 1646665)) (node (lf 70926084186193) (lf 8191246189211708604484) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 96217938911367) (lf 878287699444989976) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703081) (lf 806225706555179020) (lf 7583703081) (lf 7583703081)) (node (lf 2007253) (lf 9445732841830971326476) (lf 2007253) (lf 2007253)) (lf 2039929)) (node (node (lf 12416393365) (lf 1117002671837872200) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 90165322604580) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 8707655917696434176020) (lf 69825364451359) (lf 69825364451359)) (lf 70927023611969)) (node (node (lf 35736342732825) (lf 139650057355316) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 16577839214) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846534) (lf 792723699739787300) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (node (lf 401421) (lf 9298239982621621616704) (lf 401421) (lf 401421)) (node (lf 1925315) (lf 6493974566855176880140) (lf 1925315) (lf 1925315)) (node (lf 974931) (lf 13288210502) (lf 974931) (lf 974931))) (node (node (lf 15944596496403) (lf 1026927928028200990) (lf 15944596496403) (lf 15944596496403)) (node (lf 417827) (lf 12013633548) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 8781370833098833657870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816747)) (node (node (lf 33537319477269) (lf 1080987068958376032) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341499) (lf 12013928496) (lf 12819341499) (lf 12819341499)) (node (lf 53332689952801) (lf 8707754996888236507156) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969569)) (node (node (lf 1008894837821505688) (lf 139651399532616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 9445363544462503018504) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584194661) (lf 8707755005684329529380) (lf 7584194661) (lf 7584194661)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 7315169293) (lf 9298276037806919712880) (lf 7315169293) (lf 7315169293)) (node (lf 7449862223) (lf 9445471633052583362572) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 15972810832) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 1008913530592428078) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1062927584633184270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711852185) (lf 7305793436785970806798) (lf 16711852185) (lf 16711852185)) (lf 141304224653501)) (node (node (lf 10805813389) (lf 85772107743256) (lf 10805813389) (lf 10805813389)) (node (lf 8389140541) (lf 1112511166905303108) (lf 8389140541) (lf 8389140541)) (node (lf 6913040483) (lf 7231862355198526914592) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 6778331173) (lf 8855220865286147522584) (lf 6778331173) (lf 6778331173)) (node (lf 9445602263833815416992) (lf 9445453616455050592264) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 8191237171017337569328) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 7379454317793297612932) (lf 13087522846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 846775145363636232) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 8707745985290935238668) (lf 5839167571) (lf 5839167571)) (lf 16712114389)) (node (node (lf 18143619768329) (lf 1144021520219095098) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466535) (lf 1112518860265586708) (lf 1466535) (lf 1466535)) (node (lf 15101239453) (lf 720657309608706068) (lf 15101239453) (lf 15101239453)) (lf 140203773386943)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (node (lf 4362592315) (lf 1466448) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 107762877497376) (lf 134706081079493) (lf 134706081079493)) (lf 3178765)) (node (node (lf 6912548903) (lf 8855446048566051340318) (lf 6912548903) (lf 6912548903)) (node (lf 7822338331541218279556) (lf 8707709954294892953608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773485287) (lf 129754184122416) (lf 140203773485287) (lf 140203773485287)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p29463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13aa7f1c7fd1fc31e040434fdf884a11e2041ce170a7a3852040c0810012020a74cc6830dd51f3e1f38443093a01141ff41f9809a3db20f8c2f10c963a643e7400d83f200340f8428180c20a040544e3d830e0c3a22cce3d08b2116c72d47d585e21f843ea4fdd802e03827edc18b1f793f663bc878190ce1e027ebc3eb08813f561f3804508013f4e1d88e1c9f7b3ef40994fd182f63afa7e7c057006a01e27e6cf990a153f2e0aa85069c233844228823d1c29217609181c49073217441c4fc9890e199a79ec54b1e792146428864a9f8f02d40714fc5802204e27e1c01303e53f0600981ee9f7f04e47dec011014d3eee35e81369f7300542204fb7891614323ccc4431f6d01ce433879880e301cc00080709f6f0f9c28284a71f6b12647d540d181a21e6e42a879a9047216c411481590ba20527d9c203050d0d1616283449f47112c7d14fb182aa3ebe2ab850a9f5b06b440287af8fb61eba7d5c4411f5316ec2dc86669f4f153c7d2c14d0a15390e16b830e9c7b213c721845f1c79213e22a84531c95202642788089f47057c0474fa1803211027cfc0fd01b90f462aa83d09f3b1be43064ec388863b0a7cdc0b5026d3e6635e83449f2f11047cac3ed0ccd3e4e019808a9f23055409a4f8f829204ca7c6c2d701c13e2e0bd8f789f1305540454f8780ae02a27c2c18b014d3e0e0c58ebe8f131f6c3c44847893a141a3d6c8470f593e0637c854d0a6d384611e82411c213dfe34286ea9efb029c0048f769ef704ec0994f7980ae029a7bbc44b1eeb057c0454f738d3a1a642984f7185fe198c2d04f6f82c2071a7b6c02100dd3dae21a80a69ed3062c29b4f678942059c28443d18df214da1e0c3c107a20c3a7b2c2c9058e00723e0c8210f813d8e0c285329e7700b479d4f6180163d7e22680909ebb010c22184a907fd3d6e014813d010d3d660c08183061d3d5e0ff8e769087208442145fb887a14ca2fac5fb0bea1102772c699073a3b92382c6990e09100e01c842d08053d5635886910e1e179c3784f538586035419582e29ea301b43c5c78b10ca1dda7a7c4a10a193d362a7850a9e971f943fe4f4988ee3d1e3c487db10093d162ac850a8ef721543bd4f0989161412439cf0910e5210643388409e870e5c3a283dc867b0af419e4f4190ea21ca79fc30507b91f9643387e49e773cec0434f3d8942141a79dc3f51e731e243ed87ea9e6f1fc442a878e9e6b047403d4f3381920b423ebc8750fad1a9e34786a69e6337cc6f584211bc13cbe10285a29e4f0e4c7934f2d860a04a2795c0ef08fe12c2794c6990a521c1418284be9e4f080c15282849e4b048c03d4ee18d2e3b82791c4b90a653c8609181c09e3f124c3334f1d874217f4101828e9e371a5c19b8ee09e330e843054ef98d063be278bc32f072e0aac1eb4f15860608aa356c697066e1ab2789c6970d593c4606c85069d2f1a3c3368e8b0d4a204678488108f9708641788e970f611dce3b987ca85a30aec1684f0f8d321ae43804f0d90da2022780cf0102113c2e1618373064e1a1c1714ee78d363b9a784c87510ad3bfe191868f1dfd1ed642687b49e0f1f7442dc85d10b53c161ab8ef69e07042c780c7a310c10b9e16182e69dff086c3528efd8f6a213442f4efb85860c9c1714ef98b9a1baa77bc3230d1e0aec33781dd0d4a0b3c77ac7c510b11dc623f8771101a123a779c1a71de31e0443387aa8fbf1dcc3ef47a190ba1e82777c079085d205e40b883b909a20ea776c6970cfa3b9c17b86ac9dd71a5c340832d0d59213e436879e8eeb1dd4427864a9dd33b2c3ce4ee78ac2168a3e2c86d0f893b9636087048f9b1dd43e682f0906b21d441a4ee380d62f3a74dce9b1d153b8633d86ac9dbf197c1874edd8d160b9276dc279061d3b66091807e9daf108454147a38ee21e8a76ac2c50d321b0433342e185860b82172c2c305c93b4e08e807e9da309141238c6a989b368c1268c4c9d9f077c10c4ecd906a21d43d84ecb90ea20425dac6b90e050a2e5da8bb108422eca144c28906060a2a764c5590236056c0e34ec783a20832503c2c5068a195418742df85860b7a2c8c65b0b11162e34d82070ace16821efc58b0ca216421edc3df05ea0f6a502ca0714061c5c5024ec5947629643978a5c94c30bd4181822e94bf28f452f871314c13b0e0ad84a90a0d3b060bf8ebf816a04ca75ec03f01153aee3a383970e093ae61e783bf061d3ade25c84169d6b1134759c03d01191f9e42a87e69d630cbc1188eaf86060f5a259c69509653ab6225803b02ca022a73fc03f1cfd10661f484189d5700fc223808c8b4b0b2407b8e84846708142d2422d845a0bdc1194ea9841615842d04ea7814e02a403e807b01f60e7c19a8e849d4b0c9c1ec47bd87c615cc01883f68edb1db43de4ea38b661102750c39f061d1ee643387b89d3f09ac04c4e9d809a01ba74dc64b10263a6643688508fdb21943f647c385e21f0c74bc8750f993a56131861305613a4e112807c9d23014c04c4e8987461ae47444e8f8efe3a36432878a85df044418742eb85d60bbc1da4825904e2092745c47f095d3a2634c852b0e721c12743c46b0c1d3a1634d8205061d3a0e33b85bf1cf13a0623780ac83cb07940f5801c9cff111c20046038d32180c73ec20b0b4d39ee10285a09cf3157c2bb4e778abe1662350c68f0d41) (ReplayFast.packedGroup 6 0x43a63618344a1cf1de43c08fe683cf079c00e4fd98aae14127c6c13d1fb242c208fc11f1f1942ee23780a6a16f111485b4e3d831238f2406c0b521763afa325c80d0c9542ee09b81892175439640f880a902711fc257848f1e1a204a871cfdb08860f9c250846d0a96110428286bb0b0a438605b90c4a1bf3a2c09c50dd888a12941ff50db802607d210dc7cd0f62086a855c3e9215543660b58096a1af43340d390d58f5a1e42769c0351da5434e0a98ea6a1a300dc03d50cf80ce0c3a866c46102e2025a865c0b5219300d4250811d01b9431e1cd8344a18b12d424450c3812e3a3c04350c184e2026a85fc4490dc612ac28650bd8b66410a85dc7e10a1942e61cd87e0a16f160c82d50b58b063f6a859c04b00d93ce679c8086a163040403650af889a42b601e8090a15716cc80f50a9889a023a853c32f045542960099094a14706142368f78a14311bc1408f591ef1427e2ad850a9f9b11bc7e6509d8246401279ccf3907ed426e2db90998b6a199a84bc0db01ba1a34170509583de07cc2c082e2a127103c13185930c1542460098078a11f199c2db8440a11b15ac1fb508b891615642835089841e01ba7eac4451fa9421e26f81c6a10b005c0f94fd58b063f52801d00305c503962078f371d21037e072800b01bd41ee22485810af641ea841c6d30ccd42062af81ff0b3219dc41b87f70aed41fe3718fd78da63f5c333507d808207cc00b80dca0f7142c28386d31e3d41e61cc87e0a0eb41d40434fd99fb2021a83bc7e50ef6414283ac7830ef601b2839ce8d20c541c602290118b064042837c44920db1b742e9506b808a160c20250698eca1d8c35c8708a0cf0e743608708a0cb15842d0506384ca3a42830c46304e23caa82fc435087a175a3b4c83b0ed14176053805f061d416e2d9862b0bad3a7e2318e9ea0b3048c03c44a38c26175a24ac5b70b6a12542518666823300dc315822505623ff415b827902320bbe09082eea0af1fac3c48086a0ab107c79250538fda1f8a828c02d084607e40ef83f6a09f00f4044504d81ee03e400e504b9d1a025a824c17d026e411e3f08f44a01f00fc225900ea08b004403d504388d61102820c6890b1140fe81283f6a07b10d4045503b88460fd281cc123010140de7fd80789d7b111c75e4e9f80963a7a81ac81d106d40ce234806304c602b2818c1d1003940be1e9862d056940b60a38ea68b0b15f42c28666a05719f42b08588a0471be43b05005806e089403c4ff7877a40127f3c021010d3f7e36d8fa89fb7110c7e8c043095210127e6c27f01513e6602580968233401403c410d821a04641874f8188ce105a7abc27f08de02aa795c04b01313ade234806301593a9e05a80dc9d171b041ce83449cef09ac7484879802e036a43ac22104520c3a436c46900c6029a435c0211fed219e1628fcc90cb015c753485588a23f9a429c4511fbd0f4623583d090a31a54795484f8d263d5a426c4651d6d20be3498e768b331a4c2cc43f587c60fd21fcc3e307f10fce1f183f287ef0f8c1fb44af8d2a12ba416c6951d151a8e34786a28d4b1a3c35244b18d2a12c2379c6910de51bd634886f48de31a44378440b87ca102a207c3e5081d0b3e15d82ce881b0f942064827828e3f423f0c2c51f3111663f08458904311b47ed47e188a2213a3edc46b1f0102c63f080b08f4b1f843d2476f8fb61dba3cac7db0f2910ce4338432800f219c0034819904e2062406c82710191e9e41387a6903f2134417481d90da21423fcc86d10d51fde436882c89f321d427c47f5904221e23b5c8550ed51fc642a87f08f2f21943cb476790ca1d9a3e9c865103d192e429864a89f3207427c44338fee10ca3e8c7f908651e5e3fa843285e31f4c17847698fa20bc2058c7970161001e3b480068edf1dbc003476b8ed6001a3b3c767000d3a4622e8e9088070f9c2014f55871a3d52797c69b1e5d2ed634c8bb49e2f1d1478b4ebb8d323aea754c69b1d5108ce34d8232883b0fa420e441587d21052380c6990e011c2634c87088e071a64381448987d612221ffc3e707fd1c1e34c870685c70b0c17145a38d36168a73ec69b1cf9169e34d85a68b3f1a6c2cf4e7b8d3639ea2d0c69b0b41106e1f4841a882f0fa420b456987da15a21fec3e707f910161f3840488030f9c20044bf8d3a12fa7b8c3e720450a0623782808cb319647b84f5d87ce3d723a4c7491e3539fe1f38e7ea053122c2835027885601ea812c7e50ef1408e0228443094e161420250218ab2211a80fc467088140761f484291eb9406e114822102fa05e418748478886211a791c4651e45406621a8506a02f09dc763501582f604cc0e1801101720ef41e680a5202709dc187484990422122808c443201f0f9c24e8404a01b1bbc2f84f6388da153c7b1500b861e017c05250098246071a803c03908860f9c24e842d07fd3fc608b8ff0a00b0f347fd5003808207ca800c05307ca1de43c687ef00da01bc04b8099081a03ac1c581fd1fed3ffe3bc878d00da025c07e816b037d3fee02c8ffa9ffb0ef413e82b49ff7016c1874ff19fe203727fcc5ab0be13fde7b6806d1feb0c843e54ff388d6153c2994ff1802201e2766cecd04313fbe2258fed82be3e4a7f5c48b095a03f42ac84ea9fd310840168fe308f13f9e0108fe68efb1f6c3be4fe79fc63f7a7f2c4ad01fa)) (q (ReplayFast.packedGroup 6 0x14c74687ed21260262934c027084e0fd28e6cf87225f44bc8e651dd805a0fd28e1c7ed1d1a014c8e18097095a4772933c04b237a077c7b6526584f609dc0898f590389498e22485c90a194986026840ea05304ec814525f8efa01c292ec7c31e6521361f484291099496e1f4884ca28715348a151838892460a867c0ef1059019603290cea4b3111c1ff4f478052021c7a391eca4af062c09c525590c61a92929ce5d24a310847274d7b828604f46bd524f88ca14c2926c04b08ae458e8b1806ca4970134211806ca493116c2064fdd80823f740fb4efd84323bf4352524788fe123a7a4cf49010d4916312847ca03f0fa480f52438096115c7cc878b242107c62af81f0a483018c2348416a47f0cc41ec4fa19f4204da91ec42907f948ee2138476a1b7002486d523988aa187423c4f2d86623cb41ec440588861012863c137218e04ca91bc34b132d48d622e91c2a467115c23b52318286021a917c44307f948b637486e70b0d48ae0b380dea45319b435152278a5648961d18706a4473324670857319e102462258169012116162c28a17808a10121aac35d06c20d5450b522180963b04037521f849a48761248e18a437368c63552199702485e2108b76a42b009c81f9210a403036490052138db61622908c427004e01b2907c45701313d4622b804b1ea20262906ca8d084e2d82905c16124131b8428452078ff611e2902c62923213ce60168f38a4071f9c1fb52018d1a0b926cdc26104be366a6d1d2011bb2096c6d1520184aa09446d551ff849e316a8fec0f7003947ee62c8573194102560258094a3f3115c04d51f788ae11e28facf4b08f147ce01783f4a3e311e401791b6a3df19bc89048718ee621c28f6c45108f147ae22b8ccca3d31a6c34c8606a3cf012c03751e58082036a8f1ce8d1d2147862d584550f2d412e025904b0efd477e0b584ad0a4d47760b58532a3b700cc03d51d9884e10846de912517d9475e1308da8a0130f4c80451d1889247446e651d5898a105a8e9c053081d4746225824d18b1473e1cf8286a3771e0474691bb010d473603d807d04064402874c18b21d2005405351cb806646c28e4c169011d471e19a822ea38b053409951c380a610328e0c45f0b6240328dfcf4708f541268248132a37b00840258f2b012e3db4036838b01d20a4c435c1fd10d546ee0008096a373013420651b79e960fd28dac02d010d3e260048f88a36701ec03e80f310e940f6019903d1f0d46c6226808ca35f10ac03f84d3082d177677581ee8bab175421c85dca35b17e410585a0a35701ac77f4ebb8d7214a475d51a9840608aa8d3c10b0a921e9441446bb8d76110286ec04308524372378c38d0de14696004801303ed0a0e14181830155468e2108476a3430f9c2218440a33f112c0af8506a33b19bc352519b83720dc41ec519980c611a405451978d621bc2799c673063a0d6c799437586ea3d4a8cac66d0e3245a21dac725063e1a8c78383b4a327115c23c8795013146462d985d8a31f1ae4382518d8da614128c5c6d322154626315846f0c153a1e37c8e86a30f4524429518587461c228c1c557228546063638504a2bf05248af517f82aa023a8bec627109645ee41c88150b3219142575179887a45de2fd853122eb0e8c38141cf800e072e0e581cd839e07348b551738ef63e7a81ad035109d1f1e3da87c6938f271c75f516b843245ac2bb5171809a3e3401383e30ef21fbc3fe806d081a11dc07f853f0342021c79d878310261f9c33b83f6a2df06140e25015829a40528b6c14d0a0d45ae3fb87b2a2d31a8c78383b2a2cf15348a950b1804642c28b2c493093e426a8b1d15508ed45860af90a882270494089830ea2bf05fc0df4ec1a0961dda0a3c1471d8142662ee85d70d7642623b5c76b0f0545762368185014d43a623690e8a13f1b7484f515b87a60ada8acc14f1d79455e82587fa8f2b1e544025011885e3aac80851558efa20128a9c6f908d614c2808c42f202201148a78c72a2a30914685514f848a36a28a6c04d1f1b00847c651438dba1412808d143085e38648088c72a297160c20284950bad404612290111b5145263f887fea28f11b42995145830a3d5a8a1c24d18e51efe74687bea28311840b8809a9f570fa47d5513f9d1a44da423c4e3108d4436746910c9f9f04747e7513d841e0ac2829d05307ed44ee809818d831a029a89cc7e507ed44de029845d012d44d625d84169f3f009c1fa806d09163e7a899c53b09e53cf60b28f3ca26316b4219512f9ef20e7c7c34fab88ce3eaa896c26b013544ae09b90b9026544a6215912788d2017420c8865082d449602e83e908562132891c44b1f11448618c86a2a23f09c4748511d86120a1a88dc4b9222e110488cc5650839445e25c85a1083943b68768132a22b142c28386850d76199a889c4b90a9610742ff8530a223122c1fa510f8d820e74381510d82d63e624e3c39b026d270e4da89c30812271a874c18b014e02ac220801104f643a409c510b8af215fc333510990921e4a883c49d08520ffa882c54b0a09440e0b58ebea203049c08a830ea1ff1e047ad4f978da6426c7cb50fd8d06162287dc5812135404e0539013015143e619582e2a1ef126c84d50f580ae4012879c18d031e0c3a809c39f202543c601b80571d2543be0a98f9aa1db0624875c441026e) (ReplayFast.packedGroup 6 0x2c161228b04a673077c5904ba188921ba40b08f4c97172e2c3778ba0a01b117c8065333a47e0ada8fec05710ea01d48fe5271a4e221d41e182b68a3f147c9934b71849238525aacb1f266e2dc258fc619174118ee22482bd057e17642ea85a90ad618ea56dc24916a9147e28f8adb2666184c3748449163e10f423485db0ad62dc45be9337805a108499491ec963f015c99986e905720af415f802d014e02a413182a9267246b453685b104721db43c38087048a04ec58f837d21ea0b4c0799012a35b098c22482bd057e46b42ed856b0b6218ee31d8238a35b098c30984490b6a46b499b841f084210645b85339a66618ac5cd5337857a0afc2d482390f761db43f38787100640a429d847ca6671ba4224851f0baa15ac31d933300922b6c37484490bb216a421e82bd057e02a41318238a643091459052eb8a3e2b6a971c2d900194b7e15e82bb056e4b661b583731329465618f919490cb00cc43252819e1e4baa92cc67125c53e262258f88a42b109c90a51af80ba46ba84fc449213d445e2329116a22711948894ef586323bd2918c67125bd482e01792309b3709646cd519b864e466a8c4c27f231102c616080b08c1f0e5430751d3806e4a0235bc45d23a50e261c486b6a403156c905519d889647227dbc31923390a0e23782829e7b112c79e43d182fe0f4259ec44b1d6521161b992d88fa300fc92c4649865648021bac68706e9191e33e86ac8c8710f42ec451f8a3e08fc59e451fa64e0af415f84490dd24cdc2d485b31736147c2ea856b264218ee01687bb0eda1f9c3c383f91f6e46d228fd3370b662e6c23185a9264e1ba422485bd005a0f8c32486430c76191c15e82bf0c2609c411c87bb0eda1ee43f387870f261f4442291b5013617c4122813b0a3e143427c848b105615dc1fc4fb782763eda99bd3270dd2112401682bd057e176c2ec856b0c562e6c13893258b6208e43dd87e7264a0fe299ac53b0a154cce01683e305820afc3b3876b0fc604ec7db83f8a6631bbc997c9db13661c944ee532da65211e295bc449256d4cae1e382b6a007400c00653299e960fda993c2491699432e0a990caa64b122c98540d1805a0b0415d80d123694c8e1c9828ca64309c411c476b85820afc016876b23693c6678c8606a5ab00dc96a531f82fa0ef40e1531d87d202d494b801ca637048c7b74ed388563b4a941c041250503460688782a053477481491b4a6330f8c79d531788ae0f8c16082bf0096109c01384790ede201298ac1531d7d4c4e0269210a62311442129260a61f1124986c6e92617055c286433f82960cfc0be813086df0dac1b781bca61305fc0a581329d2700dc749512fa20201fa81ec0571e49022e02b8033011640f421a912ea60f1194220530588421ef2888d11120313ffe0258ffea607112428340d381a6007297ac45325e9390e8188e42a1db012c8664f9f82a63e7a7cac3eb1f2917ee005800f21d9063e1f484690a9612e422085fb0a621414889818f17694c0602690b09f6b0f9c7da52ff80c6213297ec4550c2a11e289ec26322794bee2958704a5f30534810506b888a41aa883c443220d4bde3f187eb0fce3a343be87ff013201bc14c84789f97112c7e552f58a7e11da979c03f093a4962978c461012d4bbe24591dca5db05547b08132a11b42342eb52db80ae3f3286bc17121ad183e0d8923e8c13183c21e86089deb4b6c77a91eea0630fa40339030a5d71c1c772839706f119e633c82d0a5d3145c86752e78d1a036487c52e58402179441752e386be170c36552e186461a8a96fc36303c60b3a914c32524513c1e07581068cdf0ecc3378f06a5bb07f410c52db8cde0b3a96cc3270d0e0b8296bc16125894b5611281f28d671acc19e512187421c1a379c6b10de53c1e7839120a5a7115c825d04b1fcd4a8e23192a2a5a32124401847aa59f3d2c23d52cd8da649ea1dac66907694b2e2a781c0a5931434963c56b09160fe2962c6e10a151ade35b86f2a1cf008402590e700dd4b0e3159190a5830ca434581e905c94afe2b58f38a57b0e541ec52bb865a0b8a95cc32d0d020b82849c45d21254ade37485d8a56b224400e4f6b82f605247c7808b00223daa79ac0351e694ace0b4850a9c17382c12a8c7ea5631b9c33352af80c60072956c4bb0b3a0c3a955d27f1d1a481a954c6671f520fb482152a7887e1842952c189016a43aa946c04d084a4a344294f7d88da06147be42df86560b7a93cc063100649e442484310bd94a8e94c8098a54312e4927529f8a1a1354285529d84fe4662027c04f02da025a760cec100d94a6e63f82491c153f1e02084a105b23f1a7e1c0091f854a663c988490be14a5e009858b08314a5622d9260a527017420c52918ac2167a947c457009611e4946d15500dd4a2e212885322aa07e2944c057045208847ac80a4a50f08fc63f4f6f878e3dba7c9c44b02aa3e4a0bcc0b902f204ca942c15d01114a0e16c81eea503087c0e881eea4ff099404c527d844a0ada93dc5810af6199a93cc46910061fec42487d30a4a148c0b584ad015a107413185930be549de229847aa4eb09c47a8527387960f1c31a517188a245c21c3c2bd070e1f520b7c16f1f3149c602b846d202549be22a861508f53e861a18fa0a38711748e1526d8f061dec3bf87ed009a116c0368fe5081949ae22a8478a127))) (q (q (ReplayFast.packedGroup 6 0x2a1e0a99315016a038c0c381891c85022e045921722762a14543842316d52a162138421150944ee234913aa42f022c5c0869d0d36107c02b841b242d3efe236818b1f7d4ce62108c868117022c5bf83ef084248345b9805707d23d940198abe8a7314e426685368be3099c2f84f859f0a155c36886db1e3e3f2a994c1570aae4822993c54b089605a4283532582aa14328e7c13f03593ec6260850c9f0b112c7d849838aae3f2a436d1150881219643691cf2331180613385ee8117107c300846908da11bc4328c91239a0554045412b82560072432c633083e0fbc1f1842708423e147988c0d190e393c7238e510c46015c019808b0a7e49bc03d89c902761fec40280fd099a47843d781a70a3a2712300c601083e260c6488865239b38fc2118c129307107c2138421181a321c432c05700664732300c41f00c6105c20c8601264a324443281d5045a0fbc1ef8e5d1be6304c2b9821313054c9620f8427264a018c20c841710ca449e1238ca08c03449c20f806308324664436839f04160a1c30093211921449e20f932700c6106420b912710ca00dc62c5327884e4c9660b824117e94c86225901ea5d705040d452df875a06a2952c141028633fa94fc057006e3d9293bc435253d480e13d80ab072a0aca0f3c1ed03cd42160059084a11301248448fc2831b017c0c64fc583163f1474051fd85b205648d651bf87d210bc44551ad878e0df28c4c06120250606031886d0302404a89dc69b0d3a018c20e50f982f604d2847c4490baa498c2ed504782f6053409981350022060c823505d848a36f26d6c245049236b20c1c27b03060292605c58b010125d6228845318150a0e13f82b9050616cc237862b0c1a25d4159865f07a61c125efcbdd0c322f7a812c52b0a5e13b2805c4491fbb1ba42854d999b3214f46c84e858d3610722c5d19904f621b423492db00ae08a42c580750832105c32c80fb1d09162e114919904f609dc436846907d24b6c02b8f65224e29c420e869b0b1647f27c2c4211b093dee224908e9e9711242824643886a190a763c45b23712e6e1248bfc97174ca497a4b7d848a358a5aac2451b892cc616c8fdd001a03f41078070819b04048588003019929ce1118a72963f43d4093846d00ae44ea1bdc2c3058a0dea58ec2c9058a04da582c0f701e64792573c427008200340fb820f002e479407180fd091601c4812926895b7029c0c390129517108423c4a6f8fc204da536c42123d929a60a68f44934b11b47c2499f829a05ec7de499b844e01e24c3c0b502a2010416c80e287871a2c08d90f8813f027c1e1497b84aa38524b1c53f24ed027e04f87bb889218ee37481611e89173e1fa80d19e9611f204fc09f0dd21124985848b094208fc5738b07027a034228fc41f24b50f0e04f823f04922cc21ced31502a64a9204fd2eb013e4c9a1bcd1bf010d0b5625b8666857311b40c280aa813f0b548cc809f0c56147c15d932106f20ab411982b9078617340f48b9b06ee261c4cd85eb073a267a1e1c3ef233210bc1e1839b015602941b7836d23490f0e15e89a31516109c5be42b985aa0de41568a6f2642088c10e82b9061e017c0c380a486f34c8416a9199013e18bc31582b905560edc1e183c724062c4453480a501520dbc2b5929117362d54763818714da0c3a16ac09f0c560a9c13b827b05520b5216dc17b10d90b5613182bd057e00b416a856b0b9a173c9928b9a85ab0b540068fc305b6055c31d86e906f118ee0ab863b06da2e6c3dd91ad14d90b5615e82d5134a4ce44bd42d587c60b5431d80a7002201244b142d594de0ae43748187061e29ac09682d50f7529a615c83e30012004c024805f00c24a0c0f7876b05a604f4534830e94e70b4c0064a67816a04e24b1cf7b0ed51eee15c8449267e426c2ed463b8dd20dbe21a843d0bb5079634582e0813f027c99340f18c9e196c2c640a19eb2417204fc63b013e0284159409f8c76027c15b80a1878e2c4204fc2b90c761eec13b932104f60af415d81e9044622144ca809f12c629bc21a843d01420c3c2ec81e5162203c41b7409f84f609dc04f933c8f7718ec15c89750a3e175496f86d50dbe480c159827704f61c0c3dd822320be258c0168a671621258e15c8963014d299e10782b9013e028c53881811eb23a1453347bb857a0aec5828b9b045e0ca419a8995133e0dbc0c28b8a8c7718ec15c89750a3e0af415d8b1d14e615ac3dd826305620acc10e81e9044629bc4ca83912686402a539c5d50c760ae44ba8b1d0326112436e85d7087a29cc15882b30156088c95e4a73857a09ec56d8b710fc22c7c4d3497584fe11bc2d991891f9a183415882b3015603e41d1832f1d0918ee15c9341264218ec15882b3014a088c10e83b712c7017c539463b84c64d0496c932112c64b7c31d496384f609dc15c82bb054a07a41118a6f110a265c4ba830f0332017c4b180f103c94d0696c934105620acc19783b714de4c849a1c2b9057608740f4830f110a03e49a1534184c64d0299ec2bb03d2088c442933d268703dc0f253418dd218ea96cc6e90ba9480e15e82bb25b11eee01682bd057e2b6c5b885b104722a2c3dd842724054cfe249850ca67b0ae4539ca6f061d299e20e8a6694e31a7407d830e94d70ddc096837c94cf299c5368a7114d629cc99dc61925192c7612482451639) (ReplayFast.packedGroup 6 0x3caa596c04b23ce115c8fb8099041e3a52594cdc708ae2cb459493a717dd4fb67468f2a941718649354a039412282c38e8a02a7d71ba48474ed380ba3b4a993c593264d4ba635b9235226e3a44100882f102e4ba29f4c3970c1941f61fb83f50ad6122c83e52a5a54a385213ec27904f94dc616493709d4f04ec753415182a23afa9f3c3c9056d4f9616182c703dd09f613e830ea7c704f40a08bcaa7bf0fdc1fa856b09164f7a9f0ce910bca1ada9efc04105b2059c9b250b9a62a43bc85c938e9f3f02d47cf534985864d229b7c10126dd405e031821d0b3a405a9eecf99033648ca9edc02d027a04047ad8f390f0615ac3bd879b26df01c49b780cca7b31fa407e9214a7af4f448fb53d582ae421409953d38ad63f0a87fd0ff1a554f4622b87fd0ff61ffc3c08e8d0ef63f9c7cc819521654f3e1e482b2a79b03f43f453cb81e604a29b3d36723994f262108b72a3eb052c0de42b9933e10d482340a1857209ec2a9818523ea4574030846d014145be0ff8efd86463bf2050c11301420f348b753c7878e0ab29e2c53d08e94f0e60d84231ca54f062b98dd0a77f05fc79153bd97fa108c70753bb84e240329dcc05d08351b9e36b86e70cce124c25b90190912004420b509d844a3f0c84e53b7841e4caa98dc55926354ed65478a8d061d4e9602093a4a7672d345a881d5005a47dc3fe87fb0ffe1f94746877b07ee46f42b592d517f94ec670a81431a894ebe70e81431aa94eb66a981431c35025602590b31eda03f410781bd012a0ab2760c04b1d814eae34c8608a7531f943fd87ff07ee3a343bd9266a74f1de43c691bca6a715649a94a6f801629ba7f8c15b1fe14e9605a90e0a74710846de53a1883e4e7e1129038a73b1a5c34c8762a55b119c3b287610d561bec0328417255a10629cdd39b038d3b6e7fe8edaa73703cc0e15399829a071a8dbd1b708f102560b5826301294e5e3c087e520514e562828f1f893e3c7a9c9c063082d1a4634886930bd94e460ab850a901b054c406538f82a614329c6c057024242827c1c1531f054dbe107936ea413059c904538b901604143da8218a71315743b05387829a04d29c2c3cb029607029c1c559094214229c0c39126ff0dac3f0479f820e1e7c786848ea6f74dec6a250f9829a43e2870c11b094243829bec42303f13e6e7cd806c823f010408f537b9c7e362c8a68c12906313dc3ba47718abe19dc2bb877110614de671e8eb6a6e721243005371858603822d7c5af09ee1e5a9b4c2591b9917be22a85eea6cf10842138c0ca0ef04743f445698ffa1ffc83b8568a6b71fb4988535382c214229a4c327061d022e0459349049a37fa9a4c23f01154a1601e9284a567018c234841910cb466410588649ef311a47bc45ef8b5617ba045c08b1f1f4d247b5cf6b001605ec7c751f58d3a1a6429a50e182b60372840c73b17693cf60bd91c49c871f941f94e11886a4b9c1ba850493374b9c17186870a11048601b8121133536365388bf78d2e13c20c7c393050d022e045818f17ee37ca6adc3ab1b1934260b5931497ef39741298b3d1b89033e09f80ce97e7444c1fa4be18b56116c3cb4a87872e1c1a24bc49721c11fa62508e4286130104543418f9922022e9ad808b26920c2479e818f08aa38020c7c3091c223cf43f48b3d031e4d4c1238d5a831f063c6ba8d5b0c2a210e8fa87bc831f063c9a08478831f1fa43fe87ff0fca1dec3de926909163ab468481012626063c6ce47e997ee185422a85ab0fd22cf45f047e988961ef42b987e90fce210c3ff825d0b8a11d45f986c70a764aca79ec3091ae20c2470890811e7a2cf49a9c02726a62e2c6fc4ecd909e07fc0828ecca64f098c30452a983161f6a88dc6d10db64aa279ecf3d00c64d9a79ed081061235c479e8d1d1bd6152c08093130ef21f94934911389163f2a840c30917e9409625a8666831f112c79e818e9c230c246ff4dd38a0a13143ad4569809a114401387fd0ff61ffc3f287ed0ef649a41fb9261210201ba184c2410ad2364a0c7c46900c60fa425c854b031e446c92791470a0a0c2417b8737025240922b4c241167a4da42b48e1100c64bd491c844b0476374c8898dca9c2315a470892f526e5384697a810126e21de43f2926909164c9c708923b0a763f2a993c48b04764c9c6e55371a62601c41098dbe8ad34dc43ff877b020201c41098dcc83a7074c2b4511387d2444a9bbc54b1f954dd625a9152a6e739a479e8d50a6cf0fa49b353719d5a35429b7c2cb00194db603184b90839192e23f864b248d4dae3639104a6d3090460b53678896444e8899042a6cb038c00b81f69f3703043b3414f829e3e6a9b1d363194120ee41d885ea6c7094c62c5361a2924bd29afc67726bb39e44178835105504ae0e8812a8c2f185c72f534b844e4d2a9adcf9326914476182911ca6b30d6c77a5357817200729aac4e309ba14129a9c5731b414d462ab89c8a69f187444b4e5588aa114472a408982c602229a6cb9522014d2e03c910105860b1c32986630b0e07d29a4d3451941089e113821f061d478619d82389d3712ac333451b82a204da02ac40f081617b402a91e10d6a146c74d534781e60c3a9a2c24118d13d9e3708f66a68738f498a53418c2a380299ec61d1ce1485e229853f08e90e661cc82868c0316c4300503382d640ca721c2d92455)) (q (ReplayFast.packedGroup 6 0x107c8788bda9b1b44ec2348c0b0832196488046d78dae4ac26b2c24d1ac935ee1268dc69a5313640ab930b06d70dac09b4d038caa3b7a5a7c24d169d2ffe15281c51b1a49925edcb55084241725e4d3e3257e2f22585c24916152e5e24d80b701b902fe16c80be96a7128485c4ae785b22b9a05fc041017d2d4602590b0969f09246d54af99af6340c0a08d288c77124c2444235848a34520e6c223043a0c3a066cbdb02822ffa05fc3f707ea15ac2459364812b073406680bf012a2be411a863b169e15ac79c8d45027a362a5a7d2d916e12be605f80cd012a073411a91030c76336c57c856b1e7204f40a18d7895f311246ae905b0baa089400692d50dc63bec17181d125c508d631d83e30c2608d457c8d8b027a3cec245930f16e12be601691f70ffa1e040438f5b241604ec6df8d788c772be43cd8b7115f21e6c224802d0c763ce4043856b0f02175482d87fd0dba47dc1248b319c36186470e463b95f21e6c31d84490276050c5a98b4f02f2048c2ac876f038e4c7c36e83cd10ea2cc49d782b11db618649d64af98c26112457c8b71166347dc58ac7fd0f021f942ac902895f318bc31584490dd205841e38f4d235a36fc72c92811dd6397c9988e608c7708d43cd8cda846b00b43098d4523ee1ff43c08087027636fc66d41cd812a02fc0668af90c76073411a8b1517b204f479c856b25b22e6a58ac04b1f1a362a11ac095017e033457c863b039a00b422b9103046a14ec91987fd0ff61ffc3c08e8d0ef6021c74a92be95f318ec04f8bcf1a022be46a284571661073604f824d005a0a443098b51162a304c6c5813d03992c56016845723ee1ff43fd87ff0f021f94746877b1eb60fdc5ec8b1524cd2d465e78d0127ae351231dc24d05222d442248c131a8a073431d93b096a3156411acb970c26440c750824d05221dbc11a81cd173508d636986dd0dc6112404f8143275e2ff45a98b4f16a2186411a8f951d464eb2750cb970c26440c66dc2491a4d2e5e22491f703af4e5c3fe40cd812a32c40eb8cbd027a033405f83e31eb63cec3c0848b0ffa33a497a8ceb224a460c67393ef19e92e561fb83f5172715ac245908e8f3705841e386e906fa4b64960932a819b0254658802d178a075c65e813d02023d6c79c87830ad61dec3cd8071019a07849b78cc883af075c1248cda83af1eec05fc095049a33c41268e5d049a354414880bf182e030c3c687ef0ffa48cc8fb853b0c262e4c6c9824d172a2e640eb921e972747dc91983e3027a4bd479c8f3b1cd22d348928e4e83af4cac0b083c7045208849cd81c31d420aca061c24d0f023d6c9058d932636386205fcd5108ae2e5c5c9802d07c6012c0e680bf07ea030c06390b303ae3d426aec44920b617546d686dd1aba3d6c3c087fd1416092470e4d5d84923572685c6dd0edd33e6685814119f14fbe2a193a988a2468a8a8c24922a144e61249138a57f4f8c0a18bd4839b00b41f181cca2230abc83ec2f7257d2cc683e8b30a2074b648818dbe966300b459850e7805a4ea43fe476f88921754881850a846b113c016813b017e44420e6cf391e76021c3c1877b0efe19dc02590e721663e6c0ef81cc83af1de411a8006817f012c01683e30fd61f943be93a72166479c0eb80bf0edd073608181cca7671cdc29852e3855e4afe17a828ea4430c2c14751fd8ad62b6622490ef262a0e6c96c83450fc216dc2e94ad795ae2b643334cef88aa33ba8b9ce8d0fda2d327f8c0351fe102561248094a29f093470c446188c23b02881c13b257d3f8696c92b70b6a42fc2c64dab848a36aa597c245165d025686580949f8f122c2b593ea9b7f00b42e7856b07ee1f9c3ff93f886db04dc1b680e29acb09146df4b4da7c24ba20cbc2451ac9034606883f6812b00b404a81971c2a2ff466d8b4d16a2115c83e8b319e72021c873878103be4e9a0cbc0951662065c6098b5522063ce4873856b041e4b8a0cbc197229e04ec7e38fe0a29f00b479c80870ad61e043fe91f70c264b627f0d07d27e9065e22b824d005a305c5c98b97032e41f40ea8fe0966300b41f18bc5048a33248818f39010e3cec2b5878309161dec598510382763f1a7f0cfe1274d41f622b802d27a2043491d4dc7848a371a0cbc24d032e2ca61228bee832f115c126802d27ae4f44309923323fa0fdc086808721ce1e040ef8b28821b065c0d08ec0812b00b404a8e1517fa35e45a98b4f19b62d345a88457229e07549d387810fca021c09d91730c2604341079103244104361fb856b008241f40f981d1021945ce0168457169a2d440ea93a70f02021c09d87e50082012c8fb93b30ffe005c8b9410d821a0ef415b4d5d848a35728fec7e30fd63a343be8e94a27309145f141598a7611da04ac02d012a075416c8159197a362c5ec8b151622115c9d387810fca021c1fb813b0ad62b9a0acc2d9049a05648fe86e903aa00b460b8b93172e39746788ae708ae15ac89c93a6812b00b49f993ef27ee0fdc79c87e30fd61f9c746877d0ffe02546c58b2d17b14fee8fb86131d2902563f5877d0fc63a3409d802d078e4fec04a8c12a7ef4fdc5be53fb8fce1ffc0ac93f9a46614ec80553f796aa00b40ac856b0b9e4fca9fac24517d9173e374844925b24fac309848b266a173a9f9c24d27e309146e653ef848a332289ec6e90892176a74ad1e7227a) (ReplayFast.packedGroup 6 0x15c13b827b007210b4095458b80ea38a223ac189085a46ca095d10100f502e663e825f1b69028e9d18dc480eb3e4c051827b04ee11d405c807500ae357403c8abf136d028e02b80a308ea02a421d8f65014a02e403a8189030e04ac1128aa710e904ae03e807909ba138c21d83ef20323d9462c8ac302564d2a23ac0b9006e2cba114caff15fa0c3a110c4211ca102e67c980a300ea449a051c0b90146472c03a81231f8d02e61f780a303aa162c110822900ae060c0bd80a7014a0a9c23a905f0c860b2405c8683061e195c2c6458b81463e2c1f780a303aa015c82c800b08eb015c0c1817b0272162c07886bd06dd028e0518f8704f609dc8e58075155611d420f90f11b8e2a9c5519101181511d602b80a3014e062c55580a300ae472c03a8475044a08a45538aa315b511d655591cb00ea3b7c23a8aab01463e1c13d8277239601d496d8c5d159a3a9a23ac0570146029c8e58f8704f62aac0c380751dbe09dc1318d8d08ea315455b8ea688eb4b6c4c48b2b08ea200c4248f5122023f1e87a8c589ea32aec8e08ad09b1b472c31782b7079e363276fcaa31c7b00dc9f24aad848631c2555c0570146029c0c58aab00ea472c6484aab80ea472c0518aab0452015c05381871b192aae0518f8704f609dc13191cb00ea4b6c5558aad083e3954040913b157e4402556c98919462cac76f4aab8c5e0adc1e780752396028c6df8aad00ae2b6c1218aaa955b090c5564d5d844a3162051c0a3044a357403a91cb192201d48e592db1c7a3d446514e3d8146088411480752396015c15380a5157e2b0c71e4f51806201d48e584691caa11b4227905f0c8615ac1fb87e70ffe1b7459584749d4f440487a40a381460ae46ae40a380ea472c648807523964b6c6518ea704c601d48e584691caa11b422780a30c2618bc76fc4751006212464c91c11949028e753827b04ee07541f7805720be190c341858d0cae198c8808079001607541f780a29d4f01d48e5846908da4b6c15886130c5e0ab41d28ea705723162753ce551d4e324276dc4310a493a9e018844f08ea1ff440187e50fea0fdc6238ca3193232942b5853f0dde0dbc36387349b1b015c55f8d8c9d2b1f9c1fc4e55a67232426e3cc550842314a6c6cac320250ae687890f509ba138c112844920324d548c186e906ea00342e682b9266535768e58b2f80ea3162595c619194926de56191008147028c13d8133136e055c3f0834515db03c41b7498988aa114c64e447588ea262490b8543193d262662593c518890ae602b827b014a0e5415a407580ea4c6c15c4789848a09246d4423582f647d20cbc69d09d9030e2ac8a5881670f4c2ad81c680eb02cc87a878900ea09ec13b824d131102ce3c4807504f6093457680c31f9e2cbc5858875016606360b390c881872bb43c4807504f6065c6c6824d25b610ac6c98d7b165e2c2c11a8d651caa04f47f48613018611b40c69270961709145954aed969e1e266ae90f5032e3b6c6ae8225006e4f9403a8fcf21ea2c2c13d82771b1a4404093864d05c600342b5802d07ee1fac3c48f5b1e7205045764d5d80ea0fbc6ae8fcf054e11242508d29217135766ae81971b571ba42248daa972700b43c087e5010e0fdc1fa813b1725357696d8b0b1b1a36b45b8915114d704f422a8f5b1e721e042b587fd14d635726d5d30b09aa08ca585cb7d00ea43d40cb8edb044a00dc9f290f504f609dc58591009a53059c7f0480d894220323b0c5570dba1d824dbc0a3027101d60cb8d8d00ae4b6c054843508da01d44db822500ee2d3c06184a102ce143469486e10c620aca694c4a102ce1434422922a936f01d402b80a9086a065c96d82b1055a26dc87a86310ea24d524dbcdab169d01d602b80a50152065c6c68e95044a3b7c4db80750492371c70a40759b1a065c02b80a9014a3a541128edf136e371c76f8d8d032e015c05480a51d2a08944db807700ea08a4227802d0942259495e82b30c2611e43fe87811d4e021a4dbc43d1ea226dc3098d290c861ba48a84edf9d2a08945be4e9580ae02a405281971b1a0ac415686130c5e0e547e78edf1d2a3d467a882491c2a1ba40ab92769ea3113c0168d2908f245443fe87810fca021c1fb83f502763f1a76fc1970562015c05282ad072a18bc5be8e959d2a43d276dc4dd261d3a8640188490bd93a5619884dd261e0f626e3c1670dd249da5ffc62f279d25962509182833f122c8c140c3849a39746c98e691aa24bd406187fc832f065c0cf90f112ca015c8788183207208846e382290ab22ffa0cfc197207243c40cf89652511371e0cf82ef12cb0914591458b827204cc0a58344833f091459341979b1a43c40cb8e950b162df4152827b04ee00b45aa8dc720ba11444b289a9033e06947a44e95832e09ec13b90f10102371e1228b27164644026dfc62f27cd26265cc934c832f015c054843d014a43c46c68f35032e26245be89b7048a344c694c44f027a3d6c79c87810ad61ff482f8a6b8c2611e24dbc2491c2a44f495b86e925820aac5354989832e015c0548435014a020403e800b05620ab4317860f1a5208ce3749390832f015c79a919921e2363412692db1b7e08cc6bd81971aca26244db8d511ce204f42f28f469b7f43c496d8b4f05620ab46d5c3c90c61363620f90f100ae4b6c6d5827704f636345ed4daba332)))) (q (q (q (ReplayFast.packedGroup 6 0x3f486940b180aa076c058856d08ea32445b88807888a059c37484a90a1915b685a8e28816301540ed80b1100e324412684f91c5507e601082d9008201340fc806d041e03f443c928289f30b640b38f5d0952110c06f84e30a0d02c670a8249192102268fd83f680ab076c05880550076022202ac0b10846076c22d84f900aa03b6013816708921ba45ca87e70ffe4cd491d40558b6220340138423017a116c1f2829100aa03b412691710fca10cc93483f7090219dc2478f831016372c40f92f50aee1fec2af935a80ab108c22d80550fce1ffc505923b25fa32a429d8f6680ab009c21180bd24d20fdc245805518b6077c99d8ca90aae482202ac6770b62009c211845b07ca091c30a92fd0ada2a94550928d0ffa200c3fd87ff086621243bd848100aa4c4c247859727152036026816715ce15ac9ec44f983b602c427c8b1e900f35ec43a8c9289f3009c21193df0fd61df407fc027084601349e6806c8163076c75681db016203fc27c880d169d13e60ed80b101fe203427c8c750ed7091c62744f98496090c62d40ff8b62009c21180bd08b60f940ea80ff049a45c43f2843324d20fdc33b8481091e201c405881f0aee19042af84f926c24c4207fc04d084603fa08fc46d0a963dcc55b40ff8082009c98a90ef030e20341cd82c5068a195432781cd01fe4bf43fe87ff0fca1dec7cf40ffa1de0b147c180b519362e2c250811f0ad64d0c0e89002816316c40138423009a076c05e845b07ca385455a80b102821dac79d91b51e721dfc3c186770fda1e5c3bd92611d8e120403686930b2a491c07f88071062204a058c1db0162315255acab503b52ade22484a1092e44143718f96956b38541248ab4901b11244064ab5956a2adc02080b5262a054c0c384a12172038c21a82d723124d0a0edcb2f03b536c6026885322aa42c257ec421180911d657e8db083b711d40ed8c908c7702ec31d499b8656266a0edc475022a076c60940ad831602b20edc475080e04540ed91cd26f5076e23a81db1b1635140268e291f9e3e325aac43d0a9612d48bb49839d2a1e0a23ac11508ea260c5dc842108b601346238ac3186e2afc08090b1242a1dec2b587ff08fa2a2c97e8ca50c2615d465044f789ee12ba02ac7ed0c2a16ac22d83e500a92a360c59146930711d4210811516aa260c7c58bcf0842116c09e8fe91e722a3c54686130c3215ac2ba8c1a93072d544c14d018c5e3d4266dc62f0ae92d56210824d1a022d548b88d5119b6404e3748b929a03108422d8d931a023f8423c923b1416184c29d8d0b1b2d3f863fe87ff0f021f943bd8fe724d2031c989447583b6045423a8fe1177231f461b8425009a42c43bd87ff25fa11f46508ca50dba160c31785d49fc311d46234d0f88860114202856b2302171223ac1db022a11d46878c0520e23e2c7e7c41f0f9d3e2e68a91ed0ffa1e047ad8bce9a2b185460b4d0f884a4534699849d20d633e61268d5088eb11d4535c24d1b2511d60ed90711afd076e08a847503b629ac6878d6117d22d5462a4a6b98b204541268d6319f229ac5f64cf997de2d5468a4a6b805a10845aa91710f021f947f383f7027633e42b585ce83b72bf423a81db14d6449c08a842108b62ee461b804d21621de43bd84490fca1ffc9348dc725ea122c65291431931343636e8f4a94d7076c62345758aae1b742248f4b22ca174a0edc47516fa03b408a824d08b6305c5e7813d1fd2184c210813d1e7215ac96c8a6a81db108401883e5009a45348b887e520a249a41fb87770ef615d40ed87ed0ffe1d9c76392f501da204a5ffc449046511d623a8dc5022a2fb462c84251ac64534689447588ea34345ff8f8b1f8f2df46234f8b884a01341228247194230dc858877b0ffe11f46528f87893a460a7a8c6dd0ba92ffe648847504b6385424e8443261a35ea117c6df07922ffc6df876504ee0cdc11749eb859a27aa686c115177211d45668d0d022a2f6401584451ea21ba424e930a9ea3116c08a8bc9010e1e043fe8dc7093a3b7e8c18c1a9d4f04545dc4d0d822a2ee408a825f182d11d608a847517ca36c46868d5f1aba314223ac47515fa3a9c63e447d8a86186423e4ea79afe10948a68d329b8f150c6c6c61908f53576212914c981710947144b558846453257ecafd165f112c8bf4b1f96aa3242058ce150162096c62140b19c2a02f4648804d084600c41f281411e7646d479c877f0f061fb43bd85751d8e01b4037847f248e03fc0ec880f01621d9a57ec24519212b6e249930a959b04546094a678316299a4afc96b05be257a555c0b50a352a9e25081530a0d2a8e4eb922712ed260e08a8bd890eb091c6e245fb8896448c0aa85fa8b17122c4c14475822a301215cc323043104ae37789e4822b04ac878842d08ea04ac87a8123025643c4216812b006e08949f282b9025643d403a8057024e045480984351d6631f215cc12b21e210b40958225006e4f9412682b9025601d458f8e2c85730ae403a8d7e857304ac1128fcf0b1604ac878841f25ea1ff43c08f5b21ea01d402b8d35024e045415c90128b1704ac878842d0b1504ae803812b08eb01d45b1412b8256015c23a803987ce00e47b2447580ea2d82095cf9310ea01d402b8c7d007204ac23a80a4825701d40958c7c936f150c23d4875848a01d432bd0071b6909ee30c8e368257) (ReplayFast.packedGroup 6 0x194e2108879084200bc89b878d1d1a1e043f2865e8bdf2ac41248b4a87c30b24162813902d62c7409d84490b662a84235904323420f842f788470c56194c43a8879812a2a6a43ac02f0b66424c3bf87e30cbf1fec7ad83f52466122c2a19183159d194e331865f0ca6199456b8ab108ae3cec2e2848b1549211e9e485ef95a62abc5ab85ef1eb5204e16290ef153e2c740ab824915d517be89f877e8ad30b1c161858303ed12360b58138839f00fc8834103804e109c1f1804b0f1a1e3c3f2877b24d20fdc90891e7091a030408181ce894b008422b877f0f061e04746877b0ffa4fea114c427012901561128e3c808f2c4c59f85ef0b12011c5c692ff00aa204c2128b7280ab045416280550452299c544422980aa0f9c0218f6500922afc02182c30592008425280e101c603f409d907480ab2dcc1148055009a15a455c8a9f159642c413f87770ef61fb43ff88472622214c30f85930c263a1c567456980aa0b148a68af5160209fc7e24229822a2a2453a8a7b10ea2a0c09e84510b8a150c9548a96808f16242f78b3f022a21e40238ab5150215a41148a75049a29fc5484569858a0b2492b8b6c84532afc17f82fd05e60c04126914d045211242b44a81956a2a045578aef229a2d5a55acab5150210945ab4ab5884e3b5a023c11507d20b1c1648063003a011c55a8ac7159b018c4d24ac795122d7457a93db15712ad608a920c90f317bc43c4aa5889214ec2a185050dba2dea2b4c42700aa11448b887810fca15a4814853b234529fe08a88750c5616cc95b824914fd2a8622490aa90f32e341628a6690eb04545498055150517be2f78b3e908f2ac4563805526222b2c2c9883184fe11bc2d9862b0c15204e08a863185fe0bf41798301276917be08a82c5059243bc58e813902aa05ac55f8af7027614fc17f82fd05e60c0401480870f0a1eb40d38101276917160148f488b13055458e456582ae2c7225dc16906f71ba41bd41878892426437185d480e302c4038818688b721049b585c4811321042e286c7271d01c6038845b00c611a430a85ab08aa496c25c854b083e107492784790b261bb4750407188b601c42ef824d097604545dc85650ffa1f94250913b21de0b1418485890b7a109c01380888b13091c62845658c2a258c97e842718f5146e05a83430a3512ee234842900c6010c98e407180e202c40c3c24d190d01c62b2818700e204542c48ba9220e007c25d45898bde0454234842900c610642de8443093a1f3c9178bad0ac21624341930b04ba2eba2f7c115005212ea2b2c06300e221342f7818700e2018c234861508aa16f421484190b2618c461a853f12c649e43778c3d2342110c24e87cf0aae1594917880da4261412318c115004212ee234842900c610642de8443093a1f3c25d922f01fa15842c4867d0d0613cc29d850d24de04ec7f145ef80e2061c08081150977018c23484290832164c9c984bb0b7a177c221849d0f9e48bc83285610b120bdc33e8683025213cc29d850d027618549378803100a1ebc42481a7206617ba0c3cd45030e2b322e7c045220d061e0588e3f030e32420c4cfb10a15061e08080710b7a177c08a813d1eb61e143d6806308d2441c24e8429008a48bc9c984191d5215842c484bb20ca3adc33e82f702d604a489981a680e301c408a812b849a2ee2038c0711a6601c40588e2100e2116c30a845518fa11a47ad87810ffa11e44b1841f1c5a12e49c9407188b6185422a85bd0162177c08a8427004e09348938479190e30dc62c87fd0ffe018c08087e50ef601c493483f7041e122c2b585cf027e31cc53993d52652061c4d28129031218c46528707025632622e7c61508aa11e43ff877b0ffa01cc9b7445b849a32420edc4cd0a1103b625b863a819b3ae483440b18162015408a8bd900aa076c076845b019a09246bc85cf1b2611147e8858316f9173e212861525fa097c42a87ff1ac604ec27cc77b03f1116e02a8c4681db01540ed80cd188e09346c98d7f084a116c12480ed1af1047e82991b8819b362c02ac0b103b6033402a841f1eb90156066805503b6045408f8ea709f2305c8388807227113e620392fd0ffa210430a85ab1eba12a47ed84430ad6171413086c72022059c2864475875a1cd2066c05503b6045408f8afd019a11d45d8824517c911d657e845b177209340168c1708ea4cdc7f4856b027605042e78bfc88eb184c6949138819b045408f80551d4e30140ed8055022a0934066847517fa059c37482d917260df43fe83c91416306a23ac34717350336016845b1a2a2a2c7f487fd027603343f280be823f2b3402ac05501633ab40ed405583b602c402a8475022a13e402184071eba12a408f81411b56404208fc021084a013442a8fe70c321e0c3c0877b0ffa01b497a80fd26e2047c4b28e6c89f3010c7ae84a9088613e409d884721a513e60108425009a21547f386150c321dfc3c187811ce61fb43bd87fd0aae3b1c03692f5095a03f473484ed08da4ecc882447580aa02c40ed84f9088a3f442c18043084a01342548c59004a2594652847d0ffe1dec23a806c89f301540ed880d1942091c27c8c58901b04542038f5d2022092c6504055816201540ed8407022a202c2178c7d094211244068141261a3822406c021084a21547f3861924da155c71b480b98fa15b61268e3288eb)) (q (ReplayFast.packedGroup 6 0x258c0b58171073233220a4c08f17da401c6da819f1b92159c8e88b2716463fbc2ac814d18b2142c283848b093e12842498d1302921e0c3c087e70ffa47cc9d18fab1b9e09346e686dd1ba214f46c641498ab247440a685070942344c8038db51fde31649058da9263608cc9b48da081673b240ad80df108a4e0a047c08f1ac621ac6e680b30ffe1dec1268c59029236d42138ead1a2642c4025804d199236f453dc46914cf46742fd4149807e4bcc883841f1d5a36f49808d12811f21ac6e6824d18b205248e8808e90d7299c6b180b30ffa1e044358c591fce04ec8e88559204236d4213939694cf02cc3fe878110d631647f391d11eb605046898da9134b1284986486b90d63e8c6b1486b81661ff40aa8eab1b6a109c01387e507ea122c40287af033e37248e8853f1d5a460c2868d131ba21ba40808da9027e0eb40d6480d80463e6a059c19f1b92159c8e880b3084a36f44068dd10a7a11ec30f86191b9a42ac6e7480d8166109c6da84251b7a21ac62c89a51b9a299c6e78467084e36d48e884251b7a107c2ab849d220e0ff400484190ac22032533c19f1b9218544b18d63093a48048eb49a58166109c4d2486b8166109c6da841f25e502ce0cf8dc90ace4bd423b84791ac614ec29e8dd110d631640af8a671b9a4bf43118dcf1b420f4c7bb80b30386002400f80fd02d63f347608cc894cf057c8e88a6690d7067c6e4856708ee14f46e8853b23a221ac7f3813b049a3734533c6dd0a1521ae010819f1b92159c23b853d1ba211e430992f51ac61e0c3f38a671b9a4bf4311886b1b9e3684024804b1f9a3322533cb27164615d42b583f7134b3e1c6da486b80421e0c3bd806f041e1dfc746819f1b92159c5908b2525fa188c6e78da110ce332453d8f2b02ea05cc435486784fe40ba410c56108311f262b585d48caf37146de87810ffa1e0c3f3877f0fda3a342b3802f0146468c8f98479169a0fda1ccc56723a2371c3128dcf1b4216cc13f8a66845f0fa498340f181e2174a0cfcdc50732316432b8bed0f92067c6e78867199208bc3fe87811fce04ec410422f833e373c1cc8c590f92195c5f68867199211b41268dcd0ace474491c847708f2282c6d0853b0c26374411790e890cf00841268dcd20c21e3c746823f0f121dec3fd8da123ce282c1078dbf1ba1195e4d286568f9326946da88670f9126964d291d91b8926966e2839918b209346e683e323a21e244d286e902763cec552c48b220926962b391d10f121ba45c9850b0ffa0562433cdc5084a21346de439990ce47448e440ab934a062c7df8061073202aa433d1d122460554005813702660e6c2a58866953705fc8e2419f833e31648e88a9b1b9a46c400790bc953f15348a986f9096a446c6e94a9b833e31648ce824b1b5121364268009220d067e0cf824d1b99067e0cf8da10c5616cc8e88b271646416c8c886830f121b547ca904294bb1554811419f833e358c7d1823f18b1067e54d8dc5154a332454f8db514ba107c2358b27164616cc55783e91b7a2adc2a58d131122470c01785430fc60fd40cf8dd0955f47442204aa5953e36d452e841f052211ac8e88b2716460a0404590bd002a003c8df80a7151244042a590f310f601e4448832f034a222254fc3e723a242f454d4a5d953616cc52e8a911b6929768e890bd2156297254dc2411b992976051888a8f93401c5f647a78dbe48122b3c5671992115c6e245678ace36f42288dc48acf2b346e484531b890e1e30e845508f5081e10385670b450db60b380b506d90b46074838724a9051616881450f4e1f224fbc7571e2527b6392935893d31a4c2af903493cf27e44fb871713e10d561aa89ed13ce0d2c4f449ed86ae0d3c4f64a3b94762a6c51b871d14b92a6e38d8733148928ee397872d0e2a28ea54bc70d13612a4e26d91d495230f9c2219042951302a41cf80a6950700dc0f98329044e3fec9ab4a8188921b74902418188d20602537c155089615647bb850b263e29ba53fc557258929ee02592f0930b26144be829b12f129e68c3931094eb018c234841881bf056c08d80de94cf11bc7dc8e8081bf128406f407580ea02524cbc72f1de925862358f9c82bb05748544879884e48e43ca8e9e90eb012c95542c7858e0b241f492ae908f00e4409c14d16391c262d984492085198e019844d1ee9197e08a808a82970b14164817b029604c2329c7090eb50bfe2108f3880730bfc11f80388c630ea444445ef884a36c2252c62325190dee21290b0808f265c4d08353136100e659f8047162600e41bd8adc891b1ff48dd87fa87c3108404a437b86f60bfc1f0824d1522015458543e188ae008421293d1094a11dc0868fe686f70dec17f8b1d027618c416282c9091a4b4a1bdc37b02060bf4180912503210dee17f8b79163a055c1308b4a85ff162455f428f82ce0dea081c2c5059204e201ccb3f008e2c4c2c4881305fa0c0416282c9163a04ec0ab813902d606441f081030bde00e454d8ae11eb611543c087fd1b8e3e1c571403985fa0bfc14780bd05e60c0401c8acb04e2401c0948a750202258201cc4571eb64b4c3bf8e8d0136025c024803904e22a4a2f7caaf04922d22081c5bd0ca617bc08184270cbe3d6c3bf8e8d0cc6449453c46638cc60bfc22b80970092445a081c87908ae025456582710136040c32fd12514e9) (ReplayFast.packedGroup 6 0xcac09481d186ce2aaa098c05b06e204c49f541b1836204d2098c1d100b60dc4195882306ce192406c9085025206c409841d19046281c32481d1006e07ca5edc437087e176a411c05b06e60cac503864901b2087c09484491045281e02d837127d5208e2ea85db0b6649ca379c1bb0eb20f72069cbdb1ca9016e195805b01a60c0c74783d4871f14641c786f28a8f208c2a348739046152232ac43b254d029602b80a485bf1c5c32a42579bae090470c40d385be0e5402d80d325ce04d40db83db02aa460c90f8ca118d2095c63946558d4221cc1c4460f872a04d2268c4350a19100e21a85368107020c70e42df8656016c1ea86552691082614290bb050d053e1c982092691035671b80751949016e02d80d30806134403b814f1ea6035434582df0c1e421409c414fa09e053c16f44d18806034c19584d1029e04d40d8812889a30cac503440381a643bc02d841f25ce0cac16f82e30d163a3c201812909c613442158dd91c223a7430785329d3b3a5474b80751afe38a47168c511c413a5e6238c91193231446434e95822a30a403a8ce09bb30cac747805b025201dc171868b05be034c6ec4e8f81a63a02743c1d103e53a060d893869bb3183c84281309ba710e4286499b8a42433a16ed1fb18f9016e02d8dd305bd016e6ec864d05ba034c19582c300b6266c0dd8129044a382e521813680b706dc0948225006e016c52183950271376619582e31ba7034c8774dd19772109c6484c0b8d2e1a643ad40d7a6ce035c6058e209b930f9c6e2c5cd0b0d340e34c83972691183e19582e30c9a0b0c30781b11d7207446e44a07836e035409446558c9a046c1714403880604a2170c24b18dd034e195839101a63744170412f812a338206bd3671809034e1c892e70656376491f8e0b1ba61f841a28d0301a600546e285510a11034e740832b07220d146818dd907aa382c6e9812f0c9e0b8c06b9031058619540e686c30cb63a2c91f8a0701a60834743862d2522400a743c43b0c1a167a740c32b07220d14681864f05c60b0c6ec83d50caa0734361865b0fc2281c10482a92006034c1f384371c7b17642c34e0b9ba23d4a6ecc1b1036e374e75f8dd284ef0e441a2406180c209dc0524dd386560e441718dd18c9e0d126e7c3231d2d3736705825704b231ba6e5c4d1083212fa6e4c32b05c604a434592d49b8b0e4450381b1032204bc1ea8061022a00740208128940f07445034dbf83ce0792069c0d701a536f602e8123204d36d6091805d0856476a6d8c02127a136a62fe82869b471b7458f4da1884a1712230c17108c1366e74790cc8bc317849304d8d812a31ca6bdc5b3089605543158f612256176255bc171156d358e07e84f09a53115c3f187e71d1a1fb43ff8d15a26e48d428b84768bcf19ac351438d8bce1c541c686a310e61bd2689c6bf0e0133260b393ea9927112436e91830a16122c09d931898eb080c1464c5588de3a8a530c4390a0d03de77283a3032203dc09b45918c9e164215aca61056907860f0808e97074c6479c8fe90f022e0c62a4c59a26e1e549d44c558ffa4ea2628c05316e5313e77584f2989b0e541eb4bed8aa64efa563c04d158d2f967d48a9097c301b49cb8778971b115c017808726323ce42e28fe9170745cc3bf4081893e441202dc08100fa016c8804b7d83fa0a4c7674b7b9ce64f0471b45ff840617fa5bcc395036a0642506c7190e3a283252fced11899286e1a5835f06ae286a32bc78514be195c520476b9c322d3c3b54b73a5ea1e548664b6d820242ca5aed0cd0f2a258a5abc61d25192d2e01282131d392d26109808e964f15cc0474ad784922b5a3c2c6ed0f0915a6022856894df467453742c7858e44a230bc6230c2d2c96311933c9647188c9a04181a2760602590c54f233d27de19989f6938f02d44e347a7889a1e9a58fc15b27052c4e4238b829617117480044fb89f63ed2580c45f24f12bf6222914a95ef0e941514af59de246d2577c17125a52bae74687ed25d12b9e2158f3495c7115c025915724752b8628b8e1681cb014c37c846b0c1a181c131859301c92b761f28be095af093411f8dd895a70f4c9c44acf804a084c0374acb88f2455485944a584261292563c451084a458a55cc42321252ade231912c956b002c8224ab19d222abe79b923494cb1fb491a4a638bfa0e843814a438016004403e4a3f9b36368a4c1c65714be21ae32b886a8f0b260c52f86570f09260e38a871d0e1e290a435c72914c9195e39787190cad1e1638a870d147d195e3928a628bff0e7c5384567870a46521ccc02d20ae0fe21b6c2a72351023e0478dc482c7058c8544233827a3bcc7ad414986da4c2a047c08f17da05247c98c58833f1b747d74149811e2fb48658d13033e37240a48d630a7e401c6da856723a22c9c59182331b9a197c6648171027a3d6c2e2848d0f0a195c20f896324de1eb402e80ed0c26187c6e781a91ba23eac233901f074a155c35484190bfe1d8a119c08f17da401c6da802d0292358c8e8823307321ff43c080871eb604ec7a78d128733023c5f690071b6a00b40cf8dc90292358c29f856723a22c9c591847712c64e8c30990ab1b9e371c6e8918312ca15d42458d130ad6260c7ad4233833e37240a48d630a7e023c5f690071b6a1b743748dd11b520eb40a091b50f0a1e043d687fd25d6))) (q (q (ReplayFast.packedGroup 6 0x2b0c57d8b9f16ee3f845054103806e003c2c185cb0ba2040c2678440820717342e885cb0b06003c01b804102061b4c36e86e903d6002c2088703060213f42ac84c9091249ec17d830706160f6415b828c860317442e58583001e00dc381857b08220c04005856b007a0104081841f0da6007c39b927b1e3e41ec244813b095a12dc4bf898b1e7238824c5c263156204be0978cd292ff25fc5dc8c371852321c76387f30efa2db48b68c4692ff30ec5de8c8b185a48d43f9877d16da45b46244737860e488237fc72d14520d844fd46df94460d844fa4665801e1102208c6e900161044296c501225510462e885cb0b06003c01b870306021b742e681eb0562380c01e86e91bae002c02081030822183c1248c2118da09c44c544ed82863ce2180c00b0b9a17442e5800f007a00dc020810308221b74374860f03d60a448958501029a0f6c18044cf88d210ba180c3011c3a095465244118da61a5c26d927b099e1222180ca3b06020a7451e8a350e2e2902180ca3b14062812081c6dd05e63b8417986650602040c58e88130882140c280812909da14b420884be8c1f1b7c01b800f0b06172c2e8860f0dfe1c0e80f842e8dff1ae400587028c1f183c22046df8d72002c37f87030ba21bfc0f680370b06172c2e68a0d0dbd1bfe00785cb0ba2410c35c869903da00dc0f580090af6160c39b86dd176a0bf41cb927b0dfe25fa39bc7371dc20bd45da497f92fe26644dd8f0513511b7e35c800b0dbe1c0e8c2906702711b7e0ea87030e161b7c37d873703aa1f844cc89a313760d3c77a47038d721c0c772882305ea3b844cc89a3137626a44dc834f132d3c6618185a31e31283685580d68dff107c18186ff0b42035c25e841a8e07463c00790430e05280e1d28a0f141a1c7c2708a029b37366c7ad4ee9866a3ba2473c32f05563d0a472c2411b25218e473872511c912461928f01092120262368f68892319b4352410988fe042440484908f8f0e4c15283dc859f19d40ee82cf0f8e218a783c3711df527de3a68e8e90c70a4c96e47a58cfa27da3cec49d0a1118e6192871701d63c1c3ce87a51d96218c25786390d453d4e33f8e8e89671a54178881909653d463d181069e9f00c48db4e9785ca3a5a7a4c6070416183279dc44507fd3cd610385a307da007210dc38103fa0c6c10d478b8f16479a78ac6dd089218bc66d85d90b02426c77ec49323053bce1328de0836306c43248ca097ef1a745fb4ef18b66112423791e91f2a3152774c203073d2a0e3748a829d3b1aec2864a83a56e3a745414ed794aa295c3928a349da312749a94ecf8ab64b12436c42b0b364a4a24cc49910d93b2634e869b08293b065c987fc9d7f0be417a81909d734dc42248b9721061432753c6e91505052602184430952052236cc6e50bb11b3e36786d91f291b9636a86e51f290b8e34382e29d4705a49f54ea18d763dfa6e5c2010bd620ba07ac0f51b950ed61c083b48be71bbc80685f30862164c29184ad27712cb63f387ff0fd61df43f18e8d16593a7e23580e28937054c98a89c703210b660258457004e109c97b40e388421f8c3f391c30ffe14ec9d440b7816e01040b382d90936038a74ed0bf21ed324e2a68c928b3b009c81f91e680cf019c2ce841889f711bc27d4799a4724d7498844ff80ba10ac74944fb89fe140c3cc44a78b6618ac95b41cd894e13ea02fc0a900be0ac490181cc93370aec1c187c31d0d1bae1d086b9231e2ed438486ea902319b44cd88110d453a3e1998f12873f0e7c9a34e878cea0d6c1674e81865a1a0480192b89c2303ac0854e0b8e760dcc1eb4dd98d024aea681c3730e9a0f5a084c0eb02112dfe075847f019212c4774810896fb344c78785d894bb05a47ee4a4782d242a24c9c3d314b9260e3c28983148d263e0da80a6830b11b42a781850a6d262e4c5898f0e2e264a5afc427251d2d6e44e8acb8e322262521c84716fd1c161318e8d241d14be29783a301f61c1432e84be8b7f109c013804b08ae16fc23c91930b4a4a3c3fd81fd06423a345be80970f621f361c580e90f99281e21385a4939b012c90a49c39396273438689ce80b7016c50346f38cd23bf226ec7230d4d0746120824d18c103661f383ed0b19016e02d8371138603641b38373026e290c26e850883771b147ca40d98376016c06c81d125810cae1558f1507b906ee0dd805b06e20d9c19586f30252138c7054aab81ae25fa541cdd3256d297e42b8a5e94e30e4c15483dc94bf0c8c35249c381b204749604823872e1c12379c1d100b519261208a5e8c1f119421745a588ae2b2a098c08b1bc5036602d813101b206ec1b883670656155c2a58135072a2de408a83dc85cb395463e41b1847e297a098c05b01b206ec41140d980b60dc41b383730656142406c81311d0204a2098c05b06e20dcc2848649006e04c410f8e868263016c1b38e8100b60dc41b985090656137424e84c71a06192409883670586142c21a84370a6204dc09a8011002e42141ca8191082e4b5454185a501162d7c5ad8b59161a14fc4e1413185ca0b0c195805b06e60d9c1b881311a06281c0d8836f0baa04dc09a8011072a29c42988191022a0f740548629050d0b9602d836706e2183c2718a07023a04c402d83730baa0cac9a486f30c9a0aac17280371f8601f2503c05b06e20d9c0d8805b1047) (ReplayFast.packedGroup 6 0x432c68344138dbe03546258e610db20f9c6c18451087e10dc2748fe91e723304309856b0bae197a0c6c0d50dbe398401c843f086e0fb41f383eb003219946258b191b06063436b8d070e0604ec2098f1f0a191c0e22884e91fd2330430992b70cbd199673083e70dbe1994641842115a2035401c843707da0fac00c818d0dae30f438187fd275214ec9c8470387ce1b7c641802f15a2035401c87e50e060fd2332c019031a0f9c71b8e61087e10dc21086650c26200409e8b8d1e7215ac2eb865f012a1eac67b48018c2610fc95b865f1ab202543d5c6231c051996210802d08a2035401c843707da0fac8db8fe9091604ec09e8b030cc91cde00d800f002a006495a4703891610dc1f683eb0dae4c2a29cc43b0a711bfe74687ed27c1169e10285a68bc722542f1889c8dfb1b7c65246319c3a035414883db0c611b7e21b800f01191b6606a83e707d2361c2108d828dab187454546658dae1432307c42108ba00b41fa91b70fc60a548f144e9884211745c191b4882710fc21b843b02863e8470e41d787d2394a06ac3f9086e0f9c00783e91cc2183c06a80851d6646c40eb84e9085d075e1f383df16f6246206ace610c1e075c70183e701aa104a32cc43f086e1b62071c3e9191a10ec69480e3193d183e1f383e90c1e4f0c71384251811183e007801520a9075e007801503ae172c792800f002a4164034819300ee138426484d510f62264447888d24520c940758f028b970f9c1f484ec83af0f9c1f481d709d213b606b91be89d310dc7f68ca483af0f9c0eb8e3688270f9c1f493c3237d075e21b83e91cc2394c22884210826184c0eb8a8a88272e8c5d28e6108260a4421b88970c4639cc18086e52321104e14886351cc2225c30e8e7487f30f9c71b434381d60c9478086a285930be479f411f8ff63a3407bc27123f1034630f86191c09033e221849d2479000e2c180030af648b42248ac3157e15ac16480cf15b649ea067c3430daa16dc22492b7019e1b140688bff02ae1d0c09a8fa1250211bc07b40d1819e311c2db92b70c26112436a8c7d186e00bc55286f70dfa32946518c9107f2150c22a92ce819f0584067400380062b0c0a68073019f11243698f4480e702ec8634003800601cc61486d315862afc93d85830af602ec08f80ed1d2d01ce00185cb0ba217341648c37188e160c2bd85810ad631f40178ac3157e324436e86d31fae329477884690a86328c172861901a1000e63982c90b0615ec2c0856b000632445618c7d157e01cc20f82e507d211a492084b71ef501ce6238c37005e2b0c55f8b8b1932152c236844908261412001cc910b06311c63e82c9186e00bc5618abf0ad630a422b800307ee2e2c3f187eb0fce3264746877d0ffe2db423b8bb90a8644946528c871e2a418c6344003889230a46488457188e04fc63e802f083e3744172805d24b6434464c80fd0a7e05c486b81a700061eac3d6807310022a84067847b1946122c30c844f9fb23292209ca8d1012062c2438ed51ef6006409c42c99586160c63e8abf0ad6432c5dc80270826311c2278c9117160b22267c6251949113e86585831ba231f2164c2c91931104e2c0857b158601041b0c11b0942056c75c42c98942112424b92cd220902ee16480bb24f507b622993c483d73d2477386068207002c25b8488807b1b4c36e8041006e00f4007800b0af6160c2e585d10206410c220846503d6290c08f927a82b3050c699411f9e3e4312081c97f099e040c369857b0b96174408f869b02b2199420984670cb213a20acc11f12fe133c08186d30dba1ba43078041006e00f400f857b0b06172c2e6856b0b4607b49488f49089e0a3437f8702823f25fc267815902061b4c36e86e9001e15ec2c185cb0ba215ac36f84ed0882010401b803d06c2113c01b803d003e0754381809f272e1cdc08f8ce716ea4e9a08fc01f023e01342568d6317c11c0e55f8ac31772321c08f84ad09d33c7c27446ff9e724ebc4da89bf0e2e26ea146cc7d1c5a38a47048c051c6e34cc1468e2089db040c369800909d91b7e08186d3001207b4276c41b0d3a12dc521927a83db133c0ac86d30dba1ba40208037007a15ec2c185d103da0d8663e8b631c1234cc5b081431e3e1c0a0f6c03712fe133c0ac86d30dba1ba430781ed008200f42e885cd277a262c9e184ed0a06124c1b089e702862afc561927a86c30d8437f86de86c31c5438d8a2106c227ca4bfc4cf02b2040c36986dd0dd2010401b803d001e007c005857b0b06172c2e8856b0d2e3b84179833920f649ec78f84eb0276110486284ad096e25fc381498b979e108c69e497f89da1cdc08f8f39190d1cde5dc8bfd012a09545fa411f889e047a381cce11c5a301471b8d331c42014c8b68d7f0202150486b44ed89da339c6438c0d1a7a391c0258d9b22da3612276c42317362ee2267c00b0a021ba48954159801e172c2e881590881104634b84e882b31b4c36e8041006e00f42bd858308de11a4521815903d63c7a0acc46f08d211b436986dd0dd20562180ce1d04aa380a0acc583006e035c2278041007a007c005856b03d649ec24484ad0602056470e8e3709da3552180cc871772047c63e415981ae113c0ac8e2d1c4238a47048c051a660a3629e81431b4105661fb87e70ffe113c79c813b2762056480c41eb81ae2a3c5b18b81174a)) (q (ReplayFast.packedGroup 6 0x23f415dc31b03fe03ac20482bd096507c646589131232229c48a88f912360c6c0ff867301d61a5423f82bd06fe07c214bc23101aa1ca408488d511e9086e37981090f860aec26b88ab04361384118852e843703543948109099614ac91388eb0d5e139427082310bbe086c48e88cb1226246448a88f90bee19cc23f82bd13d2246a10dc8d50bee0a5c1f888e111a2251c4568935043623f214bc8dd119a24ac454892511f6086e14b869300d603ac10d48ab8212191c270852f11d6193c356452f9246253c1f8893085770354395810907da0fa41bb88df0a5e0e04499869503c2191c77586ad1e5e24ec478867f127a0aec189892704020fc448b84e7115603ac92e47c38de6035439588b911be22f43e181e183c208c449d421b857a086a0f0c56b119e006c0078eeb03ea078447847c387020354395810907da0fa43238eeb0d5a3cbc49d88f10cfe24f415d8313124e1a4c10083f1122e139c3e188aa91731bcc08483ed07d213841188bdb09ae24147758f2f09ca22fc2e1925311b622e448d88ed114e1a4c100831303c603a44cd48bf9252238445f894711e622b41c0869304020aec18987c39e6603a43e149058de61384084800f002a0fa42728eeb00fe4d9c1af88cb11b623b418d82ce91eb138448e48bb917e0fc445d48eb87464bea46cc3f1127523564a483f112591bce37980d491a70ddc488890f0e22241a399c8d312aa1ccc4a148d38e521cac49f48c58d0e20221a0c3410e4a1c644ae48a58d321ae45218f949017006409b47bf9dd6104e00d800f082607da2c7c3ed07ce19f42c741d183a24a1c6f1437386e63a922d1c43f08760e4c9f441098dbe04241f3880a8a5714ac77240b9817238ca276c3ed07d2234a1b6c00f1eed0b8694d824d05c1042e46a894d03c223d2084c36d0212083c08583e7001e00541f485a309da0f6a2d1c5a301aa0f9c714862506da23141c987bf16c22d8c084820f02161b9444d88970bfa22743868899066622941ee48c582160f9c00a843b0152231444148a587ce003c00a83e909db416427647bf8f7e168c1f38e35114a33841358882914b005449b87bf87ce0db42d1810b07260a1c17b88c907ba057437ec23f18f9199600a843b131d17e61f683e90bf239f21b6c36d1111168e08583e71bc114a60ee81df11e50ede0ff8efe86db042c1f3836d1bc10dde1bb895d0e3e250a1bbc72b0e2625121b6c29d02110d064ad871312b10cd61d18bb486230c446ea83b11aed0c461d583ad1ad104261a0836d17b60424118c6470cc9042606a810b07ce08c444d8bdb06220bdc5b083ed07d60edc19483350b461bcc48688eb0cd21c3439183631222241c70483771dca3b5436085290d121bf4482890300d20422379c7251131168e457872511490db6118832f110108c6118834187ce2d845b186e51c12042c11e8de0846310fc21b82310bb10a8e0da81328463168c1f38b6116c6042c06a86131102236471486f30f560a8c2fe836d040608c4850834085470e941f383e91c4211446f0894119c2014c779927f0f7e0a8a379c88111b2242c2fe83e7021603544a08ce11de61bcc3238bda9283005449bc43b0151242e1f3888111b238a430985a3021637845b08b6301aa19541b6820304620d049c68d7f076222221a0c26307ce0fa47108de116c22d8c21f83eb19c2014c90787930f822f6c151927b07561b147048341050923660858634918b3bcc67045a387da0fa479785a3041623141f3810b002a10ec77980a919c1234e2fb859e91930bdc75748c187da0fa44a38f2f11a1218e21f83ed08760fa478c48098d321ae47ca480186263a1a3d5c43f0876239c1978a710c21042606481088e0708fc63c46fd845a08c417d927a8de7218c46c43b7876e235236cc42f09c601e2332c3ed07ce006c00785dd0cfa1632085c10b07ce38241f3800f2362092463e44a389ce01e2209c64703dd0b4e71a827119c1042e1f38b63086e003c085808d05a50fe6122808e85a70f9c047824518f9042e21f843707f2290c37285db0c56006c00784130bba07bc16981d507d20fb42cf8291002a128c085841f1d250ede464872511a5042e08a83e907da167c30980d507ce042c4ac83b71c6a3884670890f0b62014c13887192545042e03481d507d20fb42cf829101aa199448f895111a607fc1db890d0e560c6c3898941042e256c91384c909c61edc4608937115e1e8c0778199021519960ea829101aa19a439283b7121645bc46443b79486006c00a83c714e20edc1068631a2024012251c3e707d210bc06b88cb123e246c49081ff0de5104e06a83e707d2089432382ab085e035c480891f0e4a24821fcc3e716c219620c6c18d112d075e48b89210e4e24720c6c8990e42226a06ac3e71c6e1b7c65280d501c708fc70140d5948603540c6843f086e0fb421d8ba51ce641fc2ec40d587d2038c9e1818d03ae035473980950c5602c473a418d849a1bf2071c1d7031a38740718115047a380a071c6df07f2038c8658c3c81c71b7c1fc8e61185e0f9c64184210826014c5b98c9f031a18c470180e308a210fc21b801b087600bc1fb856b0a964b548e18c5f0ff64c1454584a319510fe61fc8413031a38740a08e6108a210fc21b84211fd23ce4309856b0bae197c04a86311c05104e0c68e1d0dbe035462584130286) (ReplayFast.packedGroup 6 0x14545c741a180fe1d643ab832f01521ac438583ed07d23cbc52180b907ce006c0078015003210bc03b8069112a226495a887b064a137442b88611e821e8c165819d10fe220c1ca85ff111e145470883890326068444383d506d221f20cec5eb0de102a603f81f3015201fc05c81fb113a1cf43a18f1d034a01dc444807f0e160f9c00d800f002a00641f4888b11324ad4441831f0cd206740d183811e621a8c43f887d0752215c3eb812d0d66221a03bc3e707d201da0d2c01b001e005400c81a480ef01dc21741fb8152227403f873d1e3a2264444888306be0ed2054c0b9087600540548203068222720d2c889256a069443d41f38e8a22720efc43f086e0fb41f3867d1c7907761a6916881a70d8c77a40b98b9604540ee83e9113601fc05c8897087e10dc1f3800f011a17642e08e331942494c04a40b9886e0f9c007801508760fa431782a70b9602a4046822501720f7c0698893012a0b720eec1dd03e622620eec89b03ba01fc44082910d3e19a40fd875d06ce077a0fdc88105220fb41f4862d0b3e172c44a8069076d07760f981dd113107ce00780150b96128c03e41dd80fe0f3c1e4870b11020a4433492e110be1ed40ee41df9dfe01a42e541dd9102006c00783e903ba023c15c81f303f607fc773889483bb07540ee81df110a0794449436787da0fa40fe81ff1106180c44a41f58ad207d21a9c42322e10d061d08da88663009c92540d18c4a0342196c1611d9d0cae336924686370e5c7054315865a340a182c62d13250b462a692d683731c740dc42cf805a0fda165c711071d0af6233886c8577152c79142a98cf627da033c46700cd0a8e1cb908080ff1b1c03f422180422c2a10dd39d2559039622e80e4841b19745aa41f5808a2bf20f8c439222907862288fe88373184c43541af88aa371a038c19300e1063622f85ae8273088472f41198b123e1202ac05502310376409901481470fb41f48f2e80ff0354051807f0036003c00a801911321c8c95a407f81ba138c03f889d03c2063409c80dd11ce0f9c007801507d23bba06ec0dd031b0354051818c81bb028c0f0813900fe04241f683e9148606bc19782ab11ce3cbc3e383dd12b6254c47483950722037434786690402230c47f81b90a5e1a3447b831905a207c20dcc2ab065e0cac2c08636835f028c0f081390372220444584ed072e1a645218109003600540fa8331099a29c47a1820d05220c3c07988990cd213640d7821b1d96297a10dceff0846223c43f8851111907d627688990cd207d40fe887b052646aa0fac66903ea0a4415488a111c607fc8d541f59e860f6c193834703ea3bdc46b41f59e860bdc1cb8da883e3136445840a38212028c26b81d78462138408541bb8a5223440f188c68217224c44583f11119028e0f08f5301aa028c08581d702720784199807f05461a5c1cb83d91486196400d81bb0b1e191c94184130cfa0fb41f580191daa3c1c09b41bb8212035446a872711b2249a085c4db086e1412051c1e1027201fc21b80a302160a5c4df410b91ce222c1f3800f002a0fa42738eee81470784199841f014607c41188a430d2e078409c807f021210fc29788f70cfe042c0dd41f183c204e421b839707b222141b8850a8147107c0f08333027229c4118807f0212028c24583f10a5e23841cb88e707b223441a38315059d028e0f0813900fe07c4165841f0462042400d800f07d219fc29788e703ea233429480a283e33a3c0f041af83fa07fc471413983c206bc09c41b980fe22720d7c1b9043504e60f8807f07d610ec1f48139060a0bf41cb8395072203741dc894511fe230c29b8681097e23dc49c835315c104e609c81f106660f5c21b81610a1504e61b681af02710a8e4ab8727128906be3df81f0827310fc21b82a30bb20f1c0f8807f00324ae415d8e8b057a06bc09c42bd878e01fc21f8437054617640f892b905763a2c40542a3878e07c403f801b001e006411882ab17b607cc36f8e81054606bc86f82bb91ee0d8c3b542a390163a2c45b83650ed507860f0888883e3078444480d511321c8c00d800f002a006495a80d50e4607c409d821b80320a8a0f8c737037221f203fc07f11360354386889882170c9c1c8836707b1037621f8307072206ea03fc437057608c403f810b124101fe1188a4303e21bb406a8711043624ec26b80dd09ca08c447984e109ae003c00c80e109ae24a445680c912320fa4265893500fe23042048d3c80ff003c00a820f00fe3b8a10dc43704360aee270829789b6141210dc0d50e2207c410d82971ea6249a14bca4303e21bb426b80dd09ae23bc0f1800f0462006c0fb808e84370354388810907e2086c48b40dd8d2e10fc007801909ca1a047ca86c507220d9c8cd80dd1bb1086e08483f10ce2139477584cb114e23b448a80c90436203c923421b862e1dcc91841f18dda078408480d511a6135c481823109c224241f8890083c3042406a83a503c21bb438988d30682138426b8231124224bc1f8894c83c3078444d410b9dd62534084801b001e0fc4497867f0d5a07d408541e181aa1cac379821b03e20ddc3998a630c9e1ab40f041f184361bcc08484d704620a5c27085f90a5e132c1d085fd14c6489c383864f0d5e1b0428784e50d5a07c445d8383057a233449588a9124a0aec47d42bd87e223444a388ad126a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c385873b113a02342a381a483bb06ec03b80d9111a1a1405180d507ae0bcc199880911321c5c44e40a980ee036444686850342028c05481bb834200641b5807681530fb41f581bb01b6199c17980a881b70bec18383d48147003c0d080d900ee10fc1f6801b07d6005421d801901b61d4439d87531486223495a889d112e1a1404681bb0cce1a6c8f48f73014506ee00c8fba81b701dc52181dd0d0a202444e81f70876078c1558a4300ee0774342880903e6035400781a10036006438b88990462137c26285dd0a6221140dd80db10f60234442887d018a34420fbc1f31121078e0fb81f301aa078c44841f7948601dc0ee8685101222720f9c0d900ee13f444641e38e36225a0eec0d91119069603b80d523de1d3444c41a180ee0364281888c82733b2c416407f87da0fa403f859e81b3036403b83ed0036003c1f58015003204e406a81a10d321ae415181a5256a077444b8a430e5a199c0efc67b113107762ef80770d721a641f683eb148617dc33388950d0619ec343889311322214427883b1f6d069603b81a11d1221fc75d888f01de0e5c09c918f0a1e1ae434c80d907da0fac52186670cf6373c44c41a18272035403b889d034a225c38a81a0834b01dc1f683e7034a1a0c6e241a5891604e40d288910212036410783e7001e00541f486d90215075e0eb8108834b035403b871703430aa444c413981b201dc00d800f002a00643a8873b0ea61d3444b889d256a2264191866d011a0e3416f8883110e0e4c9bf40a38bc62e42046c0a30119036603b83ed07ce006c00780150032220406c82a3027222740d088970bc6069438587530e9a4ad444c866d0d42215c41a8f4103ba224c3418b9d173e1b3c2c341dd8272225403b82a3113a005421d8dcb105e220c17682a5072631d437a80a3014d069603b80d50e2a3c6c44c41a180ee0aac3a8863481b3220403b83ed07d206845218f2f0ea21d243d580d51132069406c8808834b227432a87171e4e199444841a1910201fc2d181a5065e01dc21f83ed002a10ec1f4873b231e0f748ae8f270341069621f83ed08760fa415582a5034106766d6824318b903d61248dd681b301dc34386830c9a0aac521801b001e3c5c36f86e503ee06c2069c0d31be6185c72e40d3964a02e65918dfe81530bf41ea40a38a1e1454054888e80fb1854636407780ee003c00a85cb00f201f421b9354811b146443f407f887e003c00a843b00320fa47a48f350c0d01de03b889b00fe170444b407f80ee10fc21b85d901a610dc00780a300fe0ca4046837d027601dc44d80d300fe0cdc19480b911120f9c1f4889701ea221415081e31bda378c63582ff1be901fe06c8203017201fc11540a380fe02e421b800f011a028a069c0d9040602e403f90a68147386451f91ff243501fe44d807f0e1601dc0ea80a303be07a444c80d3110903d6444889913da2212051c89b00ee10fc21b85d3162603d40ce80a303aa01fc38583ed07d621ec4448893112a0c743388e7910661fdc40f877310b221bc40085e7110a226434086970cce1abc92c419d887e01dc21b85d301b2080c05c83e7033a4c8c0458de31c724d3c715419d83aa226c03b88930146069207ac43f00ee10dc2e98b1301b202e407a83930339069633885df00fe10fc00d800f002a10ec00c8607112a1d043a38e7911324ad49ae87f705d2216426e419d840610fc00a843b04123ecc8f48ee881eb10ec00a843f00ee10dc2e98b1301b203d434b8ee9014e080c05c828510c60a2207ac43f00ee10dc2e98b13113601fc06c8203017200543ae869907423ba410440d980ee10ec21f80f50c1a04e444d889d1106225c44a870f1eaa21dc41c885b25ca224c0ef889923de22140f4868b01b103d603b80b9113601fc07a87470e8206720d1c26704e2333a0cec07f0e16005400d800f0032220c44b92b5113219a40d18139033a225428785e504021a8442b885910c220d43fc88250b3219040d28b230d91069603f870b0a89068e21f83ed08760fa40d0419da0ce08dc443413987da0fa42d340f5913601fc03b80b9087e006c0078015087600644448883112e0a6c07a8139033a028c39f860b112a4ad42f28df70a7e37f20cec883112e0a6c1c0843f07da10ec1f48899033a0686797860a833b0c7c334807f0e16419c0ee88868273290c03f869907da0fac09c40f59486226c03f869907da0fac07a81398dee199c2a8807700fe10dc3b2867f0a0903d6441888900ee225c14d807f087602e421f843701ea028c3059067110e0d341968dd681eb02e41f38d6907d235ac03b84371ada10844458557052e1d9203bc077113502a61f583e901f612fa03bc0f5033a02a4376807f086e01dc14b875e80ef02a40ce8889070a03d403b887b07ce0fa4217806900fe1c2c05c843f086e1d5426484d51132223c446866924520d0c42b80bd01923d0444291972582177c2ed863281eb02a41f683e91e5e290c376843f07ce003c00a843b07d2225444585cb00f6068407a8ee90c22220c2f581391c6903d644a86ed07d6005421d83e910fe14e407a888f0812148472341a187d21a74447840916ed067605486b10dda01fc38583ed07d23cbc521801b001e005421d8019065e1d5c3ac81a10b9601ec44a8899256a19a435088571e820b2c0ce887f110617fc774888f0a62) (ReplayFast.packedGroup 6 0x1b7470142bf84d6464a15cce9f26090aae73b87950da90a9e803810982122f620e6c00f088611bc20083ff0afa13ec0e68498815711b405541f58aae12747e5410983ea091c0844097809a1f6c2a6915302d612b404b8f3723710a8e34d93aa821304240fa81d51f8d042675581088463152c8e141099b26003c22581f5004a04246c282a304624b0c82d85b30c561c2454086d30ad60a5c6bf4231804a114421282311b2a11e450586130dfe35fc6cb87e30dba1f241fb42a38212112c0fa81d505464b0c82d86e90dc616342b08831048632da151c10903ee32f2150c0250ffa1fec3ff87e50ef60fdc1fa806f03b2203214bc42507ee16743f1820f052e424c3028823055d0a6e65d853d198108c6012804d08a210941f287fd0ff61ffc3f28e8d0fda07cc3bd8e91226e4c448dc806f04020e2c0778693042a0bc43ea8819107e08c42f48797090a147425742319b02213c1fb42058a2e46e20fbc1f71b2907d610281f5049a311a0fac08f04620a6c3098b1703ea364a14dc08f0462042414d82050212361442987ff0ef61fec7468a790d2611442128c471622365405891bd19790a6e85b8d92852f013474687ed241e4c9c98842319afe08141188a6b188d08c6102823102120a446c284250b7a08ac04782970162025462342978c2608c41488425007211246ca905b258615ac2c086d307ee3bc4596812f18390a2e228842507ca214c53c932d236e4a343fe87fb0ffe157c2b8884f22621fb43bd8837107a12048dc8331103a206407584f684df2a7c12bc46b1ee508ae2288425265a46dc5368a79251a157c33b87ff03fe1dec8b58321066104266b8810911c9081659e808e821304246b8418d831a192a084c1091b0a08ac1098025251a18947c38d96821308ac6c281090ef61ffc3bc87e5042600942288425251a11dc3128257040a2a046c142578a760fd42458d0d1b2d08ae6b8822b04ad09b6996935f236d095e11f8c46846300840138c40842308443cc422b9d6a023a102c0251b0208146b4420987ee1bfc3f1420584262d5a09cc451084a29b499691b714f21fec3ff86770abe07fc3f6877b0aee4d747638331105603ac09c420389e6078c27841fb8096115c3fd87ff1d1a1dec04c809723ce42cc137826d01d23fd20fbc0b11b0907ce15f82c10ecd07961028ee683c71a247e441df9bbe07760458cd083af1c4c38c89d883771e5455b41a5889242e4374938e83433f8c0d7412d934e25bc1a8899c82170ca40f481e4821310945a5401986b60062070c3cb0ec903660b48a7e81ab109414540c988a2470c90340a98d3a1042051c45127524524207408d8f46384203fc027140d01de17d830707ad006e0758490803319d440088710d95005617d830707b9003e00d80150032003c4468a4300ee1a1440481a100362d6c06a401989ae075a007c48b0036042400780150032139403f810a8033003c00a80190996023403f848b0342006c08480d5112614bc1f88719123d023600d801500ee0fac1f486b91e5101fe0d0801b01aa2b2c03b868301510066007848b003600540eb84ee801f068400a84e10992138c007831d063e22ba007c07700fe003c3418892801f0684007801b01aa01dc1f683e700321c646e2894a8033290c03b88090032253a03fc01500ee01fc04680cb0192140444f408d80fe005403b808d115e031c28088b4811b068400d80d50e320234521807711462314458408d802a01dc063850110f901fe521807700fe226404681a51011023600d80d503421c6444e407f913219dc0d0801500ee1a9442c87c51e1a19e41ac832b0a0222ca00cc00f00ee0fb46e4400f8036035400a80a300ee003c00c808d1112225c442807f0e5e3a2444c887f09ae19ec272888d101221ec07082fd019206648c7855315c9023603b82c30d0e202403fc01b01aa028c44488970e3a227200dc01500ee10fc1f683eb08761c2c3a787390342006c2c98607011a0c7c06c82c30d0e04b444b889d0bc60e1403f83b3173e199c35e834b110d01fe3ee885b034201fc046412d834201dc00a874f0375036600a80770e7222740d0801500ee1d3c0dd888503420e14046831f0e160d5c337408d802a01dc3a5889880ff0c7c38586a68037005403b87390e9e01fc44a40158146222400d800f002a006495a808d00ee036439881de811b01dc0ee8503111a0fb41f580d50db61b440f18885062602341a48887058a04b476a866710fe227434e8697111e204444c408d80ee1b4436d86e10119077603b843710fa141c34281dd01aa1b8436881e3110a0d64046ca430119078e03b86d10db61b841f683eb0586199c17d82e303c612840cbc697032d078e21b83751e21077606c889083770a8444b41a58d0e22120d0c0a311110366051888900ee1c7c054c8a51139023600d8019001e005495a807707da0fac21d88090cce22747b9808d1c2d028e05180d900ee006c0078015003222340548193037606949738f0b064e0c6c43d80bd113a068418a83d711321c2c3a88753064a225c95a808d0c72223c261888b08e621cc35341a180ee069478581a1138d06960dd807701b222340d0887d014610dc007843f07da006c00a843b0032221427e92b5034a077418382fd072241fc443835104ad069600d8019001e005403b80d9111a02a427e92b5110a)) (q (ReplayFast.packedGroup 6 0x8543b440e7884a009469483f724d219dc02683e50eee1fec989806f275208540ec837d000e039c06084830f3d081674687ed040a44da018c08f080e0fe404b802b165e10b45dc81150062326459782471942108421bcba1086b090c6c6403187de00ac59784211d2a00c420383f9012e34a43de83f51942122c224855922d910b61fc8413965e0eda208c42108a21dfc3c187ed0ef61f9c930937d2626477416781ff0642157c207c67722d510366a882e91a4d102e09d804d005a10847f093a902f6267c29d81bf086a03f45f043eb8042013421284510efe1e0c3c087ed0ef61ff493091b900da3db423c92f508ee03ac08281ff0a8608648be87b107d63b2c24284ae8813002c895440581ce041a195c32b0321100667a861919e50fc61f88b6701b90fc630c853d1c5d00ae59783b3005631a21f5c3e507d500ae015808e85d31084174402b87e20ecc015842105961ba412d8dd687e32cbc0d843ed8ab226d2136cb2f194109a62108b2f1a523a7c64d425f811630aa021c42108a229b43fd8e8d0fda3a4435b826904d900ae59783b318d2023c01583f107da110c1d98b3f080e12742008109168237e45fa91051aba097c68e8dff1fb6125c8c5402b811e101c2008109005614fc1f883ed076612745fa8d5d158e347407e804288034be41f643f1a00e0fb61d98de087d71e5c3f685e087d3094404743e7965e328a1efc61f136d0f6697c810887af1ffc3bd829f1ed90f5694588530ff60a4c8f14395965e2ee21bdc37b02110e2e11e8e1c82ef40f467040ef8ff63a343f680ee826304c466a40efa26e3a4435b923507160804077817722f61ea21c8c5b31d3e42321bec78d0fde1ff45a68a6c865f14f41974211804e0b64831926907ee1e3c74686770ef61fc43fd821123cd0dee29d8ffe8687009c53c928d042605ba0a7cbf906f6348a02cc01300b2053c0f7428b804e0a2a19bd11f0f2a06ba15cc39118fd082619b808a8393009c5c5416f804e1094228928d03fe09b20b6c1c923c102b622684471c65025e0848b2f041205b422882b90b7a023c1db8425009a0df463480ad185205bc5b9861f1932025c65240ad811e05b41db802518fa127413f80ad193214fc1a18ac6815b11bc24e8443220a2a442dc90fd080a002405642b982da023c15c8ca118fa30a424e83b7084a009418f8c9908c20d0e07e8101186e010e02190d285733284129c449064905b601c816d072a14ec2a1853f194a326404782b904a60d0c6148c690c2609bc13f843912c10e562de84210bbe4ea43fe87fb0fca1fb49828395183e014c5b98c59246a315c0b584ad08d6152c2994395a7521ffc3bd87fb0fda1ff43f2865f01162eb419bc291066d05b601c8ca1011e11240b6853b0a8614fc6528c990c5209ba0b6c4490bbe05b41928c2884132cbc0848209072a328c30a808f07aa05bc1db43d5872a328c0478c2900e20edc1be8c68872b10841ca82c319450e562de8ca306ea091c60f4209965e3284597820919460e540848c7d093a0edc1ea8543230632921eac425093a11246288c990a9644148c186d30dd2329430c847d13921ffc77c877b1fb62d4461b4209872a2cbc1048108879f4c5461843c9a62a30ea104cca100a610845b98c990892108402984510072023c65182ab041215ac5618c690a96336c65285430c3211f40518f4f10061fec24587f51d1a14147488bff0d8e17ac23a8c72877310941dbcc7d200e2ee21cacb2f07290ed608a8c68876708ec04743a58a8614fc64f439d8eea21a43664395811e30a465180b1047631a21c8c375194d0e3e2d9906c871b16442ab8e988713112c179854b0b7216ec78f8fca870b3c7c8c143838b6618ac95b8d7a870311bc533437f811633c209cc02702724a321bec02509490dc6123808e81b3112c06c420980621084104837082db10840298b73006231649d480a302da1ff43fd87e51d1a1fb41fa83f71d2248d42b78201105a205c2cc43778dba302c2ba43758162022a1b8c451084200c499643338666380c1d68dd686db08ec669436b8e26275a1b4d1650a090d9e034842107de155c22893a9158e1ff43fd80fd0fca1fb493491b9091612b421784ea86c730648038e34865f0cbc567435f8a8614fc73740818dc602021adc7e517e50d6637491b102d2007c5ca4351809a109422880272752028c56387fd0ff604043f287ed24d20fdc3b8840c869b112c52e407d8c4601f20b7c16f10a50d26142860886871144210884286831a4c34a840a82df10940298b73004a11441f287fb0ffe3a343f681f30ef63a44027816f262246e48f38693040208543ea883f103612bc322848515ba166219bc421009a009c563931100de3b341fb433387523f4a191c3231c590cbe8aa9244821304246c2400f801e3a72196c00f1d410cae007904c8653003c3754327801e36fa192c00f18a90c8e00790bc863f003c38441e7801e079a18dc00f253d0c56007839c8627003c7bd42ff801e1aea17ec00f21d50bce007904285e3003c2fa42a7801e110200ec00f00390426153810885db10b47ea42e98dd20b2e5c987fd14da4ea4309853b0edd04266bf82cb02120b7e11f8d708213108403a810885bb108403a42cb8596311a15fc61d057d0b2e7c981088557115c15542c59f5e1b4478f85068587447c3ca92fc8583) (ReplayFast.packedGroup 6 0x3065978c7d01f203bc06481750c3e03020e5c7fd0ff61ffc3f287ed0ef60822060c007165e101c74a8ca519322ee429f80c082eb114407784790ff61fb41a080f9165e3a540e540ef81920294003802503aa2cbc615825f18fe326c08a853f06a22eea064cb2f080e0b94052846b01de05d40f38b2f01aa11ac06480ee83cf001c5978c7f1952150c9d482310ff503be597840705ca03bc59780f91852001c597827f03ce184c30f8193007232942a68961087209ba0f3c11508a211e43fd87ed0682072e2ef8b2f157a31f41458bb882e730dc2f78bb8816f02dc4c3851b1d3503e65978c29014a2cbc22e40ef814a09b2064c54b0191039e0a490b8815f3dc45f284b50c7502960038193004a2cbc22485b3014a000c82d838f227a0ccc1ed831f015e184c2e980e70a7e05c44d58c5909fa31a483586251905039e6338625040102be00380a5165e0c7c0298b5d193102965978253185102362d9844902a64c5405a82a7064a271c0c880f901e62c143f481e722560dba018c0b103b100ae7ea84d520d5001e0188007165e00ac07380af011a00c421280a50bbe03ba015c0af011a00c4212802a815f023410880a5080e04245978215228a3262046c031084a001c22883e5011a101c0848559006210940038025014a177c59780af02e62a7454c8c2f0b5a187c0f6828b0ffa3094420843a82e70294203810908de267a073c85301ab187c65240af880e04241088a43004a029459780af185103060138366811b039c0469130815f0a047ab862d07a615749ce886704463d62018cb2f004a101c08480a5042203540188007148611442ac80af006e089480390591d2a00ac0e5861f08f21fec74687ed226e48d40b584ad10ba3fcc55d8ff6815f2cbc01284070212029410880d50062001c5db80c108d605d405780c881ab107c3e7939f01a902360b992330ff63a343f691370a3a48d2018c00704220a442038109004a07542ac820500a6095c11281230062072c30f853d03da464c4c089670ff607f419087ed042e48d404687b6806305340184257840a11fc00380e7165e11441f28bb1226205cc9198c590ff6147453241738a2614440b9420584222cbc1ca90071d29072e5978ca48057084452180a5080e0424597862d07a615749ce802b193103065d39145176d02be30f8bbe800f084414880a5080e042401281d5165e0f941a180530826108412b80270456184c14b826924d20fdc33b8007193611ac2a791c30eee1fec98991e727520df419080ae800f104c2108257004e0d0c01281d504220a441158613014a0a5c13483f724d22cbc5648ac50bbe001c654853d03f64ea2003c42101ce19dc01281d5004e08ac029845107ca101c3858367040a1ddc98991e70642189c0e5884b000e1e840608404852f009c21085b308922a0482d92c3072215ac369829684af2cbc6508211014a101c0848025165e0fcc2ac844100aa095c55d4441863e2eda1f9c0a5004a0844224905b0ad6104c2108343080e04245978d2907e60fdc245802f08924b0c82d803d0af616042ac844100aa048c0cb444194ee0d845d44413965e0094209847518fd104e10880a5004a2cbc85b8c7c8057154c316802a86870844052840702122cbc1368283185108465978c6904820842021c625008508465978ca1068600940ea8413084a0844241842d965e31f2209c413014a110421687fa888300945978a6d00061212216d07306870d0c2de8483165e11821a1c42d08822cbc241825f014a177c0128c7d00060d0c242c4cf071f1124314838e88830e5442384408907101c1ec447f87de104a23ec025165e11d68388ca088e7101c172425f84be31fa230cc2908bb022c63e4441965e30a401280a5080e04245978ac3271910ee24e8d0e814b2cbc0528ca2815f072c00380af018230e415fc04121c1035620380d4814b02942038109004a2cbc15f843b1852110420f87cf05c9110659782c3194110ee5978451080e04546508bb90c2a109442992f90ffa1fec3ff8c7d085e1f943f6877b24d246e47f59312857f00945978f8f185231a4029843b1f9e0afa10acb2f185102961f380a5080e042410a8025165e1104001909d177111060129071087f10b421dcb2f18520aac63e443780063f0a216cb2f18d10ede2db82a683a716d40e940a5814a101c0848b2f194608565978407004a01a48388c7d004e10bc56185bd108e07542ac821518d208ac78a8b2a842b009c21284510c3a48e48db87fb0ffe122c3f6877b23723f9498940a5880e029408441c58b6217c2052c395022a211c5978ca318d2187408a8b2f18d22b0c0128057024200dc0918559076e01e4536820f043e200c7ac87c1014a07141318af684030c7c64f41d9977a045461641758fb6459c0b584ad02e72abc89b40e788a21e343f787fd1a290396600811519b902862ad8bfe812f112455340318aba4022015c3d30df203943b185bb0b721aa48129152804b101c1fc8097004a023c01884250056290c59780a101ce31f4123843719410096018840701ce0fe404b802b165e064c0478c9918fa009461480dd9586156406e40e7880e0fe497c809680df1cc450e4025804a0134212845107ca34a41fb80e71d1a1fb40f982051d2244dc93091b9275205d40b98693040214743fe87ff08661dec2f4806f105e))) (q (q (ReplayFast.packedGroup 6 0x842128451080e014c3fe835306f64ea2029c0a5014203e400184e901462b5c00180a5084a1f948ee848b014203e427480a302de04ec0108025017e014c06893291c0503e60018021004a07541ea822a80a7122c00180a109d204ec0528021009a00940ea85df00a608ac68f86131fc2031c9d492110a761ddc80c8a61157102860528425000600940ea8451080e03e4148813901421de43f7835326fa4c4c8dc926102120c840ff809501d60864205818c8143029407c82910272000c010802503aa08ac050921d0147029421280030fca0b3c2b591dd0cee184c010804d004a075422883e50892175c9cb85a90a7610cc56380a30902031c74190e5091d03e6050800302e602942128003013e0b2c07c86dd0602189407a418d9ea21eda0b9ce1904aa04c2050c003014a008401281d5080e0284148822b0c2605cc3f587e50efa0d4c9be93b7021105ce0c680a5052204e409d8003004200940ea822b0c260ba41f08847084a0b3c9ef856b14e605cc9d4853b03960f1c995840b1ede070c159821d15fe0e7a0e5c40702120dd46ae8d5682e7000c052834702e5063600183e1014a101c13f818d0fd61f943be835326fa042410793c6831b000c1f0827f08de029414881390276008401281d50456184c1a38847084a47749ef848b031a4ea429d8a6100bf47a402f418d814a000c0b9cfe10819028600182e9014a0134212808b02622b7c07c8625053e0f5c0508cf726fa4ea409d86e10ef214ec28487e525dd02960528003000e05cc0bbc24d182d05ce003800305d22e6a0b7c2ab00a71094029800307aa0b6430783d7059e4ea414f8aeb0eee4df209cc003004a075420891b481f30134001802d084200940ea845107ca11e48db933714f21fec7f086770d2605bc2af87ed0272063492440af82361fa2052c0071809028600191b50f061dec0f08421004a07540268f6d053e1042021cde10116334a003c007003709340014007a00e000c0508043200e02846ff80a1014a006c91c87fb1d1a39dc00340a5884238ca050d0cb0036009405080af20e2101c01285df022a089422480370006029409d813d021241640088fc302662a6c0be8471054e0bf42e3879a815f009405080f920e234ca052c5df0149028600d85df108e000c0128407015e160c0b9808902ee050c09e8dd70212028431a92d882ef00947ea841f20d6160c0018f471682184c30c849520de380a0b9c0891a3902be00d8003080e02bc0b98143027a04240bb87bb1c1105de2038003027a04240a1844908a210841748dd7162a1b520b9cd3300060ba404480f4815f000c05780290006021c3c087fd0efe3a3400d81730892211c0128037080e2d8c6f0861d1cee48e4670841f02ee04240d089631c6e38b48c1808108da124c84d82a6815f02bc00d4173800610840f082cb0c3a186416040af800634cc68e861d03c1029608a8003165e029405784e90052021c3bf8e8d05a63a42057cd3309d2029200dd0070035010e08a80ae8037000c0218115003602be1f08e3280370094176801a811b0504046401b815e006c71a80f985ba000a00dc025044a03e4077801a81f300942d9862b256e000c2038055021203260a0813d1a4d02be05780030192045400182dd19c503262748e34815f00941128407015e03bc064810881df12847f840c98326006a057c003004a16cc31592b7089202bc2748053080e01540848d331b360c8a02ac225006e015482c82fb214902be59780a5822a3a542108ce08087401c021408d827a34aa021c04301123782021c003011a010c11f8dfe8087000c21082e905961b7418080f5000600b401281d50085023600384490112334c1928e00811308fc001407da5ea39b200dc5b308920bcc046400786fe38ca001c0ef003601f404485ab0c2a000c22183ef000e2cbc5dc80c902e6214c7ed84a90ffa15ac22d408988fa000a03ed007000500c60b583ce8007006c00180ef165e11cc161400380622cbc6508b2f01de006c003819300720094561800319b60cdc652403181de006c049843e80372cbc6148b2f014a006c003819301f1006e07780310b562cbc052807d0036110c0038025200e12743e78a17083e15ac97e87fd011205ca018c47d00372cbc61480af003610b42de80a5000e064c01281d5165e10841ba808b193a00c429f81cb25e9006e21680a5165e001c0c980af003603e60588ca280370294597800703260ae40528b2f0036328c30e8c68803710840528007004a2cbc0f380f9017a128408e907712ca01a40c983a50c6a0ccc1ed8a31146a28bc4f084c909c228cc00d8a3c83cf10840528007165e101c21789b90c6a155c4da853f193103e607c845108421124052800703ce1b742ab81ed1e1247c20f6cb2f186d079e0c9863525b20736199817587b626b207cc025165e000a077c0a507cd030625590f6815f02940038193165e02bc2de8ca318520dd463e40af965e02940038193007230a42a582b908da11240408f73054e426c77e820c814b001c59780c107de029405780c980a632641dc8b72814b2cbc0128007032600e405280c11942110c0228c29158611bc0e6841f015e326497a87ff0ef64d1408a8bb9009a42c424e8c37130e0c52057c007032600e40128b2f158602bc060cb2f080e0b940648007165e03040298b731931) (ReplayFast.packedGroup 6 0x18242378284803311242d985db01a216045509071085e112415c81d5001e16cc2de8019054e0bc4321401985863bac74780188587086c72942c189b641aa00cc9bd133226fc4d486b10e26006215cc41f1faa035a10dc21b137909e622492c280b3034413c8058856f321c04a8e20837b10ac0de42b380ba10ac76c411188ce017410b842b00ce44ba02dc11100b6474c177426d94aa09b452b429d946a0a74504426984d20acc394872f13b10ace4d78721136100be013802f005a2ea2032c46700ce3b2403242ab9dd61ab400642338466398214cc98505260a7c4c6429793a6275c38689d4851b1cb438d89da80cb019489a830e851700dc6de4281935a0dac4ea426d8e1a2962108c21104da1cbc38e89da84df0d5c4ce426d93a61c644eb426993aa274c39289ac84bf2fd46b881011a39095e07c8e1484a73b5c1298a5b0e5e28e2037ca2500de287a129c7290e4e1c8451b42339c6e109c60d41d7a65e075c54b89ae846306fc62681c68457092463242218716380a10dc9bb0e1a26fa10bc69d1d09085610a834f246d08564ca8357134108464d689af0e2a26ca107c34f145508261ab834b1431014e0298c9081f303e45fe41ff94763b1452a87191469011e50d804683c3329460d82291c6d06e63c289830cae06e43908a44829316040f48efb056d043689585d481f3109c70440d1841e0784047820f01f20c7c086800f0b66052404892b7227a007c01f86130ad6035c0688975265a300a068c5b3227a15ac95b8613012200fc00f84a70f4e0c7c12980d104124cb46ed8cdf03fe389a0a4c00f041e03e46bd8148841f03e42d99320841308ec6f4420580962dca100c06314ea132420e41ff80960cba0fcc59b0c0d07ce0b88141009907b67c38e5283cf12b429141e1801e38fa086caa102190746746826523f1072e2158f80837b155c10d418d80ba2b9a00ec035003905ce75f92bc82df05c4119414f8a8614fc726410d821a003c0478149847637aa086c4a7001e472c08641398272367411e8da68273090c11d8dd6821b043462982491b4d04361228aac81f32a8407c4107848a331412a8cc281f3003c1fc8c8681d73b9c30440d188a6115c6724059844a00dc02c8630817702ec00b40a38dd23b4200bc449029a4122007c00f0706003c31585b3256e000c00b8c90809b150496f401780062dc2007c0171d6a0134007402582aa42a200bc04d0006101c051822d002e003c0aa8ebd0049028e8e5800e81433fbc648404d847e0132039c559163e037c08d84a10dba313a036caf315e2199a029c0951c5101360018df2803b02d400e401b80363852012c42f1555006e1998d5b1ad9005e6098b491be5003e0018c90800f08f46114003800609342038451000e1094001800f01423f9c010806d08ee0434051400f908e005c0018025080e01cc00d800f021201340a081491c3101362038025002e211c039800f02120134003800303aa0fac7f3400f82b6046c022844309522e5c2ac81972032003c2c2404d803601cc00b8025080e000c0038425009a014c1eb845108ee14ec4238cf11732438c7618e6925ea0422029c01b00e6000c0038855027609540298e188037006c03940a59ce2186473940738006001c00b8025080e01cc6ae83d88147042497c801680e741c46a840538006001c212802508a211e427c87fe8037005c85a8024800f006c0038c17002e41c401240178006093402980a5002e02840398e328143000c010804d084a00940ea845107ca1dfc3c187811d1a1fb40f9877b0ffa3a441a08f6d08f20a641104073802e014c00180a5004210940128451080e3f9c09d806d08ee0434084909f047e028c05080731c6e282c71a40738276112482d92c30da62d8c03940a380a63782036c00300420134212802503aa11441f287fb0ffe3a343f681f30ef60d048de401780a638cc0128003014a014c0108017084a11443c087fd08ee1dfc3f691b9095a11e4930804d0f061dec7b6806d0c26028c075832103fe083c00381d5165e101c068810901f20a4410c87b70f46041c05e812f1ec6456c14640f980a6005c67080a5084a1e043fe805304a6378491c8e3481a3000c0528425002e1e043fe8053004a07541f592f5247238d418f8e2c814714ec4238e3308921ba496c85d90a0a15ec5b180898b6e3c7a00bc053014a000c5978fe70112028c17080a5084a11440a7847908ee034429d84490276014c0528425000600942288407002e1ddc28587ed0dba46e493084ad0b2603e40b78109027214ec7b183f082df35740a08d22829f1ffc3bd801701a311245a94017814a10940268003004201b407e8f6d041e04ec0298025080e03440848017027333640a18cae802f3cf40bd800b002e06f41e6909481f31124418905b25862b54369807281a3014c052804d000e000c0a0814e814702840298e32814302940018fe70276109422884490dd202843bd87ff266a11da050c0a500063f9c09d8425004a101c0fc80a100a634ca044c0a500063f9c0298407014602246658dd70282050c08488271a2d028e05280031fce04ec029842508a2028c3bd87ff08ee14ec11f900b1bc5028e05280031fce04ec0298425004a2cbc20381f903a2022468b80a19aba1eec084405380060934052842500060284049809500060284274813b014a)) (q (ReplayFast.packedGroup 6 0xa0c129405b80de3964224806f00b6003c7b588270f76051406f8c67131231ec61a862500f215648b6848b23e1037e02d8827001e43e43dd814500de385c12a870b221e1eec70b814d089237f468d8619028627e42ac8fa513e21b4c38f827713dd01e60bd8f6b0842109c6428f79176d01be037815b0c3601e4377870b001e1eec70a83ab0522099c06f9121148223241488267031e28520adc15b00f237ca0adc05b0f7605162249046825b11a403186190a7a117c37788030ff62c0442487d30b26403420e843103cd0486580859302cd01e6007807900dd045e5be89d6814f0d941ae873480df029c02d800f022e003c7b5806e822f08fc08b8f6b18b9045e75a8ca2814f02ec02d800f0f76045c0908e01001e4584053824318ed029e02d84530a7a029a090c00305b6389208bc7bb001e38d40908da501ea045a090c4530a7a003c8b08ca300b6029e08a800f183200b4224870b084e48ec3fe87ff1b5a1f943bd8b9316fa0b3c371856b0556417c84480a70421045e75a8c6c8217003c71a40f1847e37c206fca15150e2842065ca951e3d030e52c8a87146901e622486ef0c3214f4385855914b23c3c7d2406f84a2328a02dd16100f2324403c800f0e16290c00684490e16016c64c853d1946186403740bb801e397a03cc70b148600341fc407784b6023a037c6ef0185016e68987011e1e03c2029c283050100f6142805b1be5003675a8053007a003401b8dbd0539014e0068037007a003c13c8f0f00f2014c08b86d30dd2056c5cb806f24f6061a037c0770421014e0298279001a01e401e800f1e1e037c78593810326003c0f584fd0a020b0403789d3133a27444e0812d0cd60c64065814480a709e401e800f051202ec037805281bf09e40068079001e3c3c108407981be3c6c03c40df806e191c7708eeb024101be1428c91047e37ca02dc61b1cbd003601e82790dd200340ad855901be046c16b8230801b09e401e800f05123c3c37482210dc61ba402d82ab04223c2c758800c80b71ba405d806f04223c6c7758299042a375a029c98d046e269a01ed07100a60b7413c803d20e2014c007810b00b60b52085d07105b2014e13c80530552003c787820080b70ef4112805b24420ac2037c2a90401014e13c86e30dd211240078f0f24fa0a94037905f0bae16d40ff810b1cf6065c02941ff8892175c2da905f24fa1b8c37486d3001e08a4085821d044639ec0cb81ff085e0a8c0088009234a43841714197883e0ae420a8ec9096e0c4a085c2af001a421483e82bf05c501be00782a50dd23c3c01e857b0176082470a8197055e042c1aa8501147601ba0cbc00f054a3c3c83e81970ab228ea104c0bb0af600f400782a524fa08a410482af0446065a05dc6e90da602ec3f04209801e49f4114857b007a0a94374907920fa065a0ffca2f14921c6452541978dc61ba40078f0f0ab207fc041806f07860b8c250819706c101be0378209041d09be13789ac85bb427416a405b877a0f3402d42d9a4fa0b560f08e60858325c44b7871512e50a9678d91111dc10a8e2d0821705aa1072114c619194638d41148c18853b380c7298003051f08fc64b40bb860e02ea090cfc10241016e112805b206d0a360018e52850b189430c8e0085071c1c38082f50c9e3c4a103c2c11fa906d62a89374814f029c0da81ea840315640f5c1eb051a274c38b89d683d7273c4e58715139107a689d9378816f159405b41c9884e07220f2c55706ed06761a3819c81a30a3c06841e386be36620e9c69d03c5067e224819e82cf11a4100408188920202093c57b03a503ae22f85f281a3059c541405f8b7a192202cd13b0611015618b8b7e80330c2c18382850545003e00c86dd01a23ad40689071001e2a8416c801901a21ba402a805f0595015618f800f15420064374844900aa416c165405595420064369812710461ba42e680eb00aa23241724055801e2a8400c86d3024e208c2e680d10dd207940f4805901de015202fc46f0b6618ac13f805e80b3034411280370c56049c0078aa105b200642b580eb231e0dcc0f782070c1201645ac921905c107960f282a50c11049e0688eb5001e2a84093844920b6006437482ca80f300dc7758ee121b60ce403c4127803216cc2e882f3024d07a615c82b6824f003c55080190b9a034414181271e3607a416e8eb505d23b9410a8e0e824f2a8400780190b9a0a0c06885b303d61ba417790af0a0237ac7298127053a08f404142ef8dd217342c082e906520a646f542e984223874701825519190b96773834885bb1ba400c41eb9dc23bb417b82f5231e07aa141c01901a20b7414142e196b22dac5b78b0f156600b45c542dd8b9a49f2141c0d10b0615ac550800f05720a0c71f8c0d1c8e38840e48d848507003c55080d10b063ad414142d9908e2da2075c303072e0e4c075401995020062141c2b905060ada00cc0d11d6a0062169cde70a7a37a213cc44914d1049e3128e3e8033003c5508279003214ec5ff82ca803311240078aa104f216cc2ed8e53003246443d28deb024e15641ed82f101a211242d985db0b062a84007870305a636ac10d42d3847e3952093c2f1138500662d9800f1542112406885db1ca616048c88019024e0bc40eb42cb8586375c11f8c70824f00dc3238f130bba049c84842c3847a092463141eb83d6) (ReplayFast.packedGroup 6 0x5d201cc0010c4a14f402d8109018e013c06386ef00b6042402880010c4a14f401c870b001e032c0728a4701e60eac65b826b10f22f54215838701d7200c3fd88490fa603aa079c29107b603ca072c44d0e162df452c40cb8522016c385800f19722c3413580c507b60c4452091211421031e02d8079801e3652028c0010c4a114c02d800f00a2258c401884900f21bbc0e240a7889200b48da813b2592175203cc62505220ec403c80030a7a003c11f8c8b014e059c0078864814f1c2c5ff80e480f314f4385800f139226b416483db150e2de4374829713ae25dc265852113890146312853d0212014411f804f18910146312870b047e312460e86ef04d6275c890898c809f04841c3400180b61c2c00780510892032c000804f00f2029c061c00f1c01029e52386ef07b60ccc5be8a4080f3003c6ba8a471bae11243858b7d014d013e385800f18da30fc3778079009e114c29e800308f60484631404f987e08046104001889245fc02d80510196030c000804f022e0662027c00f042a3122000c0c301961124229805b00721c2c007800123963ab45be810b0dde031c086804f075a05cc5208f2d13ca06540a2404f8a7a1bbc52c804f178632b421381011496138c4f2404f8a7a05c40278ae314f904368e5809125b20314086801f0ad62a1499640c78dde3ab48e580390212043406380a78a7a114c23d86ef10061fd40538144818f114c65b8bd519f6009c213807f236e031c0a2c15513f1043695b8091018a10f4004821682173ab48e5844908a614f4085847b0ffa1fec40287e51d1a1ebc0a28187075a065c5e3810d1965065e0b890ed009a04fc5e8418799ba43b46004145812205a400f81f2821732fc682814517b9000606180cb00a2016c0078117000101e629e870b00f10006229853d189230b423d8b5d02e21ff440280490002012c3f287af177a042c63b83ad009a06ac09d813f01fa30ec1e480351d7e2b6405a815b864e479484b410b82ae07ca061c0cb00a2016c01c870b001e042c37780c318c235a459980d1018a0f6c19980f39482419c9138f90818b4adc0b491651d4d030e007805b00a2042c0658449018602c48bf84530a7a065c63c40c3801e016c29e805102161bbc065844900721c2c06191cb1d5a2df452c80c501e6056c1d6817302d64bb20adccd917f2348c0b881011402279475f93ca81e74adc04892d902d23a9c21e85b70b6a00240e984d500063c7c20b8b58818b3ab43778449007204245868cfd02aa03b47b090ad13f2061c09981371d7e0e6c76e8191144e03cc06289e481871bbc229853d0e163094620817102b631bc1d680c302e62a1c91389fc82e728040b98a4082b74adc2d48271253203da065c05100b6003c30c810b007a1864224853d0e16003c0ad80cb22fe066604984530a7a003c0ec923b0392079c402856b18ee1ebc1d68ad91876043608091ce8197003c385853d0c32056c01c8199239607fc0658c19039215ac2ea85011ec20432065d1cb256e4b640b485b70b6a15ac75381c9019507fe1a68ead23961864229853d03fe2f1c6598cdd2476040409f83ad1f5907fe8e586190a7a05c45718c188333003c30c8ca282b711240848c4923962f7c7568d05028a32fc2348a470bf5051621383e3009648cc1508155215a359a085c44922fe3202072c3db066628d2068c53d139101e652c80c30e0e419c54387011e1e0eb41d383a3145a1abc12989ff03320cf400189e30fb2134c26f881514a22144526405188a614f402d800f0216014403c802d01ca051410a81a1000611ec0a0813d0242375c59c80d11a31051601681fe81cb00b404984530a7a003c08a80e5016208540d0847b028a050409e812117f6056c692419788f6048623480630dde114c29e820e81cb00b42298121028a0de40a0808d01ca056e8fe81c8824305140cb407980a2042c229853d001e01e46f286ef000611ec6ed87fb00c611a4104407988a614f402d870b001e045403c86ef0162085423d87fd0ff61e043e98f5b024208840318469025a056c58042219c0e300c10ec1411fcd04860588449001e2df452c812116b2034469642158dde114c29e810900c611a423d820f8ff608260968b010fa6056e13185931d6e477c20e40799b022d94603802102b60de2028c10b00b6003c03c803d0c32114c29e870b001e045402881e7022a114c29e800f041205048da87810ffa48ec60c42098006024c22484531c260394234923b0ffa0c5487f41e7822a003c96c856b03923062028cbdf084e48ec3fe81e71725013e229853d08f61fec3e98e8d00061bbc3858b5d02e2013c0288a0123f214942938ebf257a09d427a86950962290440d83af0fa90516016847b06f21ff409d87e503e5042e02d810b022e0512100c1711545045e37784490e16003c08b418fa5a240320a2c53d001e05140c741ff968e35d41bc8141027a375c0688d20828b00b4229853d001e365423d83790ffa1fec09d81410fca3a340f9808d19ba43b4865814483e74b649638ea683cf1ba40cbc2491af9063e2298d8119c62d9423d8171091a056e0a0813d1c1a034469b410b80f2186402d800f1b2a042c0ad4145978e0514600415b99e6386c0a2c1f302822bd2085c61900b600e400792b70b6e16d45cf80df9e3e4c3a03cc619021501be52c8a871e1e)))) (q (q (q (ReplayFast.packedGroup 6 0xa32069c0e30aaa034c0dac06b000606ec0da80e28377038c892806b047e03420dcc259190d06d68928dea8357115c86141a3a24a0342035ce6100d6038c2aa80d38246457a035cdf300d6038c14784490dba3e9a035cdf30356038c2a981232146143c0c98069192225ec1a3828900d606d41e581a301a6284c50889df0a920c7441491a70fbe0baa0dac2591cc506c60da8fa88357038c1e8806b9c0601ac73240e38086198c07141a988ae33ba071c1a901c632920d4c1170085065e2ae8d0a822f157405dc4490dba3e92032cdf50a7e04c40cb8de2808700640218dfe80a7000c01f91071bd5010e08b8043003207d47014043803237840328019017637cc6b8853f00a6010a019c033058d010e021817115c62fd20cec05d039506661028c20832f05c4571406f84be0662029c0650032380c0cb806f0176014a0cccd1d1ae205bc6694053832a290c02985571ae214fc59189c88177065c00c80bb1c05065e00c824b1bad06560018dea828b1a6c20d4117803203ce1268c68818b00dc079406f9be6006603780191c662cbc00c806f00ca045c311814504b2320c0628c40816b156c05a41879c0e050c6964145803201bc0a280bb04b2320a05ad201016a137c9c24167a2762d620a2c06f0032373208bc06f003238a203dc11726290066120837f00f600640a2824100ca305c213804b16e6364a00cc145048201ec032808b1626059c7398187164a0064078418788a6305c213887482e7009c5af41679ce602ec70c8255194101ee120837f00ca0514120816702e63e4c01b80f100ba10ac0c6807b1aa2364c650817d81fa05d629f816e82e73fbc06f41679f2606c2072c53f01c9056e0478251194104360018ce68033156c0af844b00320432079c0f3056505161208e5c822f01040a989c70655043616286610ca23eaa085c04121a503ce10f855b029a05e411383c102fa3c82072c1bb070d01be072824100de03c60018e4e81cb073c070c24101bf08fc65040d18006321a062c53f26a102ee2ad8161079602d4843920080df01bc72e40b58ab61b84070402b88d2018c9208a751526130426385610056080a037c06f03ea3982037c259192101ae12c8c9680cb37e41208e6880ab10a473f87d114ea1584820405388561b840de83c507760192028c4292332033c7548a7480570bfc260875b0d7e0a9a014c029002a02ec377802b0a82362c01cd2f9000100ae007870b1e1e273a014c001093a3d2a00ac00f0e1600ac7878055002a00a437483db135a08441998eeb04de35e2015c055002a1c2c007802b00520f6c385805304d100ae000849d261d005629e800f00aa0054377806f00021c2c803802b001e275c3838a8722420ad200ac055002a000402880d10a0200ac75e800f00710146007800100aa114c29e870b13920144035870b0a7a114c4e4829700a312742228051099613842bf87d107fe3c4c004801f0a1a0bdc001813b20ca0de420d8c8a80ab00a400a80010e16003c5988619001e2e7c6ca884707de1c2c24e83630006394406790dd220e040c2bc857f1aa60c4c09f8469009a1002014c0290dde14f402a406f8e1601ba02ac6190e16003c02a8f0f13ad015630c800f1392000c00084450e1601544eb806b950e09a202ac2831dd6139426b84e100a2132c51389e5149e292c3238a53141e01ac02a405189ae13841fe4039833a36b463b40298ab2005400084450e16003c5be8eab1c36328c0f5820700ed005600a8001088a1c2c0078b7d0a7a211c37492b725b203142bf849d052e1a5c26584e1213612240058f3a802b003c30c8b9f00a10006385800f00b60004014804f002a396c6c48df10c360ec401c8e1707b605544f78ead027e350a027c029000200540788c8e802b00a402d870b009e02d430c8015039902d60008029009e016c385800f1bfa18941d88175002b00a402d8014806b05040654029965e000472c800100b6003c02780df1c2e00a473580e50276050409f8c35016a2b6498a816b0ad6186422a8e17075a150c00181af190a20143d781ab01fa031c5db8115006a017475f815a818f009c06340e58002013c00780df1c2e00a42a183ad1cd6032c00181af190a20143d781ad035203f40b59315186a04045db842b00ba43441218c5680530eb42a18c7b1c5e05040d781a1100a00a43d78d311a124baa06fca430dd24adc96c930f00a2190c2db85b503a61a6c6d5841500062dba028ca4300a1032e01681a0818f109c99640c58dd209b434b808788921ba41b492b6809f016c6c78001804a000201cc6e90976031434b80c68003013c01c800100b61c2c04386ef002a38541ed833308921c2c0078b7d1482186c11540c78e160bec183869907ba06e200acbff261e1c2c26b85650dd211240078b7d00a200540dc4087801e37dc5c28b87192a25ec028c4490dd24c3c0ab92b70baa4cfc344909a809f11248bf805b000200e40278c9100a22dc2036c4ad0b26106a028d19d00da290c96c92b70b6e16d402880b1261e36ac0e98f1f24822daa036c05125b24adc2da85b70dd211246488ce9010e04ec09e8ea7267e1284344806c810f05c422f802d010e1dfc74690c080a34adc2da85b71486003c5c380de809f0004714404d82e243b486a804c8073016c6c58001800200e41d880510c4a0a4402d870b148e) (ReplayFast.packedGroup 6 0x1f3c004801f0206051459480a90afe15e4885853b06261b4c268813b06f2184c0b081f4809b110c53b8bbb0852441c24e80cf1faa040c5d6910b04861b4c9858bae807f16c49dd403b801a04aa011cba7042a2ef2006ca43001a008c007803b007e03cc7568003009a0e0466f404d9a5a01345378108809b012c5ac844b020205541c48e1f0a7e435c5ae813f0c3e381c53f8e26807f00fc223800f0122127480781551f961434856838c8077008c007800d039e38cc0068023039e4a745218ce114de012c6bf8b63264205642dc8e2d02322d7430f8e3680470034011803b1d56112c8ce8ead1d663dac08480031c0e34b46d78101027e0b340aa895e8077003453d8023801a013475580230006337a011c44b000638940568e23007634b406b9161021204040119274815b000c2258155215a091c6d7404d801a290c0e7804d015a38d401d8a6f19c205540ac8d7f01b204040e9878f0f223a343bd87ad0ff62d4471681710a7e069c09f81af046638cc5b181a11c1103660258d351a62067c69c861916b901360e78ce10896115c537804d1b022d940718f991d1a1fec1ef8e3b0aae05540ac811901b242b47568e2f0ca238346dc8d370a7e0b9c09f89ea809b29bc025844b0c2a055485681590226112c0aa90ad009905660aa80ed0896119425c854b045e3e247b9911903e1044e5ae81d8807700ec0b280911ebe42b40f38e18809b091c6af400d809a0034089800f0ad9044e026800d0226000c007824d1c9d044e24e8443001e119c21480cf220e1f3c00484190b3643f4007930b169d01360068c7d009a4a74068404d81a2110c0078467009a21348838429019e127400480450832166c87e8ca11852012c64c8c4716ba187c2274067985232641028c46809b290c233800f220e10a40678559001201140338ec9083216442cd902b21fa080c3ce81b70226471c7fe85f703ae07aa006ca43009a003463e80031c4238d416d816702b106863178557010d059e22484690006059c0108d7f01da0a9c2da85b721363c7c37191831ba604ec0d08e3681d7112423480ea82b335fc0388e3281d70edc15385b50a9612e478f918322f100360268c7d001a33840018d7f0ada388422480eb25a6050409e8e09134a34ca075c16b02e20aec71640e382d605c415d8e2e80e7152c950400d809a38d4521804d18fa15b4670855917fe09142ac8003011e06f47f3813b01c6427c5f6800d01d6107c12b807302b103ae309804b08aa008493585a50ff603f474690d9037d0136026823701a2000c97c82531ca241c408480030042097c075813d034207b212fc003011e201c12d8e0e84a704240018e51000601c4727423780a20132104c4550c320de2066c62f01990136026819101a2000c1fc90711c9d064612680d0809b213402640fb9b6247da069c17f270d013602680d101f60434069804b00064be40848d9b16e62d7420f86151eba350207dc00319ce0344001804b01f64be40848d9b16e6107c7ae8d3c81f7000c7249071048a36ea026ca43009a09345218443093a441c21480cf0f9e002c00481030322307c97c825d01f6308a0c8c4290f9e02941238c56814b10a424e91070206002400580cf08864be407d92f9009640740528c77189230ec29f8236814b012c30a820880ef12748838429019e156408180a8809b013430980770886058424e81910149051634e814483231b847ec4161a56e4b6421e857f02c2441c21481031d92426a03bc04d093a441c21480cf008a040c0c88e1900ee32820c8c6130152155c0f98077002905861348494802b184c64c801519490136026844302c212748838429019e002c004810301f7055c9858133026e0e6c0c8830d01f61b5c2b0841a82c3058424e91070852033c768855904d501360268e1904a6407497c8af904bd094e12185cf18b50136026824b893a41ac3c440a9893a1114054918d2215013622292f9093a441c06791830016092c129852d0a1a04ec6238c73193230a40268ca484a7094c4e4426b8152406400488210dcd09a61fd8ec884bf364c7348aef19e1094e2e6850484970e94622853d189508de080813f21ad08d60e98c288463329429e8c9884034c24100422b835e1864090422998da0484633422788524aca111c00f1bfd08862878b5d043f184c30f8042818b115c06242178006303210acbbb00e22eaa108c00f182d07d60fa8bfc841f0d1436182a684132d74623420783ea31ca030c3c702f608d403081130306004419f42019f7e3a2c0c241ff8ff63a340e941f58486023a0f9ce1d002a385a0f5c62d1949079e1218db683b3091c6d941d3809609c490741bd8efe3a348308ce0814311448f5405b8142000c02d81bd18d236d46f541bd87f2016c6f98003051637aa062c45519ad02866f9805b80b601ac2ad81bd0142031405d8632818b017402d806b1486119c10b80c4814308fc7f780d1047e02820e6c78d0916390a0d4c4530351072e1338cf2837b3fbc02d823f037a003c9b141bd80d6045c31941bb801e3942075c0031a79038629e80ea81a7000c723406b8c6e003c31a405ba00e038403580d300b506d61b6808e830f115c2298c2681e7000c71140e19fde03846ff80e101e5056e120815a81d703ac23d40e3a74a061a069c553024605fc0a681be80d7034c0da806b1b6a)) (q (ReplayFast.packedGroup 6 0x242138f8301d2318c0848d19192604f42e285431c0503a60078a4300b1038e0658e0281bb1124007800300160024213854f1742375c0a380dd18da34846f78c9302864c6424585050da601cc8ba82ba81bb153c22480030016002421380dd01c6318c64993971c061ff450540e388aa2e846eb854f0892109c07182bb02d63e643c6939718d1038e1248c2081bb002c5d08dd700060614161846d001e46641d0828704164db2044c45708a6077a03ec635009d01be2df80c680cf11542298dfc803f070c00f81c680172cbc005405f8c5e1b7468085570bb2302c282856301110146225815522461024285404d88d217ea005c00b0012009c2138a4300a2003c224805f009a000c033845900de053c91d87fd0f021f941fa83f7091615ac06891b51eb604ec0a093eb21723492037c00f08b2000c31780d9190a2acc0e4856b19b5019e026805f001e11a403380dd00fa0d7c037808d8892003c213923b0ffa2e4c3c086e9236a0c54046407d884e01f41158035035e385c80987fc80fb009c21380e30ffa01f2071c7810fca46d41fa83f702760504245856b27d6387206ec00f0c5e036422a806f88a639aa033c04d00be003c0338ca3001e26241d2923b002a32640908ca480cf017c026913b19b615ac0e48c98809b017c007842707de0134084806f0006019c21780dd1cae392c29e83ec81bb109c007845900ce000c22480bf08f21ff45c986e9208d02fe30c8e5280df013406e8108809b003c16d8d9500be02fc02682db084e365c50586190ffa0484124806f17250136007862f009a036422a84531b21036636e84271a1614ec760923a817f003c02f8427017e00544c4847905b631146248121189502fe623804d80c644ec00781810306013202fc449001e109c23682a700be324c2a58081041a3dcc84d405f81a2003c02cd13b01d501460058009004e109c028805f000601640c88e4919124bd43fe87810fca46d47ad813b028234fc70c80bf1ac90166004800b00a2017c2138059194239a497a87fd0f0246d47ad81411c32354401387e527be4fc202cc42714860934038805901b2072497a853f194615ac5938805186e09fc80b87af02023adc0f4816b14e6069c09f8c7280b3009c21380d903924bd459387fd0fca0fd4245805880bf017c078805f0212093406e40d9849a326202fc05f05b6364a05ac12d1415017e1268469133e311a028c00300a206447274051959a002e0048051016a002c02f80d9004e109c67592f50ffa1f941fa8359091605549818f610a5a2e5206cd1611979017e0048051016a002c59e805f07de036491181c881b333b41238cc680bf3e8c65e400b80a2002402f842700160d645ff87e70a761ffc919405f816a014400480d91d5a2cf4213802700be04045a8924d0ef214ec1ad405f8096109c5b98d4f00be344206cc051167a01447d183711b25002e22581552246002c099912b02d6142c29d8ae2816b02d4521805102b2043205ac009016a0142067c46b1ee60e2205aca4314de009c21380b508ae1de43c687fd21663e64919819b02b2042205ac027084e1f941fa848b26ed02a6225815f1e9a2c84342854f08d60bcc7b981b1065901460048427012a0142043c53f053501be3748e1680cf18bc0cb4051985201bc004842700ce01bc0048a4300a216f40548187084e021c00a81ff08f1021e2ac83d30c5e4e740438f15040d01460018009084e0fbc15b8009019e02a4004806f004e061c0678ca3084e290c5608abd016a08c40289232816b009c55e8ac1084e02d40b58f990f1a1f942df83f6816b18b41e98ac308ce15640a6817901da4e1c0e080b5024a3a2c13e8ad31fbe1832067c077194101be0048427012a01bc61440cd866a4412037c06f001202a4001842707de0adc22b8027084e0fbc65082bb02d63e643c68e8d0fca1fec1fa8a0b0916460c0f040ad83f6282a054cca1014b003c651409188ae009c213817300fe4c5c06391b7064219dc10c916b0f6218f43e6406f849a30a4048800300de0024126842707de328c62382b700e60aec37c816b03c2150c5714091849a30a4001806f00120934013842707de290c22b837103aa328c5608abd15860adc23581fb08f2184c30f81e10df20c148b386db0da212f43338fa903f101de2d5861508aa109c97e880310921a443fd8e8d048e012c0b9807f262e464c7cc80e9064209d413987ca80df0024126842725fa1fec746823480bf115c21385730f7a27343f187e71d1a1ffc9ee4053a162123a028c24703f5013617b82f90aba1aac066401f82d603f49214009803e00245fa4045827605a419981ac803f007c0048de0803f007c0048052803f002400f8195001e37fc2e7805e803f007c00480510329007e00480530012007c6698223000637ac025800f109a37e411092f91ae1007e0048cd3009a0024001801f008a02948838090803f013400480030152007c0528a431bfe37e480e80771ae214fc03740a9801231a2052c24d0006290c63180a518cd0136004804c812341c46f6404d800621346f5401f848a3672006c0490a3d00260068c05001a085c0e7800d003e2ee42e7800f08ce110c2149107093a033c00484190b3643f4047825b26162ff201dcc1704c22ff200fc00d003e01445e2401f9486003422b803b009a10a4883849d019e) (ReplayFast.packedGroup 6 0x385c0218009005e2f0c0b880f70f1a3a343c087fb236a06bc09d819f1c3900be2248e170a7e11541f78469062a2f2c5e480f90b89008e52180090016007c021800d17b2008c0178bc504922ef45dd8bb7006b18540b8811f12c500be60c8071182d008e5ec8023049229dc5de8ba7176e05c407b8e8d0ff6090c0d78044804711245ec913b08d20a9c2da85b700462ef45db822b070a2efa011cbd91832112423482a70b6e16d489d80351e3e3b7a006c043003e002c0048a43001a2ebc029914e801b013c0118053178a115c03982bb0dda3a2c0b590ef005e01640068bbd177609c407b861522123fe2006c095001a06aa02cc141027e2ea2029c449045e16d4232807301da020434c83128047024c02c8022809f2eac1248bd480972ecc1268c0e804705dc0114043803e002c0218a6f006205340078449213e411c0d4804b1c2e2f0c6008e1d010616c41388619031d012e1248bb8808b2efc78a8bac8087153c0a6817f01a63a2c201853522da3e942639381259500c60958c16803f2fd4005c00b0012009c21383ef0062022c00f80430112013c032821f018e46dc23c86770ae61fec3ff8e8d0ef6019c04f8ead008a012c98b817300fe3e648c981fd064208643d887b30f9a3c3431f8053161101161f78089084e019410f8479100a1ebc06385730116077465a806f1956021c022406780120fbc00580310086013c1268064809f00241f7800b0062010c044801f1c06022c213804f02be019c10f80c708f215cc3fd8e8d00de012c98b817300fe3e648c981fd064208643d887cd167a2c6a037d04f1985019e0af844b004e109c1f781311bf614f491987fd0fca422c1fa404f80120fbc00580310086022400f8427009e087c06384790ae61fec746806700964c5c0b9807f1f32464c0fe8321043201bc3d8406781160934610404f87de0224701842718d604c45a28b431bf614f487392328087002c00480311486010c2a580cf009d010e2a58009001600c400f8e030086019c30f806b1392150c6b8406f8f9a09345544067884e0fbc63581311ae6115c6d885432475010e005801f1c060024018808b1bfe187c5f68003199a028459b8b3500dd007e00580090062009c21383ef0e16007c03380890086184c2c591b680cf007c2258a430a9a01dc033846b22ce0bcc7b984870b7205540f840778a9a007c2258a430a0a1b6c033846b05e63dcc0d84067803e002c0048031009f290c0ac8076803f002c00480310116007c3858027084e0fbc02780890086027c30991b708f2031c24587fd0f0246d409d8067068e1b8428487550e861d6403285c3136227742b389d880cb35cc0328dfa809f013c8b3800b09720652033cdd7049a05046b9404f8012002c01880670116007c21383ef009e02e407d824d1ae5007e385800b001200c4013842707de156c00f807d0112010c3099113236d01f6225808b004e109c5218b2105a2122c05480c5017246da00fc55b0e16002c00480310116009c21383ef00fa02240218613236e11e424587fd0f0202443a8808d003e013a048c509011b04ec8da8c6880fb0f44004800b0062156c045842707de031403b80b908f21fec791910d009d01de04580031bda333403b8dee80cf022c6368c6b00ee3082027cc21049a04c2018c00b001202b4018800f009d00c600580310012003c0568067148e01f424592690fce1ffc91d853b00a101f601886dd08924c92027c3ef1c0618d4000404582020112018c00b001e02b40338009004e109c1f7807d0062027c0488e03009e184c8db80c7091615ac0468cc901e9027e6338199187d024636e842701b2184c76084788063003c03385bd084e0fbc1f18031022e380c027861308f21fec746808d1862308402581731f32483c15081fd01210236213861308f21ffc3bd87fb1d1a1ff43c080c70ad6009c8db848b013e46d409d9263227a375c122920b15d246f46554031801e019c21383ef017a368c701804f0c2611e43fd8e8d011a30840188f98811b109c063856b004e46dc2458449199245b498a853b02d606cc571902d0082041a03ec00b015a000c004842700fa318c6f4808d02124bd43fe8781236a2e4c0a086e91bad023600780031bde019c01384270ab202ec70182d30c3208248db813b09164c0a03ec00b001e02b40338009004e109c521913b08d2018c03e8a89011a1b742ab918309162a4c249849f019a46da046d19904c611a40078067004e109c70180b518da35d40f1808c816b003c0338619141602d48db82291ade122c01a930f1bad01f6005800f015a00241f78559017601f470140cd8626184c32d8652815b000c0058009148602b40668ead148e3ad46eb81590102042468c8d9d05ce04fc166815512d503360078027084e057c5908f7d213e122c0628e03007a46da056c00f0006002c004842701ba02b46368d751bde324c7018543019a031466b8db1247503360078b47148603aa056c0dd0892002c0048027084e290c07480f308ca033405682a7076e16d407181031c06150c0d7924d15c636c40808030820715348c18f731e3d038e6108cab192604f407140f38006109c631810901e63332066c00f019903ce6498db1035e380a066c44900e60aec4b284a1019902b60138427187e2c1c5848cb5192609140568e0281d3115400580dd0006))) (q (q (ReplayFast.packedGroup 6 0x1261388072802b007c03180090016001c02d800d044a00540018037108e4e7c6de841f20b202fc5ac91f700923fdc3fd87050559018e0168009000e016c0068225002a000c01b8457273e36f420f9059017e4f4c996401f800e007c02d800d00123ad4623401f801a002475a8007006e089427f8109086e4162009c00d0012001c112803720b23f0c2c0856b002607bc9cf841f0092115c224855901de4c6c77d8149055a21742e6826302d614140e6809c802b18bc8ad400d801a0fa400a400d8012007c00680c2803f002c004801f0c26018c000800d0892211c007805f1ce9018e0068062802b001c00491cb014a00361fc8009000e472c00f861d18d20034004801f000e472c0338014801b0fe40064063800e4494031405599320394634401f87f2007c00380092396029200fc3f9003d011686580c8803f001c00491cb003e115c03b847b0ff63a3402a9125003e011464c405580aa001a03bc0070012472c29f80d1224a3262021c1710dde010a037c00b000e14fc2a18e27224a38c2021cedb008501b60ab813480cf002442380658892017a023cdd9008d007e1fc801e80c7000c02cc1bb0011015600491cb01a1007e00f80070012472c6234023814a002200fc007003e002402d81230856005e98d8ab5002d007e0478023000e002402d91cb1caa024c98d8434803301e4004c06500c60164003912500aa006400f8e690012258a031c01f01e1016602a80070522016c0334055803e37fc00380550cbe007c6788055000e197c0318095083e01b41128059003e494402e91251da64344734817d1aa101b61fc806280cb0154003865f003e33c2031c03500c5016600380550cbe007c02c8065012a01b40378d9280e7001c30c80e080df4e84003406d803e364c003806500b2007c047931b04b63862032c06300ca019e00f8d9280cb3fbc0034063803e328202cc01f000e016c6b94055803e002c719405380163382027d125085606346fc90d102fa3472026c00b1bc1012e0a6901b0265007e126801e808b05c407b40438bda01b4293401f806a09045218c69000e0dc401b8225003e184c30a80d519460344233805d033a044421591af077e1bec86884cd0ec5007e0068023000e197c1b88225008632640c38ac318520344623817100ba10ac769853f08f6434461b87fb100a03f474687af034e04ec09f8c7301da03dc00f8ca280870dc40038123200a15645618ff72731008e01180359f26001a011c00b18f9007e15e819d0dae131c0ed400d800e3e4c0d180068017401c00340098ff605c40e840078016001c00482590019002e00f800b000e31f200fc01f0016001c00480030372003200fc00b000e002400685bd0045002e59e800a801b000c0068e4f003e3ad4005401f800e0024001800d047e321a006c00d003e073c021401f801a007c2e7800d000e00d40044043800e301201ac23f04762eb200fc007001208fc5d8400d801a073c00f40238b9e056a00fc0070012037c00380090522007c0078289001a10a47ea8b49045a25e413281ca803f0034011801f088e3aca00fc01f001a0154011c00d0b9e007c003815b0011007e0038009052200340078226801b00340038e32801b002c75a80070dfa0022005c00707660022003c00704820032003c0070016305a006c01f233a003200fc003003e002e00580230016090401a403b8942046c08580b280330a443098625003100d6003800b05220dfa018cb3d06e1007e003801f0095009e09e80ca800f001c0018c0d004a009a017c59326e6200a013c007177208fc00f4007801e109c0058003005e001c01d8109006a009c0188163167a0d646a08dc10fd60404109925e8063009c01a80070016000c0078e131d6a093c6e04027806a001c0058027084e115430e91b7018e122c2b58ea31d6a00c201ac007001600bc01a403b806a003c0018e5102be42bc0018291004e109c22a861d018e46dc2b5848b1d4604e201ac003004e109c0078c8b08aa18748db848b261e000c14882ca8063000c1488138800f00c45238007001e386c11e800a806300bc0528007805e002c1488027084e003c2de83e308aa187491c8879018e46dc3fe88030ad6122c33b88490062001c1a386e91d460a2454c8a9d04ce16c40e28601086626442af84810d6a0e72003c0071d6a00c40058879052206d2003c031001621e401780068063109c005861d004e11548db848b261e018c2348427001648e440188490c3a009c22a91b709160a44007823d0c02164c20e9183097218d40f9402f847e002a011c027084e115c01191f702e61fec14993ec80470a5414f878b1e55007e011800d003e002c0048a43005e2ee40bb8bb90892003c0168bd900be305429f8c1b261e12845e78c19027a0822017c00b1486014c0184023801a002c011815d250a0dc460b4023801a002c3dd8030801b002c001800d08960554856802317f6090c5f34023801a002c0118bfd02aa112c856821104ba023a011c00d089605548568043001600241f78a43005e2f8c01182471c3100be026844b02aa42b41f78023005e056401d825d17e22f0401a8bea8077090c5f7402f84862f4a011c44b02aa42b47b08133225604dc1cd834515da083a006c00d00162ee4007803a801b000c0058c0d0086002c0068bd900462ebc600914f0016) (ReplayFast.packedGroup 6 0xa026c00d01b5012e002800d01150126006911c808b00340354043801a019a020c00d00c500fe0068286807b00341ed4029801a010a013c00d045900762348004801b2cbc004800d013d006622480a0801b4674004800d001e0252006c005004e05ec006803f005d0036002802702f6055c0068019244a04542248bff0dd24c3c0c4849d09aa135c02e924126ce086c00e4027800a04540a88041087a11a401481f7007a16f4987913d004e12742b5813d00ba035c79c403f810a00fa020c00502ae3ef2006c005003211b40c5854b001a14da014c005005600a200ec00500320114058801c8033155c00c8040807b093401e403f800a00fc03c4041801202545218064807f01c4048403d80ee001201ac0ab000900460088004802b005468381411879005609f81431895004e523808c801700d4002800b2396197c01e400b806a00140208009001600d411f8005022a00fc00a400b806a0014020803500160234009849305da001418d811502ae2ffc0cf854b00d6000496c92b700fa43ea020c65f00b500de1cc805c801700d41218041006e001408a800a803f44ec00f4041800a045411e80148017092411e800a807b3aac02e4013a00e001401e80410026001408a900700de197c8c180491c05004e0029007022a0104037865f0892018c521846d2306004c153404980d60002020c23f014900f6007865f00b9001e01e800f00f218840214005800a001a01fd1cb048a002a013c073004e003c05880548033467402840178b6a16dc2e49394800b2cbc0024013841a012a006d10f026900160048095000a004c006854b012d004e8658005800a01fa006c005001a015c0498019094202b40208016801b004c03a84630126006401f84a11a1202b4020800d261e4fca006c08d2096096c0a0800c807f00640098075000a0124876878d0f261e043f2884919f2001401f8059093a41ac9879150807f00148da813b013a067c374804d014e184c01f40198ab200ec00c8bff013d00660028cf8802700140298019048a09240368012803301d42d88271000a014c02f809300324504122878d00261ee4030406d815e0232025c081213500160548091000a012c0174005813e3d6c3bf8e8d0f0e1db423182710b62026c04c816b000a08e419d806c809702a4048827100960256126807880eb02a4048404b801e024402584631e561e343c0855900ea01749058bff011901d6051824a8097012c01a805ba00e0172025c03500b6012c20f8074809715640919039156a2fdc521804a80ef02540588076802345740088200815b434c087849a8153003c018c079049a00c400440a59f260022050c2a70182069203dc4a90886039a030c07b02da43ba00bc245002d00a60a580608037143c01440038006006a04fc00316e1027600192a4812b000c73140918006397a046c0031c2902260018c94810f000c62140838006325a03fc0031a8901f60018b8880f3000c72e407780063902039c0031a8d01be0018ddc80cf000c6fb406380062cea02fc003182101760018e2880b3000c69740578006350a02ac0031a91014e0018bcc809f000c619404d8006352a024c00319fd01160018e668087000c6f940358006304a019c0031cb100be0018d8a805b000c730402b80062e02013c0031a75008e0018e3e803f000c5b5401d8006391200cc00317ad005e0018dc2802b000c6cf401380062fa2006c0031ac1002e0018c648013000c648400799d2000e0018009001e00d4651800d19e6001c08a823f1c01000e001823f0029000e00a84550012211c0078007002600b40058057022a016c5a08d71000637ac892842b08d237e494b853f0456380c00e8d1d027a0de42248613230600ac0f2400b80260054006800b19a604bc20f8017001a001c00a8cbd219632c409e80cb00ce33d200bc009000e048c00b4015800e3e4c00c861d000e005408a805b08aa311c0018c87224a10ac64c8a75005e258a00cc007002a045400c80330329006600383b5002b002400391cb001a30a2009c00700260454026401380a600360038023031a0034003802300ba007c21590d101fa449400980150012003c73581751aa5004e00380130522016c00a801880270054004800f1c02002422480130046001c006805d003e10ac868811d01fa449400a8847001e017c1af8e6b02de354a011c003002a0162009c015001a001c009805d08563a4c004800f0046001a009c003002a0024007800b1c4a37bc00981088047016c6ba401f803e010c006401f80460056013823f003e00540138003001a001c6f5805d009d009e00680270087001c01bc0372245009e00f8015000e03448928054803f010c00f8009001a001c11280150006211c224805f004e41dc76980450196394a013c0430126007c04a841f0012211c224800d00be001c00a8003004e017489290d101fa01240658619035e04f44018d4d109200fa024cd5502ea39b2013cd3d004e394a021c009108e002c224805f04f600540018009108e112402f806f003e001c22b847b0ffa200c3fd878110921f4c7ad90cb002a000c03784570016001c6968d3900ba449421580431a61007e00480072396115c423844900be034465291250856012464c4015803e005416f801502120034003805d0856051489284570012211c78a8d8f1b2e)) (q (ReplayFast.packedGroup 4 0x1ba489e850b0ad604ec01b40038002460c022400180020d1c009800f0006001c002823f0051001601480050106022400c80870016186c1338101131a25a40108049003d001e001802d002200e2001c0010aae2ffa000c0030326001c026800d000211242ab8d0d0926127c521909b0bb1001e0068001011a0014003800f0ec2155c83380470ec900360018193005202341d4803d0045001e007800c8007000c2ac802e800700042248fa5005d000636e802d000e023401483ab135a000400d86dd007a004401940018dba14040008e1d000a1564012803d000600544b640018dba152c27e85590002000c8358029007a002c00e8b4912f9008e4d680070059008617b82f5007d007e0348128803b01a401340178872005a00cc04f000b007c011801f000a00740108153163a0062010c04b203a017200fc02122b2007a010c05d0096009400fc00900520944047801f001e012c03d805c803f002c00f805d0096108c0108255011a1ba45c9877901fd008601d801f00ba012c2de802f0016108c0ea8021008600d494a85930b2a165c09380410f061dec3f3937d066240ec1678105081d0106020800b043a02dc0464035807600bc00587ef0fe61e043be821d06624f34046401fa16a0252006c00d0069001600f8004800f00340034003801a) (ReplayFast.packedGroup 1 0x1880010006155c02240038056000452180170892000c24e848b005200940048255011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29463 : (runProg 6 (evenMask 217) (s29463,get4 s29463 0) p29463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h72 h77 h85 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s29463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z5309,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,Z6837,Z1761,Z1761⟩,⟨Z2845,(R (R Z7683 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3988 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,Z5990,Z1193,Z1193⟩,⟨(R u57 Z2070 57),Z6999,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2976 121)⟩,⟨⟨Z576,Z4516,Z576,Z576⟩,⟨(R u91 Z1385 91),Z6226,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2371 110),(R (R Z7198 u52 52) u116 116),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3258⟩,⟨⟨Z755,(R (R Z4792 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1558 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,Z7451,Z2585,Z2585⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,Z5635,Z1021,Z1021⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,⟨Z2874,(R (R Z7737 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z345,Z4068,Z345,Z345⟩,⟨(R u22 Z1216 22),Z6045,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R (R Z7031 u52 52) u116 116),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z608,Z4584,Z608,Z608⟩,⟨(R u27 Z1402 27),(R (R Z6385 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z7236,Z2401,Z2401⟩,Z3275⟩,⟨⟨Z790,(R (R Z4838 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1597 91),(R (R Z6697 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u116 116),(R (R Z7508 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z5749,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),Z6936,(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,⟨(R u57 Z2923 57),(R Z7773 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z463,Z4244,Z463,Z463⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6087 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2250 108),Z7081,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z685,Z4664,Z685,Z685⟩,⟨Z1477,(R (R Z6480 u52 52) u116 116),Z1477,Z1477⟩,⟨Z2445,Z7263,Z2445,Z2445⟩,Z3297⟩,⟨⟨Z826,(R (R Z4872 u8 8) u72 72),Z826,Z826⟩,⟨Z1642,Z6734,Z1642,Z1642⟩,⟨(R u22 Z2768 22),Z7537,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1115 22),Z5870,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z1973 37),Z6972,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z509,Z4400,Z509,Z509⟩,⟨Z1355,Z6162,Z1355,Z1355⟩,⟨(R u108 Z2266 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u110 Z713 110),(R (R Z4737 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u22 Z1517 22),(R (R Z6554 u52 52) u116 116),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u121 Z2516 121),(R Z7403 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3314⟩,⟨⟨Z898,Z5008,Z898,Z898⟩,⟨Z1659,Z6794,Z1659,Z1659⟩,⟨Z2807,(R (R Z7648 u52 52) u116 116),Z2807,Z2807⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5399,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,Z6847,Z1773,Z1773⟩,⟨Z2854,(R (R Z7693 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R Z4008 u8 8) u72 72),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R Z1197 u85 85),Z6010,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2112 u109 109),Z7006,(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z589 u44 44),Z4532,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1390 91),Z6303,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2378 u109 109) 110),Z7203,(R u110 (R Z2378 u109 109) 110),(R u110 (R Z2378 u109 109) 110)⟩,Z3263⟩,⟨⟨(R u77 Z764 77),(R (R Z4816 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u27 Z1566 27),(R Z6628 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u116 116),(R Z7463 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5651,Z1032,Z1032⟩,⟨(R u108 Z1846 108),(R (R Z6897 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2887,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4088,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1236,Z6055,Z1236,Z1236⟩,⟨(R u110 Z2161 110),Z7035,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u108 Z3090 108)⟩,⟨⟨Z612,Z4600,Z612,Z612⟩,⟨(R u91 Z1422 91),Z6389,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,Z7245,Z2414,Z2414⟩,Z3279⟩,⟨⟨(R Z801 u8 8),(R (R Z4849 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,Z6714,Z1620,Z1620⟩,⟨Z2700,(R (R Z7518 u52 52) u116 116),Z2700,Z2700⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5783,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6944,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2928 57),Z7788,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z475,Z4272,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6091,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3179 u46 46)⟩,⟨⟨(R u77 Z699 77),Z4680,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1501,Z6494,Z1501,Z1501⟩,⟨(R Z2460 u44 44),(R Z7270 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3301⟩,⟨⟨Z830,(R (R Z4885 u8 8) u72 72),Z830,Z830⟩,⟨Z1647,Z6749,Z1647,Z1647⟩,⟨Z2781,(R (R Z7557 u52 52) u116 116),Z2781,Z2781⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1154,Z5886,Z1154,Z1154⟩,⟨(R u101 Z1997 101),(R (R Z6978 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2947 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4420,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1364 27),Z6187,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2270 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u110 Z717 110),(R (R Z4747 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1529,(R Z6570 u104 104),Z1529,Z1529⟩,⟨Z2537,Z7424,Z2537,Z2537⟩,Z3319⟩,⟨⟨Z924,Z5116,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6798 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2819,Z7655,Z2819,Z2819⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,Z5538,Z995,Z995⟩,⟨Z1796,(R Z6858 u104 104),Z1796,Z1796⟩,⟨Z2858,Z7702,Z2858,Z2858⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z4024 u8 8) u72 72),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R Z2141 u44 44),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z596,Z4552,Z596,Z596⟩,⟨Z1394,(R (R Z6333 u52 52) u116 116),Z1394,Z1394⟩,⟨Z2383,Z7210,Z2383,Z2383⟩,Z3267⟩,⟨⟨Z775,(R (R Z4824 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1580 91),Z6684,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u116 116),Z7481,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u116 116),Z5721,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1885 37),Z6905,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7762,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z429 u13 13),Z4120,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1250 u72 72) u86 86),Z6066,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2194 u44 44),(R (R Z7049 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4620,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1426 91),Z6449,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u109 109),Z7252,(R Z2429 u109 109),(R Z2429 u109 109)⟩,Z3283⟩,⟨⟨Z809,(R (R Z4857 u8 8) u72 72),Z809,Z809⟩,⟨Z1626,Z6721,Z1626,Z1626⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7523 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1107 22),Z5819,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u37 Z1959 37),Z6949,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),(R (R Z7792 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z484,Z4292,Z484,Z484⟩,⟨Z1330,Z6100,Z1330,Z1330⟩,⟨(R u108 Z2258 108),Z7113,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u77 Z703 77),Z4700,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1506,(R (R Z6519 u52 52) u116 116),Z1506,Z1506⟩,⟨(R u108 Z2467 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3305⟩,⟨⟨(R u65 Z859 65),(R (R Z4890 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1651,Z6762,Z1651,Z1651⟩,⟨Z2796,(R (R Z7563 u52 52) u116 116),Z2796,Z2796⟩,Z3577⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3879,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1164 21),Z5946,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2009 u104 104),Z6983,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2951 57),(R (R Z7849 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4444,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),(R Z6202 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2274 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3233⟩,⟨⟨Z733,(R (R Z4765 u8 8) u72 72),Z733,Z733⟩,⟨Z1538,(R (R Z6585 u52 52) u116 116),Z1538,Z1538⟩,⟨Z2558,(R (R Z7430 u52 52) u116 116),Z2558,Z2558⟩,Z3337⟩,⟨⟨(R Z931 u86 86),Z5174,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1726,Z6804,Z1726,Z1726⟩,⟨Z2830,(R Z7662 u104 104),Z2830,Z2830⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),Z5594,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1814,(R (R Z6879 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2867,(R (R Z7727 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4040 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1208,Z6029,Z1208,Z1208⟩,⟨(R u110 Z2148 110),(R (R Z7027 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z603,Z4568,Z603,Z603⟩,⟨(R u27 Z1398 27),Z6348,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z7229,Z2392,Z2392⟩,Z3271⟩,⟨⟨Z783,(R (R Z4828 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1590 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),Z7488,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5736,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z6914,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2917 57),Z7766,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4216,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1254,Z6082,Z1254,Z1254⟩,⟨(R u108 Z2201 108),Z7072,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z4648,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u91 Z1430 91),Z6460,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2434 u109 109),Z7256,(R Z2434 u109 109),(R Z2434 u109 109)⟩,Z3293⟩,⟨⟨Z819,(R (R Z4864 u8 8) u72 72),Z819,Z819⟩,⟨Z1635,(R (R Z6727 u52 52) u116 116),Z1635,Z1635⟩,⟨(R u101 Z2738 101),Z7529,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1111 22),Z5849,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u37 Z1969 37),(R (R Z6955 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z501,Z4380,Z501,Z501⟩,⟨Z1350,Z6136,Z1350,Z1350⟩,⟨(R u108 Z2262 108),Z7118,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3195⟩,⟨⟨Z709,Z4724,Z709,Z709⟩,⟨Z1512,Z6536,Z1512,Z1512⟩,⟨(R u110 (R u108 Z2474 108) 110),Z7291,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3310⟩,⟨⟨Z887,(R (R Z4901 u8 8) u72 72),Z887,Z887⟩,⟨Z1655,(R (R Z6789 u52 52) u116 116),Z1655,Z1655⟩,⟨(R Z2803 u86 86),Z7640,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3593⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3891,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1181,Z5958,Z1181,Z1181⟩,⟨(R (R Z2034 u8 8) u38 38),Z6992,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z555 91),Z4476,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2299 u13 13) u46 46),Z7188,(R (R Z2299 u13 13) u46 46),(R (R Z2299 u13 13) u46 46)⟩,Z3245⟩,⟨⟨(R u77 Z751 77),(R (R Z4785 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R Z1550 u86 86),Z6590,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2573,(R (R Z7440 u52 52) u116 116),Z2573,Z2573⟩,Z3352⟩,⟨⟨(R Z935 u86 86),Z5189,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1737 u38 38),Z6829,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2839,(R (R Z7678 u52 52) u116 116),Z2839,Z2839⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5366,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,Z6839,Z1762,Z1762⟩,⟨Z2850,(R (R Z7684 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3996 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,Z5994,Z1194,Z1194⟩,⟨(R u57 Z2074 57),Z7000,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R u91 Z1387 91),Z6232,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2374 110),Z7199,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3259⟩,⟨⟨Z758,(R (R Z4793 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1559 27),(R Z6618 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2586,Z7452,Z2586,Z2586⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,Z5637,Z1026,Z1026⟩,⟨Z1822,Z6890,Z1822,Z1822⟩,⟨Z2875,Z7738,Z2875,Z2875⟩⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,⟨(R Z1226 u8 8),Z6046,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2157 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u108 Z609 108),Z4588,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1403 27),(R (R Z6386 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z7238,Z2403,Z2403⟩,Z3276⟩,⟨⟨Z793,(R (R Z4839 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1598 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),Z7509,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5750,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6938 u104 104),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2925 57),(R Z7774 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z466,Z4252,Z466,Z466⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6088 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2251 108),Z7083,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z688,Z4668,Z688,Z688⟩,⟨(R u77 Z1483 77),Z6481,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2455,(R Z7267 u104 104),Z2455,Z2455⟩,Z3298⟩,⟨⟨(R Z827 u72 72),(R (R Z4876 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1643,Z6737,Z1643,Z1643⟩,⟨(R u22 Z2771 22),(R Z7541 u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5871,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6973,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),(R Z7815 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,Z4404,Z510,Z510⟩,⟨Z1356,Z6166,Z1356,Z1356⟩,⟨(R u108 Z2267 108),Z7135,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z714,(R (R Z4738 u8 8) u72 72),Z714,Z714⟩,⟨(R u22 Z1518 22),(R (R Z6556 u52 52) u116 116),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 Z2519 121),(R (R Z7407 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3315⟩,⟨⟨(R u22 Z901 22),Z5038,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6795,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2811,Z7649,Z2811,Z2811⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5402,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z6851,Z1786,Z1786⟩,⟨Z2855,Z7694,Z2855,Z2855⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4012 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z6013 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z7007,Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z590 u44 44),Z4536,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1391 91),Z6308,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2379 u109 109) 110),Z7204,(R u110 (R Z2379 u109 109) 110),(R u110 (R Z2379 u109 109) 110)⟩,Z3264⟩,⟨⟨(R u77 Z765 77),(R (R Z4819 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u27 Z1570 27),(R (R Z6673 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2590 u116 116),(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z5659,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1853 108),Z6898,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2889,(R Z7745 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4096,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1245,Z6058,Z1245,Z1245⟩,⟨(R u110 Z2162 110),Z7041,(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u77 Z645 77),Z4604,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1423 91),Z6390,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z7246,Z2418,Z2418⟩,Z3280⟩,⟨⟨(R Z802 u8 8),(R (R Z4852 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1621,Z6716,Z1621,Z1621⟩,⟨(R u37 Z2703 37),Z7519,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5785,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6945,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2929 57),Z7789,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,Z4276,Z478,Z478⟩,⟨Z1307,Z6094,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z7108,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3180⟩,⟨⟨(R u77 Z700 77),Z4684,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u22 Z1502 22),Z6498,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z7271 u104 104),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3302⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1648,Z6753,Z1648,Z1648⟩,⟨Z2784,Z7558,Z2784,Z2784⟩,Z3570⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,⟨Z1158,Z5918,Z1158,Z1158⟩,⟨(R u101 Z1998 101),Z6979,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),(R (R Z7844 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),Z6190,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2271 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3206⟩,⟨⟨Z724,(R (R Z4755 u8 8) u72 72),Z724,Z724⟩,⟨Z1530,(R Z6572 u104 104),Z1530,Z1530⟩,⟨Z2541,Z7425,Z2541,Z2541⟩,Z3321⟩,⟨⟨Z925,Z5120,Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6801,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,(R (R Z7656 u52 52) u116 116),Z2824,Z2824⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z5568,Z1001,Z1001⟩,⟨Z1808,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1808,Z1808⟩,⟨Z2859,Z7703,Z2859,Z2859⟩⟩,⟨⟨Z300,(R (R Z4028 u8 8) u72 72),Z300,Z300⟩,⟨(R u22 Z1202 22),Z6022,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z7013 u104 104),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z598 108),Z4556,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1395 27),(R (R Z6334 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2386,(R (R Z7211 u52 52) u116 116),Z2386,Z2386⟩,Z3268⟩,⟨⟨Z777,(R (R Z4825 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1584 91),(R (R Z6689 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R (R Z7483 u52 52) u116 116),Z2594,Z2594⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u116 116),Z5728,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6909 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7763 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z6068,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R Z2195 u44 44),Z7051,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z4624,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u91 Z1427 91),Z6456,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u109 109),(R (R Z7253 u52 52) u116 116),(R Z2430 u109 109),(R Z2430 u109 109)⟩,Z3284⟩,⟨⟨Z810,(R (R Z4858 u8 8) u72 72),Z810,Z810⟩,⟨Z1628,Z6722,Z1628,Z1628⟩,⟨(R u101 Z2729 101),Z7526,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1108 22),Z5834,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u37 Z1960 37),Z6950,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z488,Z4304,Z488,Z488⟩,⟨Z1344,Z6130,Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u110 (R u77 Z704 77) 110),Z4708,(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨Z1507,(R (R Z6520 u52 52) u116 116),Z1507,Z1507⟩,⟨(R u108 Z2468 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3306⟩,⟨⟨(R u65 Z866 65),(R (R Z4898 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1652,Z6779,Z1652,Z1652⟩,⟨Z2800,Z7564,Z2800,Z2800⟩,Z3578⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3880,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1167,Z5950,Z1167,Z1167⟩,⟨Z2028,(R (R Z6988 u52 52) u116 116),Z2028,Z2028⟩,⟨(R u57 Z2952 57),(R (R Z7850 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),(R Z6204 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2275 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3234⟩,⟨⟨Z742,(R (R Z4767 u8 8) u72 72),Z742,Z742⟩,⟨Z1539,(R (R Z6586 u52 52) u116 116),Z1539,Z1539⟩,⟨Z2560,Z7431,Z2560,Z2560⟩,Z3339⟩,⟨⟨(R Z932 u86 86),Z5175,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1733 u38 38),Z6818,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2831,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2831,Z2831⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1014 u52 52),Z5596,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1815,(R (R Z6880 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2868,(R (R Z7728 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4044 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1210,Z6030,Z1210,Z1210⟩,⟨(R u110 Z2150 110),Z7028,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z604 108),Z4572,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1399 27),Z6355,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2394,Z7233,Z2394,Z2394⟩,Z3272⟩,⟨⟨Z784,(R (R Z4833 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1591 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z7501,Z2632,Z2632⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5737,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u101 Z1894 101),Z6915,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2918 57),Z7768,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4220,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6084,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),Z7077,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨Z1447,(R Z6464 u104 104),Z1447,Z1447⟩,⟨Z2435,(R Z7257 u104 104),Z2435,Z2435⟩,Z3294⟩,⟨⟨Z822,(R (R Z4865 u8 8) u72 72),Z822,Z822⟩,⟨Z1636,Z6728,Z1636,Z1636⟩,⟨(R u101 Z2740 101),Z7534,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1112 22),Z5850,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z1970 37),Z6956,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),(R Z7810 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z506,Z4384,Z506,Z506⟩,⟨Z1351,(R (R Z6153 u52 52) u116 116),Z1351,Z1351⟩,⟨(R u108 Z2263 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u110 Z710 110),Z4728,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1513,(R Z6540 u104 104),Z1513,Z1513⟩,⟨(R u110 Z2477 110),Z7399,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3311⟩,⟨⟨(R u22 Z890 22),(R (R Z4902 u8 8) u72 72),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1656,Z6790,Z1656,Z1656⟩,⟨(R Z2804 u86 86),Z7643,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3613⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3976 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,Z5962,Z1182,Z1182⟩,⟨(R (R Z2035 u8 8) u38 38),Z6996,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2366 110),Z7191,(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3246⟩,⟨⟨(R u77 Z752 77),(R (R Z4787 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R Z1551 u86 86),Z6598,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2574,Z7441,Z2574,Z2574⟩,Z3353⟩,⟨⟨Z936,Z5191,Z936,Z936⟩,⟨Z1752,Z6830,Z1752,Z1752⟩,⟨Z2840,Z7679,Z2840,Z2840⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z5370,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,(R (R Z6844 u52 52) u116 116),Z1763,Z1763⟩,⟨Z2852,Z7685,Z2852,Z2852⟩⟩,⟨⟨Z247,(R (R Z4000 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1195 u85 85),Z5996,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2076 57),Z7004,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2978 121)⟩,⟨⟨Z582,Z4524,Z582,Z582⟩,⟨(R u91 Z1388 91),Z6293,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R Z2376 u109 109) 110),Z7200,(R u110 (R Z2376 u109 109) 110),(R u110 (R Z2376 u109 109) 110)⟩,Z3260⟩,⟨⟨Z759,(R (R Z4795 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1560 27),(R Z6622 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2587,(R (R Z7457 u52 52) u116 116),Z2587,Z2587⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5647,Z1027,Z1027⟩,⟨Z1825,Z6891,Z1825,Z1825⟩,⟨Z2879,Z7739,Z2879,Z2879⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4080,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1232,Z6047,Z1232,Z1232⟩,⟨(R u108 Z2158 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z610 108),Z4592,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1404 27),(R (R Z6387 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z7239,Z2406,Z2406⟩,Z3277⟩,⟨⟨Z796,(R (R Z4843 u8 8) u72 72),Z796,Z796⟩,⟨Z1606,(R (R Z6700 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2645 u116 116),Z7510,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5751,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u101 Z1937 101),Z6941,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2926 57),(R Z7775 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z471,Z4260,Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6089,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),Z7084,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3155 u109 109)⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z4672,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨(R Z1495 u85 85),Z6483,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R (R Z7268 u52 52) u104 104) u116 116),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3299⟩,⟨⟨(R Z828 u72 72),(R (R Z4879 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1645,(R (R Z6744 u52 52) u116 116),Z1645,Z1645⟩,⟨(R Z2774 u38 38),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1151 21),Z5872,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1995 101),(R Z6974 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2944 121),(R Z7816 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z511,Z4412,Z511,Z511⟩,⟨Z1357,Z6174,Z1357,Z1357⟩,⟨(R u108 Z2268 108),Z7140,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3202⟩,⟨⟨(R u110 Z715 110),(R (R Z4741 u8 8) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u22 Z1520 22),Z6564,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u121 Z2525 121),Z7408,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3316⟩,⟨⟨Z913,Z5053,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6796,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2813,Z7650,Z2813,Z2813⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5412,Z985,Z985⟩,⟨Z1787,(R (R Z6852 u52 52) u116 116),Z1787,Z1787⟩,⟨Z2856,Z7695,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R (R Z4016 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1199,(R (R Z6014 u52 52) u116 116),Z1199,Z1199⟩,⟨Z2137,Z7008,Z2137,Z2137⟩,(R u121 Z2982 121)⟩,⟨⟨Z592,Z4544,Z592,Z592⟩,⟨(R u91 Z1392 91),Z6312,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2380 u109 109) 110),Z7205,(R u110 (R Z2380 u109 109) 110),(R u110 (R Z2380 u109 109) 110)⟩,Z3265⟩,⟨⟨Z768,(R (R Z4822 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1571 27),(R (R Z6674 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2591 u116 116),(R Z7467 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u116 116),Z5689,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1859 108),Z6899,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2894,(R (R Z7759 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R Z352 u69 69),Z4100,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1248 u72 72) u86 86),Z6060,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2170,Z7042,Z2170,Z2170⟩,(R Z3100 u116 116)⟩,⟨⟨(R u77 Z647 77),Z4608,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1424 91),Z6391,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2426,Z7248,Z2426,Z2426⟩,Z3281⟩,⟨⟨(R Z803 u8 8),(R (R Z4855 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1622,Z6717,Z1622,Z1622⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7520,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5798,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1941 101),Z6947,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2930 121),Z7790,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z480,Z4280,Z480,Z480⟩,⟨Z1324,Z6096,Z1324,Z1324⟩,⟨(R u108 Z2256 108),Z7109,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z4688,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨Z1504,(R (R Z6517 u52 52) u116 116),Z1504,Z1504⟩,⟨(R u110 Z2464 110),(R (R Z7283 u52 52) u116 116),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3303⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4887 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1649,(R Z6756 u104 104),Z1649,Z1649⟩,⟨Z2790,(R (R Z7561 u52 52) u116 116),Z2790,Z2790⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3875,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1160 21),(R Z5922 u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1999 101),Z6980,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),(R (R Z7845 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4432,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1371 27),Z6192,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2272 108),Z7164,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3211⟩,⟨⟨Z729,(R (R Z4757 u8 8) u72 72),Z729,Z729⟩,⟨Z1533,Z6582,Z1533,Z1533⟩,⟨Z2547,(R Z7426 u104 104),Z2547,Z2547⟩,Z3326⟩,⟨⟨Z929,Z5127,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6802 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2827,Z7657,Z2827,Z2827⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z5583,Z1003,Z1003⟩,⟨Z1812,(R (R Z6874 u52 52) u116 116),Z1812,Z1812⟩,⟨Z2862,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4032 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u22 Z1205 22),Z6024,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u108 Z2145 108),(R Z7014 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z600 108),Z4560,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1396 27),(R (R Z6335 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,Z7212,Z2388,Z2388⟩,Z3269⟩,⟨⟨Z778,(R (R Z4826 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1585 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,(R (R Z7484 u52 52) u116 116),Z2606,Z2606⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z5734,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u101 Z1889 101),Z6912,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7764 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4180,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1252 u72 72),(R Z6070 u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2197 108),Z7070,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z4628,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u91 Z1428 91),Z6457,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2431 u109 109),Z7254,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3288⟩,⟨⟨Z813,(R (R Z4861 u8 8) u72 72),Z813,Z813⟩,⟨Z1629,(R Z6723 u104 104),Z1629,Z1629⟩,⟨(R u101 Z2732 101),(R (R Z7527 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1109 22),Z5847,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u37 Z1961 37),(R Z6951 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),Z7794,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z497,Z4308,Z497,Z497⟩,⟨Z1346,Z6132,Z1346,Z1346⟩,⟨(R u108 Z2260 108),Z7115,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3193⟩,⟨⟨(R u110 (R u77 Z706 77) 110),Z4716,(R u110 (R u77 Z706 77) 110),(R u110 (R u77 Z706 77) 110)⟩,⟨(R u22 Z1508 22),Z6525,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2471,(R (R Z7289 u52 52) u116 116),Z2471,Z2471⟩,Z3307⟩,⟨⟨Z883,(R (R Z4899 u8 8) u72 72),Z883,Z883⟩,⟨Z1653,Z6782,Z1653,Z1653⟩,⟨(R Z2801 u86 86),Z7633,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3579⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1168,Z5954,Z1168,Z1168⟩,⟨(R Z2032 u38 38),Z6989,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7851 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4464,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z6214,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),(R (R Z7169 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3236⟩,⟨⟨Z744,(R (R Z4771 u8 8) u72 72),Z744,Z744⟩,⟨Z1545,(R (R Z6587 u52 52) u116 116),Z1545,Z1545⟩,⟨Z2561,Z7432,Z2561,Z2561⟩,Z3341⟩,⟨⟨Z933,Z5177,Z933,Z933⟩,⟨(R Z1734 u38 38),(R (R Z6825 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2834,(R Z7664 u104 104),Z2834,Z2834⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1016,Z5604,Z1016,Z1016⟩,⟨Z1817,Z6886,Z1817,Z1817⟩,⟨Z2869,(R (R Z7729 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4048 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u22 Z1212 22),Z6031,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7029,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z606 108),Z4576,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1400 27),Z6357,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2395,(R (R Z7234 u52 52) u116 116),Z2395,Z2395⟩,Z3273⟩,⟨⟨Z787,(R (R Z4834 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1592 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7503,Z2639,Z2639⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5747,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 Z1896 101),Z6916,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2920 57),(R Z7771 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6085 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R (R Z7078 u52 52) u116 116),Z2207,Z2207⟩,(R u121 Z3138 121)⟩,⟨⟨Z682,Z4656,Z682,Z682⟩,⟨(R Z1470 u13 13),(R (R Z6477 u52 52) u116 116),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2443,(R (R Z7261 u52 52) u116 116),Z2443,Z2443⟩,Z3295⟩,⟨⟨(R Z824 u72 72),(R (R Z4866 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,Z6729,Z1640,Z1640⟩,⟨Z2753,(R (R Z7535 u52 52) u116 116),Z2753,Z2753⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1113 22),Z5851,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1971 37),Z6957,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨Z1353,(R (R Z6154 u52 52) u116 116),Z1353,Z1353⟩,⟨(R u108 Z2264 108),Z7126,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u110 Z3198 110)⟩,⟨⟨Z711,Z4732,Z711,Z711⟩,⟨(R u22 Z1514 22),Z6550,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u108 Z2480 108),Z7400,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3312⟩,⟨⟨(R u22 Z894 22),(R (R Z4903 u8 8) u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1657,Z6791,Z1657,Z1657⟩,⟨(R Z2805 u86 86),(R Z7644 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3616⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3980 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1183,Z5985,Z1183,Z1183⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6997 u52 52) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨(R u91 Z1383 91),Z6222,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2367 110),Z7192,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3251⟩,⟨⟨(R u77 Z753 77),(R (R Z4788 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R Z1552 u86 86),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2577,Z7442,Z2577,Z2577⟩,Z3359⟩,⟨⟨(R u27 Z941 27),Z5264,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,(R (R Z6835 u52 52) u116 116),Z1759,Z1759⟩,⟨Z2841,Z7680,Z2841,Z2841⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),Z5372,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z6846,Z1765,Z1765⟩,⟨Z2853,Z7688,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4004 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R Z6000 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z7005 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z588 u44 44),Z4528,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1389 91),Z6301,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 (R Z2377 u109 109) 110),Z7201,(R u110 (R Z2377 u109 109) 110),(R u110 (R Z2377 u109 109) 110)⟩,Z3262⟩,⟨⟨(R u77 Z761 77),(R (R Z4813 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u27 Z1565 27),(R Z6624 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u116 116),Z7460,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5649,Z1029,Z1029⟩,⟨Z1831,Z6896,Z1831,Z1831⟩,⟨(R Z2881 u52 52),Z7740,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4084,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1234,Z6048,Z1234,Z1234⟩,⟨(R u110 Z2160 110),Z7034,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u108 Z611 108),Z4596,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,(R (R Z7244 u52 52) u116 116),Z2407,Z2407⟩,Z3278⟩,⟨⟨(R Z799 u8 8),(R (R Z4845 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1616,Z6713,Z1616,Z1616⟩,⟨Z2646,Z7513,Z2646,Z2646⟩,Z3456⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5752,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u101 Z1938 101),(R (R Z6942 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2927 57),(R (R Z7787 u52 52) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z472,Z4264,Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6090,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),Z7090,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3158⟩,⟨⟨(R u77 Z698 77),Z4676,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1500,Z6488,Z1500,Z1500⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7269 u104 104),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3300⟩,⟨⟨(R Z829 u72 72),(R (R Z4884 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,Z6746,Z1646,Z1646⟩,⟨Z2780,(R Z7543 u104 104),Z2780,Z2780⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1152 21),Z5874,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1996 101),Z6977,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),(R Z7817 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4416,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1358,Z6185,Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u110 Z716 110),(R (R Z4744 u8 8) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1527,Z6568,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z7409,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩,⟨⟨Z918,Z5115,Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6797,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2815,(R Z7652 u104 104),Z2815,Z2815⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5414,Z989,Z989⟩,⟨Z1788,Z6853,Z1788,Z1788⟩,⟨Z2857,(R (R Z7701 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R (R Z4020 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R Z1200 u85 85),(R (R Z6016 u52 52) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z7011 u104 104),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z595 108),Z4548,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1393 91),Z6316,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z7207 u104 104),Z2382,Z2382⟩,Z3266⟩,⟨⟨Z770,(R (R Z4823 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1572 27),(R (R Z6676 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2592,(R (R Z7479 u52 52) u116 116),Z2592,Z2592⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u116 116),Z5713,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6900,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2900,Z7761,Z2900,Z2900⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨(R Z1249 u86 86),Z6062,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2193 u44 44),Z7043,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3105⟩,⟨⟨(R u77 Z656 77),Z4616,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1425 91),Z6392,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R Z7249 u104 104),Z2427,Z2427⟩,Z3282⟩,⟨⟨Z806,(R (R Z4856 u8 8) u72 72),Z806,Z806⟩,⟨Z1625,Z6720,Z1625,Z1625⟩,⟨(R u37 Z2714 37),Z7522,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1106 22),Z5813,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1958,Z6948,Z1958,Z1958⟩,⟨(R u121 Z2931 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,Z4288,Z481,Z481⟩,⟨Z1329,Z6098,Z1329,Z1329⟩,⟨(R u108 Z2257 108),(R Z7110 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3186⟩,⟨⟨(R u77 Z702 77),Z4692,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u22 Z1505 22),(R (R Z6518 u52 52) u116 116),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u110 Z2465 110),Z7284,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3304⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4888 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1650,(R (R Z6760 u52 52) u116 116),Z1650,Z1650⟩,⟨Z2791,(R (R Z7562 u52 52) u116 116),Z2791,Z2791⟩,Z3574⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3877,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1162 21),(R (R Z5938 u52 52) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2000 101),Z6982,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),Z7848,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4436,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1372 27),Z6194,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2273 108),Z7165,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3219⟩,⟨⟨Z732,(R (R Z4764 u8 8) u72 72),Z732,Z732⟩,⟨Z1536,Z6584,Z1536,Z1536⟩,⟨Z2551,Z7429,Z2551,Z2551⟩,Z3327⟩,⟨⟨(R Z930 u86 86),Z5144,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1712,Z6803,Z1712,Z1712⟩,⟨Z2829,Z7658,Z2829,Z2829⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,Z5587,Z1010,Z1010⟩,⟨Z1813,(R (R Z6878 u52 52) u116 116),Z1813,Z1813⟩,⟨Z2863,(R (R Z7723 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4036 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1206,Z6026,Z1206,Z1206⟩,⟨(R u108 Z2147 108),(R Z7015 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z602,Z4564,Z602,Z602⟩,⟨(R u27 Z1397 27),(R (R Z6336 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,Z7228,Z2389,Z2389⟩,Z3270⟩,⟨⟨Z781,(R (R Z4827 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1586 91),(R (R Z6691 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R (R Z7485 u52 52) u116 116),Z2613,Z2613⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5735,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1890 101),(R (R Z6913 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7765 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z6072 u104 104),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2198 108),Z7071,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z4640,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u91 Z1429 91),Z6459,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2432 u109 109),Z7255,(R Z2432 u109 109),(R Z2432 u109 109)⟩,Z3291⟩,⟨⟨Z815,(R (R Z4863 u8 8) u72 72),Z815,Z815⟩,⟨Z1634,Z6726,Z1634,Z1634⟩,⟨(R u101 Z2734 101),Z7528,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1110 22),Z5848,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1962 37),Z6954,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),Z7796,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z499,Z4372,Z499,Z499⟩,⟨Z1347,Z6134,Z1347,Z1347⟩,⟨(R u108 Z2261 108),Z7116,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u110 (R u77 Z707 77) 110),Z4720,(R u110 (R u77 Z707 77) 110),(R u110 (R u77 Z707 77) 110)⟩,⟨(R u22 Z1511 22),Z6534,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u110 (R u108 Z2473 108) 110),Z7290,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3308⟩,⟨⟨(R u22 Z884 22),(R (R Z4900 u8 8) u72 72),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1654,(R Z6785 u104 104),Z1654,Z1654⟩,⟨(R Z2802 u86 86),(R (R Z7639 u52 52) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3589⟩⟩,⟨⟨⟨Z187,Z3883,Z187,Z187⟩,⟨Z1180,Z5956,Z1180,Z1180⟩,⟨(R (R Z2033 u8 8) u38 38),Z6990,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z550 91),Z4468,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z7171,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3240⟩,⟨⟨(R Z747 u13 13),(R (R Z4780 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R Z1548 u86 86),(R (R Z6588 u52 52) u116 116),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2563 u52 52),Z7434,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3351⟩,⟨⟨(R Z934 u86 86),Z5187,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1735 u38 38),Z6827,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2837,(R Z7665 u104 104),Z2837,Z2837⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z1018,Z5634,Z1018,Z1018⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,⟨Z2873,Z7736,Z2873,Z2873⟩⟩,⟨⟨Z343,Z4052,Z343,Z343⟩,⟨(R u22 Z1214 22),Z6034,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7030,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3052⟩,⟨⟨(R u108 Z607 108),Z4580,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),(R Z6369 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,Z7235,Z2398,Z2398⟩,Z3274⟩,⟨⟨Z789,(R (R Z4837 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1596 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u116 116),(R Z7504 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z5748,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u101 Z1899 101),Z6934,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2921 57),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z460,Z4232,Z460,Z460⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6086 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z7080,Z2222,Z2222⟩,(R u121 Z3142 121)⟩,⟨⟨Z683,Z4660,Z683,Z683⟩,⟨(R u77 Z1476 77),(R (R Z6478 u52 52) u116 116),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2444,Z7262,Z2444,Z2444⟩,Z3296⟩,⟨⟨(R Z825 u72 72),(R (R Z4867 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,Z6730,Z1641,Z1641⟩,⟨(R u22 Z2766 22),Z7536,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1114 22),Z5869,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z1972 37),Z6958,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z508,Z4396,Z508,Z508⟩,⟨Z1354,Z6157,Z1354,Z1354⟩,⟨(R u108 Z2265 108),Z7128,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3199⟩,⟨⟨(R u110 Z712 110),(R (R Z4733 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u22 Z1515 22),Z6552,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u57 Z2490 57),Z7401,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨(R u22 Z896 22),Z4975,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1658,Z6792,Z1658,Z1658⟩,⟨Z2806,Z7647,Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨Z191,(R (R Z3984 u8 8) u72 72),Z191,Z191⟩,⟨Z1184,Z5986,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z6998,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2975 121)⟩,⟨⟨Z570,Z4512,Z570,Z570⟩,⟨(R u91 Z1384 91),Z6224,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2368 110),(R Z7194 u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3257⟩,⟨⟨(R u77 Z754 77),(R (R Z4789 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1554 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,(R (R Z7449 u52 52) u116 116),Z2584,Z2584⟩,Z3372⟩,⟨⟨(R u27 Z945 27),Z5294,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1760,Z6836,Z1760,Z1760⟩,⟨Z2843,(R (R Z7682 u52 52) u116 116),Z2843,Z2843⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29463 ok29463)
