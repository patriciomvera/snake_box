import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s15632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4697964558) (lf 57349) (lf 57349)) (lf 1482805) (lf 1153060609606975676) (lf 74770213355528)) (node (node (lf 11544002701) (lf 1062934181702877210) (lf 11544002701) (lf 11544002701)) (lf 11806492703664705601584) (lf 3195179) (lf 1112518860265586708)) (node (node (lf 12684861581) (lf 1062952873535307836) (lf 12684861581) (lf 12684861581)) (lf 134705812644005) (lf 3252619) (lf 846751500762988552)) (node (lf 90068884532267569981440010) (lf 62129856946225) (lf 837768494254080052) (lf 8707529812508821061644))) (node (node (node (lf 872488965) (lf 127550328717326) (lf 872488965) (lf 872488965)) (lf 1466519) (lf 70927023808577) (lf 76973800013836)) (node (node (lf 10182728842672787832836) (lf 1062939679261016100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1646665) (lf 3178821) (lf 90167335870500)) (node (lf 123158188490904) (lf 66528037642343) (lf 8412580074508629049372) (lf 6493947543058389352456)) (node (lf 59927477755949) (lf 2023603) (lf 1135012667536048192) (lf 9445471633052583362572))) (node (node (node (lf 738671712145571973) (lf 8707601874500905631764) (lf 738671712145571973) (lf 738671712145571973)) (lf 855787295844221082) (lf 3547567) (lf 84665818103822)) (node (node (lf 10268893333) (lf 846773490995822634) (lf 10268893333) (lf 10268893333)) (lf 117661972979858) (lf 3293515) (lf 96764405637168)) (node (lf 8412526037914533249156) (lf 128108474212521) (lf 1026937274548125736) (lf 1044909887320309768)) (node (lf 1062952877763625100) (lf 1040503) (lf 1144024264971518024) (lf 1062926485121712140))) (node (node (node (lf 110512261111941) (lf 8707709960891962720276) (lf 110512261111941) (lf 110512261111941)) (lf 139101174472885) (lf 3227925) (lf 135805256138766)) (node (node (lf 33537051025429) (lf 8707709976285125509168) (lf 33537051025429) (lf 33537051025429)) (lf 23354900508) (lf 3514795) (lf 630578715562180616)) (node (lf 128104447402121) (lf 13429788193594314408036) (lf 7379562415175108132908) (lf 74774173237256)) (node (lf 4362477609) (lf 8523849851) (lf 1144052858045317244) (lf 84665214124046)))) (node (node (node (node (lf 155655) (lf 140746078633998) (lf 155655) (lf 155655)) (lf 103915996881045) (lf 2089087) (lf 806225706286743560)) (node (node (lf 1006739465) (lf 792718204194914330) (lf 1006739465) (lf 1006739465)) (lf 12953559217) (lf 3326251) (lf 792718200235491354)) (node (node (lf 2080563215) (lf 127550731649094) (lf 2080563215) (lf 2080563215)) (lf 1099005867797004452) (lf 3473791) (lf 74774172778504)) (node (lf 26941055131661) (lf 70926084186217) (lf 1135006070466281524) (lf 693631311247785996))) (node (node (node (lf 1409392645) (lf 1062977062656868366) (lf 1409392645) (lf 1409392645)) (lf 1368215) (lf 70926889525313) (lf 806234502648332300)) (node (node (lf 10182836931263069331460) (lf 792723699068698660) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7047028807) (lf 3293509) (lf 98418102239274)) (node (lf 15235063971) (lf 66527500754985) (lf 116558702444572) (lf 693629116787933192)) (node (lf 59926403915789) (lf 1728691) (lf 9372081002112122585152) (lf 1062926485121482764))) (node (node (node (lf 4764852231) (lf 846758097832984596) (lf 4764852231) (lf 4764852231)) (lf 35738222026805) (lf 3326217) (lf 3422896142)) (node (node (lf 12416393365) (lf 1153018270220419114) (lf 12416393365) (lf 12416393365)) (lf 16376307860) (lf 3211609) (lf 103361475477555)) (node (lf 11745435815) (lf 7449976939) (lf 1035920280788975656) (lf 6936768480020026228744)) (node (lf 61026184060971) (lf 2089207) (lf 117661972168790) (lf 1062926485256241164))) (node (node (node (lf 900812293645844612) (lf 1062930883168223252) (lf 900812293645844612) (lf 900812293645844612)) (lf 9298023808193998979228) (lf 3195163) (lf 7382392846)) (node (node (lf 33537050976269) (lf 1062946276331012144) (lf 33537050976269) (lf 33537050976269)) (lf 23488806942) (lf 3309933) (lf 6493884492663606050824)) (node (lf 101716168319113) (lf 13429788193594314358828) (lf 900814490990870572) (lf 1062924286232985608)) (node (lf 105564995961004) (lf 17114816699) (lf 1144039658134306916) (lf 1062934181702746126)))) (node (node (node (node (lf 1106053) (lf 1062946276330831886) (lf 1106053) (lf 1106053)) (lf 9002857885867424759956) (lf 1153061709118619838) (lf 806241099449761800)) (node (node (lf 149536802701320) (lf 846761399723458586) (lf 149536802701320) (lf 149536802701320)) (lf 21744091208) (lf 3244349) (lf 84669777731610)) (node (node (lf 15100797081) (lf 140746079191110) (lf 15100797081) (lf 15100797081)) (lf 61029942616103) (lf 954865385784950808) (lf 6493920521460625080328)) (node (lf 59926403964965) (lf 111830139851395718072385586) (lf 900825486107148352) (lf 693631315811188748))) (node (node (node (lf 172037) (lf 140746079191054) (lf 172037) (lf 172037)) (lf 12416622761) (lf 1157564759124213952) (lf 98415686500364)) (node (node (lf 7822122132367603810436) (lf 8560136017098110894116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7047028745) (lf 3227975) (lf 135805256138794)) (node (lf 88255274378863047984037892) (lf 66527500738633) (lf 9150611967044938924060) (lf 738665110377365512)) (node (lf 130304007577765) (lf 16712114405) (lf 1008923977697640520) (lf 8707655913298387664908))) (node (node (node (lf 11208302727) (lf 81371242774548) (lf 11208302727) (lf 11208302727)) (lf 68723570860061) (lf 3260685) (lf 103358119960590)) (node (node (lf 10404098780955983101962) (lf 103361475477546) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 135254360342678) (lf 3244381) (lf 135805256138822)) (node (lf 26940786647049) (lf 8255299691) (lf 7895990184446622285868) (lf 9445525674049088651272)) (node (lf 11812593830) (lf 8121131113) (lf 125359359688804) (lf 792714901499052046))) (node (node (node (lf 122891) (lf 1062930883302752276) (lf 122891) (lf 122891)) (lf 12953575599) (lf 3326235) (lf 738671706172063764)) (node (node (lf 10478020865789331144716) (lf 9445795912016963928112) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 15504023779) (lf 3309935) (lf 8707493781512778776584)) (node (lf 128105521225897) (lf 15906668716) (lf 963864885774172204) (lf 738667307118739468)) (node (lf 434227) (lf 8658067565) (lf 1144052852273938544) (lf 846766893925957646)))) (node (node (node (node (lf 1335431) (lf 1044938474622779406) (lf 1335431) (lf 1335431)) (lf 1515699) (lf 70927023841401) (lf 1112516660436992008)) (node (node (lf 10403094675) (lf 1062934181837635610) (lf 10403094675) (lf 10403094675)) (lf 21744091140) (lf 3350935) (lf 846775147242684452)) (node (lf 15101075609) (lf 62129454243941) (lf 1135023664531472408) (lf 666607519023661064)) (node (lf 33538393350181) (lf 2007251) (lf 1135023667215827008) (lf 738667309400621068))) (node (node (node (lf 11074084997) (lf 738671705568083988) (lf 11074084997) (lf 11074084997)) (lf 16711622809) (lf 3260675) (lf 76973800800268)) (node (node (lf 7822230220957885309060) (lf 90167336026148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 22146793482) (lf 3162443) (lf 96761721282608)) (node (lf 99517413531813) (lf 108807456308923179341512744) (lf 7084333443002902364200) (lf 9445471630853560107016)) (node (lf 103915460010125) (lf 16980549813) (lf 9150611991234194735176) (lf 8560136003903971360780))) (node (node (node (lf 2751668233) (lf 792714905660030996) (lf 2751668233) (lf 2751668233)) (lf 95509714816837451367415836) (lf 3211535) (lf 16576462862)) (node (node (lf 86871888846994) (lf 1062977062656868394) (lf 86871888846994) (lf 86871888846994)) (lf 189121771929624) (lf 3211615) (lf 127550731649075)) (node (lf 92919941079177) (lf 59930565189677) (lf 8412526040109193527340) (lf 846751504118808584)) (node (lf 3288719401) (lf 9445854497302812360888) (lf 1135032464651026532) (lf 1062930883167813646))) (node (node (node (lf 3020136461) (lf 8560027925209495666714) (lf 3020136461) (lf 3020136461)) (lf 12819226783) (lf 3260709) (lf 81368558493716)) (node (node (lf 103914386186389) (lf 103361475559484) (lf 103914386186389) (lf 103914386186389)) (lf 7315693605) (lf 3539313) (lf 693629111150690312)) (node (lf 90067113590792198824411146) (lf 13503521126143666995246) (lf 810743597954924590) (lf 6051198665889813790732)) (node (lf 1482931) (lf 8389500989) (lf 16576462899) (lf 90167335747598))))) (node (node (node (node (node (lf 90117) (lf 127550328487950) (lf 90117) (lf 90117)) (lf 33538661720085) (lf 1153060609606910140) (lf 98415417606152)) (node (node (lf 94568470126724) (lf 1153006175592464410) (lf 94568470126724) (lf 94568470126724)) (lf 11806492703664571351088) (lf 3244331) (lf 81371242848276)) (node (node (lf 103914386137229) (lf 9445795918614033694780) (lf 103914386137229) (lf 103914386137229)) (lf 134706081079461) (lf 3187075) (lf 74771488423944)) (node (lf 1417261) (lf 70926084202601) (lf 8412580087702768582708) (lf 666609718046916620))) (node (node (node (lf 1409359877) (lf 129749620408334) (lf 1409359877) (lf 1409359877)) (lf 1564839) (lf 70927023743041) (lf 806225706555179020)) (node (node (lf 10182836931263069331474) (lf 90167335796772) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 598087) (lf 3195205) (lf 98417297440804)) (node (lf 1335331) (lf 62129454243913) (lf 954873082634895388) (lf 693629114103578632)) (node (lf 59926672416781) (lf 2056403) (lf 1144019866925006912) (lf 792710503452721164))) (node (node (node (lf 1105927) (lf 738671710131486740) (lf 1105927) (lf 1105927)) (lf 1126004373065261234) (lf 3211529) (lf 84670381506574)) (node (node (lf 84122774184073) (lf 96761721258026) (lf 84122774184073) (lf 84122774184073)) (lf 16376307922) (lf 3342667) (lf 98418102747184)) (node (lf 8412526040113556504708) (lf 1117020816129425576) (lf 8486529186987256873000) (lf 1062924286098227208)) (node (lf 8707709976289488437388) (lf 974951) (lf 9298276015816687157320) (lf 76973196492812))) (node (node (node (lf 110512261243017) (lf 846758101188575252) (lf 110512261243017) (lf 110512261243017)) (lf 103915996946589) (lf 3277077) (lf 129749620252686)) (node (node (lf 1946378261) (lf 846773494351364144) (lf 1946378261) (lf 1946378261)) (lf 23354900508) (lf 3309929) (lf 5460866824533992112136)) (node (lf 101716705222821) (lf 13429734148749317144620) (lf 8412580083304722071596) (lf 1152996279988043784)) (node (lf 7583834161) (lf 8523833451) (lf 1035953266137808996) (lf 792718200033984526)))) (node (node (node (node (lf 286731) (lf 846773490995822606) (lf 286731) (lf 286731)) (lf 134702322458773) (lf 8658083951) (lf 806229004821676040)) (node (node (lf 3288457229) (lf 9445525683944693301274) (lf 3288457229) (lf 3288457229)) (lf 17248559293) (lf 3408183) (lf 806241100657721370)) (node (node (lf 4228112399) (lf 1153049056546455622) (lf 4228112399) (lf 4228112399)) (lf 1099008066820260004) (lf 116561654906891) (lf 1152996279987585032)) (node (lf 59926672416811) (lf 70926084186161) (lf 1116994970223247418) (lf 6936669403027247153164))) (node (node (node (lf 2483134469) (lf 127550731649038) (lf 2483134469) (lf 2483134469)) (lf 9076653869361316282518) (lf 70926621089857) (lf 98415686270988)) (node (node (lf 99516071190675) (lf 8560081973902582349860) (lf 99516071190675) (lf 99516071190675)) (lf 4899528713) (lf 3342661) (lf 103366105989162)) (node (lf 1017911383462019235) (lf 66528037642341) (lf 1117009266290393116) (lf 738665108498317320)) (node (lf 59927477723149) (lf 9224480056518695862450) (lf 963886881912307784) (lf 1152998479011069964))) (node (node (node (lf 4764917767) (lf 81368558419988) (lf 4764917767) (lf 4764917767)) (lf 68723839311931) (lf 3178765) (lf 96760446189582)) (node (node (lf 101715094446217) (lf 103358791122986) (lf 101715094446217) (lf 101715094446217)) (lf 712787) (lf 3277145) (lf 103362079866940)) (node (lf 11745419427) (lf 7315742819) (lf 9150620980841263448104) (lf 792708305905909768)) (node (lf 61026184060943) (lf 2023655) (lf 1117010369560117334) (lf 693635708220506126))) (node (node (node (lf 900812294652502150) (lf 81371243003924) (lf 900812294652502150) (lf 900812294652502150)) (lf 1564735) (lf 3244315) (lf 12013387790)) (node (node (lf 1946329101) (lf 96764405792816) (lf 1946329101) (lf 1946329101)) (lf 23489134622) (lf 3342701) (lf 6936606350433440595976)) (node (lf 128105521160357) (lf 139104127590573) (lf 9150485875051465343020) (lf 1152996279988371464)) (node (lf 105564995961000) (lf 139654890217658) (lf 1117019159479058534) (lf 84669777526798)))) (node (node (node (node (lf 1204357) (lf 96764405612558) (lf 1204357) (lf 1204357)) (lf 9002857884217955877012) (lf 140754603131070) (lf 846775145363636232)) (node (node (lf 1204243) (lf 9445579727140221845530) (lf 1204243) (lf 1204243)) (lf 21743861764) (lf 3277117) (lf 98417296883748)) (node (lf 12953297049) (lf 1108013067185963174) (lf 123159530635288) (lf 666607516339306504)) (node (lf 33538124898317) (lf 2023669) (lf 123159530963008) (lf 9445426597056309575692))) (node (node (node (lf 303109) (lf 6936669407425293664276) (lf 303109) (lf 303109)) (lf 12416622745) (lf 1157563659344150720) (lf 1044933529236733964)) (node (node (lf 7822230220957885309074) (lf 8707709969688055742500) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7047028745) (lf 3260743) (lf 7382392874)) (node (lf 88255274414891845003001860) (lf 66527500738601) (lf 954873082769113118) (lf 8560027915313891016712)) (node (lf 103915728511117) (lf 16712114389) (lf 1144037464077221960) (lf 792710507613519884))) (node (node (node (lf 91269532549255) (lf 1153002877057581076) (lf 91269532549255) (lf 91269532549255)) (lf 68723839311925) (lf 3293453) (lf 103366105989134)) (node (node (lf 10404224882845128286218) (lf 1153024867290284074) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16510541974) (lf 3277149) (lf 7382548531)) (node (lf 57727649128485) (lf 7449960491) (lf 6862999537914772619308) (lf 846751501434454024)) (node (lf 12752126127) (lf 8658034793) (lf 15034122352) (lf 846758097832804366))) (node (node (node (lf 221195) (lf 1153002877058138132) (lf 221195) (lf 221195)) (lf 12819325103) (lf 3490077) (lf 792714901700608020)) (node (node (lf 10537361557) (lf 1153018270220927024) (lf 10537361557) (lf 10537361557)) (lf 1876069) (lf 3342703) (lf 630578722004631560)) (node (lf 128104984289417) (lf 16913375404) (lf 1026915280557473836) (lf 846753699786244108)) (node (lf 483379) (lf 70926889492541) (lf 9372081032898448162936) (lf 90164651393038)))) (node (node (node (node (lf 1335443) (lf 1062952873400696846) (lf 1335443) (lf 1335443)) (lf 1564857) (lf 70927023841393) (lf 1062947927477813256)) (node (node (lf 14161191059) (lf 846766893926006820) (lf 14161191059) (lf 14161191059)) (lf 1468229559387750471) (lf 3506497) (lf 1044933530847346724)) (node (lf 105563720745112) (lf 66527500755045) (lf 774704905331245084) (lf 9445399573259522048008)) (node (lf 26941055082509) (lf 2007219) (lf 1144030866470584384) (lf 8560027917512914272268))) (node (node (node (lf 10000375941) (lf 6936714443421567451156) (lf 10000375941) (lf 10000375941)) (lf 1531963) (lf 3293443) (lf 1153019920293822476)) (node (node (lf 14429659287) (lf 8707908128071660404772) (lf 14429659287) (lf 14429659287)) (lf 1843401) (lf 3195211) (lf 98418102419504)) (node (lf 6641602578041397330052) (lf 108807751488355205353373736) (lf 783718701655769128) (lf 792708304429465608)) (node (lf 130304812884133) (lf 16443547861) (lf 1035937872975020104) (lf 8707709956493916209164))) (node (node (node (lf 79791760605869319544422404) (lf 9445525680646158417940) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 95509714830349899516968988) (lf 3490065) (lf 127550328561678)) (node (node (lf 102265051635858) (lf 129749754937386) (lf 102265051635858) (lf 102265051635858)) (lf 189124053631000) (lf 3277151) (lf 129749754937395)) (node (lf 128104447402149) (lf 68726792478765) (lf 810742498443296812) (lf 9445579717244617195528)) (node (lf 62125695688745) (lf 1153058410315284664) (lf 138552693194864) (lf 81371242594318))) (node (node (node (lf 9887652997285959254020) (lf 8707601877799440515098) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 17114325167) (lf 3309861) (lf 1044916484390150164)) (node (node (lf 103914386186381) (lf 1153024867290366012) (lf 103914386186381) (lf 103914386186381)) (lf 130307766132963) (lf 3391859) (lf 738665108095483912)) (node (lf 90068884478223274941366282) (lf 13503584177088541573166) (lf 954868685796278318) (lf 6936642381429482881036)) (node (lf 1532083) (lf 139105067180221) (lf 135805256138803) (lf 1153011673150554126))))) (node (node (node (node (node (lf 155653) (lf 129749620178958) (lf 155653) (lf 155653)) (lf 103916265447573) (lf 1139548161054703804) (lf 74774776758280)) (node (node (lf 3154239495) (lf 6936768489915630878746) (lf 3154239495) (lf 3154239495)) (lf 12953575613) (lf 3260715) (lf 98416223698964)) (node (node (lf 1302559) (lf 1153024867290693692) (lf 1302559) (lf 1302559)) (lf 1099008067021611234) (lf 3219847) (lf 1044909887320080392)) (node (lf 26941055131685) (lf 62129856913457) (lf 864790092018352180) (lf 9445399575458545303564))) (node (node (node (lf 2483101701) (lf 7382548494) (lf 2483101701) (lf 2483101701)) (lf 1564823) (lf 70926889590897) (lf 806229005090111500)) (node (node (lf 10182836929063844724740) (lf 1153011673150603300) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7047028807) (lf 3227973) (lf 1153019921904435236)) (node (lf 2885984291) (lf 62129454243881) (lf 1026937273742819356) (lf 8559982879317617229832)) (node (lf 33538124849165) (lf 2056371) (lf 9298276011418640646208) (lf 76970511908876))) (node (node (node (lf 1006706695) (lf 9445471637450629873684) (lf 1006706695) (lf 1006706695)) (lf 1126004372998078618) (lf 3260681) (lf 90163376324622)) (node (node (lf 10268893321) (lf 1062946276330831914) (lf 10268893321) (lf 10268893321)) (lf 14295908500) (lf 3162451) (lf 1044938479656304700)) (node (lf 8412526040113757855876) (lf 1117020816129196200) (lf 1026913081534218280) (lf 74774173007880)) (node (lf 1433647) (lf 974935) (lf 123159665344598) (lf 1152998479011299340))) (node (node (node (lf 756688309476966532) (lf 9445579723841686962196) (lf 756688309476966532) (lf 756688309476966532)) (lf 7084401006900703232156) (lf 3326229) (lf 129754385448974)) (node (node (lf 1946378253) (lf 9445579739234849751088) (lf 1946378253) (lf 1946378253)) (lf 8523538463) (lf 3178861) (lf 6051162634893771505672)) (node (lf 97318121808009) (lf 13429788193594314407980) (lf 864785693971841068) (lf 8707908112678497615880)) (node (lf 106114751783081) (lf 17114833147) (lf 9150621013826612281444) (lf 846761396367736846)))) (node (node (node (node (lf 286739) (lf 96761721257998) (lf 286739) (lf 286739)) (lf 6936804533563976614036) (lf 115457138711704186634747966) (lf 806234502379896840)) (node (node (lf 3288457225) (lf 846761397039104026) (lf 3288457225) (lf 3288457225)) (lf 12953526449) (lf 3522871) (lf 84667093377050)) (node (node (lf 10671579287) (lf 129749754937414) (lf 10671579287) (lf 10671579287)) (lf 1099008067021611172) (lf 6641602569237720039448) (lf 6051198663690790535176)) (node (lf 33538124898341) (lf 13577380161132323209264) (lf 1135009369001164858) (lf 693631313126834188))) (node (node (node (lf 106501) (lf 1153049056546455566) (lf 106501) (lf 106501)) (lf 8120639513) (lf 141304224751841) (lf 806241099718197260)) (node (node (lf 99516071190661) (lf 8707655926492527198244) (lf 99516071190661) (lf 99516071190661)) (lf 860233) (lf 3162439) (lf 135802302988330)) (node (lf 1351717) (lf 62129454227529) (lf 1135023664799907868) (lf 6493992579054663139336)) (node (lf 103915728511141) (lf 8389599349) (lf 116561655234632) (lf 6936768482219049484300))) (node (node (node (lf 4765048839) (lf 1044916484390076436) (lf 4765048839) (lf 4765048839)) (lf 68723570860085) (lf 3195149) (lf 98418102239246)) (node (node (lf 12416393353) (lf 1044938474622779434) (lf 12416393353) (lf 12416393353)) (lf 712775) (lf 3178845) (lf 127550328717363)) (node (lf 15503581351) (lf 7315742763) (lf 1116985074618597416) (lf 8707655911099364409352)) (node (lf 61026049810447) (lf 2023639) (lf 1135024768069632086) (lf 738671705165299726))) (node (node (node (lf 900812294652502148) (lf 8707908119275567382548) (lf 900812294652502148) (lf 900812294652502148)) (lf 8523341855) (lf 3277083) (lf 140746078707726)) (node (node (lf 4093878293) (lf 1153018270220599344) (lf 4093878293) (lf 4093878293)) (lf 2105569) (lf 3211631) (lf 630578719320277000)) (node (lf 128104447385737) (lf 16913375460) (lf 1026937274816561196) (lf 666609712007069708)) (node (lf 105564995944616) (lf 2072701) (lf 1135043453861691504) (lf 90162772344846)))) (node (node (node (node (lf 1335429) (lf 1153018270220419086) (lf 1335429) (lf 1335429)) (lf 516153) (lf 140204511772862) (lf 74771488727048)) (node (node (lf 1812111379) (lf 1044919782925189146) (lf 1812111379) (lf 1812111379)) (lf 178127595175940) (lf 3309885) (lf 792723697793630244)) (node (lf 15100780697) (lf 135255434215590) (lf 1026937273474383896) (lf 8559955857719852957704)) (node (lf 59927477723179) (lf 2056437) (lf 1026937276158738496) (lf 6493992581253686394892))) (node (node (node (lf 9463472261) (lf 693635713857699860) (lf 9463472261) (lf 9463472261)) (lf 16711622837) (lf 3162371) (lf 76973196337164)) (node (node (lf 7822230218758660702340) (lf 1044925280483328036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 15638012041) (lf 3293511) (lf 140749501890602)) (node (lf 88255274414894044026257412) (lf 66528037642313) (lf 6641602578033813061672) (lf 8707601867903835865096)) (node (lf 130304812916909) (lf 16712114357) (lf 8486529204579442917448) (lf 9445525676248111906828))) (node (node (node (lf 1122313) (lf 6936768486617095995412) (lf 1122313) (lf 1122313)) (lf 95507501207548606221221916) (lf 3326221) (lf 4698038286)) (node (node (lf 10404224881745549475850) (lf 129749620408362) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 8120885273) (lf 3342685) (lf 12013387846)) (node (lf 57727112224777) (lf 1941613) (lf 7084360466799689891884) (lf 8560136001704948105224)) (node (lf 12752117926) (lf 8121032761) (lf 136354475966584) (lf 81368558239758))) (node (node (node (lf 352267) (lf 738675004102967322) (lf 352267) (lf 352267)) (lf 12819325087) (lf 3178789) (lf 806241100255068180)) (node (node (lf 10537361549) (lf 1044938474622861372) (lf 10537361549) (lf 10537361549)) (lf 7315726437) (lf 3457393) (lf 9445363544462503018504)) (node (lf 128105521160329) (lf 62129856897071) (lf 7084360467899201519662) (lf 76970511679500)) (node (lf 417827) (lf 8658067517) (lf 16576307214) (lf 1044925280483049486)))) (node (node (node (node (lf 89070240841860) (lf 103361475477518) (lf 89070240841860) (lf 89070240841860)) (lf 1564851) (lf 70927023841345) (lf 74774173081608)) (node (node (lf 10403111059) (lf 90164651442212) (lf 10403111059) (lf 10403111059)) (lf 1468220762355195910) (lf 3522881) (lf 1112516662316040228)) (node (lf 123158188507292) (lf 57731273498697) (lf 954858788983521308) (lf 6051225685288554807304)) (node (lf 59926672416805) (lf 2023651) (lf 1026926275673751616) (lf 8707601870102859120652))) (node (node (node (lf 11074117765) (lf 738671707447132180) (lf 11074117765) (lf 11074117765)) (lf 33539064422427) (lf 3318163) (lf 81367283171342)) (node (node (lf 1253401) (lf 1044925280886259748) (lf 1253401) (lf 1253401)) (lf 1835208) (lf 3244363) (lf 1044931877552939056)) (node (lf 8412526040113757855906) (lf 136904835899593) (lf 8412526037910170271784) (lf 846751500763217928)) (node (lf 130303739076749) (lf 16443547829) (lf 9150620998433449492552) (lf 9445579719443640451084))) (node (node (node (lf 110511187370119) (lf 846758098504220692) (lf 110511187370119) (lf 110511187370119)) (lf 139100906021045) (lf 3522833) (lf 127555362160654)) (node (node (lf 102265185853586) (lf 846773491667009584) (lf 102265185853586) (lf 102265185853586)) (lf 2850940) (lf 3318163) (lf 129754385465452)) (node (lf 97318121824393) (lf 68727060930661) (lf 9371756731943835041836) (lf 1044909887320539144)) (node (lf 4362477615) (lf 1121531563521933496) (lf 139652204839024) (lf 1153002877057400846))) (node (node (node (lf 10470137988) (lf 738675008666370074) (lf 10470137988) (lf 10470137988)) (lf 1581121) (lf 3326245) (lf 1062930883168067604)) (node (node (lf 10537312397) (lf 8707908141265799938108) (lf 10537312397) (lf 10537312397)) (lf 134706081112293) (lf 3506547) (lf 74769609375752)) (node (lf 90068884532267570048622602) (lf 62129856946281) (lf 954873083842854958) (lf 666609715362562060)) (node (lf 1466531) (lf 141304224653501) (lf 16576790579) (lf 96760244813838))))) (node (node (node (node (node (lf 90119) (lf 7382319118) (lf 90119) (lf 90119)) (lf 101716973625493) (lf 1153060609204256956) (lf 135798812950536)) (node (node (lf 9961448981879698046982) (lf 792718201510559770) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12953575601) (lf 3309867) (lf 738675004706947098)) (node (node (lf 2080595983) (lf 1062977062656868422) (lf 2080595983) (lf 2080595983)) (lf 1062977070778040484) (lf 3416479) (lf 1062924286097997832)) (node (lf 33538393350187) (lf 70926084202545) (lf 123159530864692) (lf 6051225687487578062860))) (node (node (node (lf 73733) (lf 140746078863374) (lf 73733) (lf 73733)) (lf 2023615) (lf 70926889590849) (lf 1112473779751305228)) (node (node (lf 10182836931262867980292) (lf 6936768495413189017636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4899528713) (lf 3260741) (lf 1153057305299779620)) (node (lf 11208532131) (lf 66527500755017) (lf 1035944472997576732) (lf 8707556831907562078216)) (node (lf 59927477723173) (lf 1859763) (lf 9372062987713613070400) (lf 1044912086343565324))) (node (node (node (lf 4764803079) (lf 792714901499232276) (lf 4764803079) (lf 4764803079)) (lf 1548349) (lf 3293449) (lf 90167939727374)) (node (node (lf 10268876937) (lf 96764405612586) (lf 10268876937) (lf 10268876937)) (lf 134154714497172) (lf 3195219) (lf 1112516663926652988)) (node (lf 11342766243) (lf 1117020815994978472) (lf 9150611973642008690728) (lf 1152996279987814408)) (node (lf 26941189349391) (lf 2040055) (lf 1026938377012543574) (lf 8707908114877520871436))) (node (node (node (lf 900803497552822404) (lf 1044916484390305812) (lf 900803497552822404) (lf 900803497552822404)) (lf 9298023808194401697948) (lf 3162395) (lf 129750358917134)) (node (node (lf 4093878299) (lf 1044931877553094704) (lf 4093878299) (lf 4093878299)) (lf 23489134678) (lf 3244397) (lf 630578717441228808)) (node (lf 128104984289445) (lf 13429788191944845590572) (lf 7896107278036934131756) (lf 1044909887723470856)) (node (lf 97318457409704) (lf 16980598971) (lf 1117018059967430756) (lf 84667093172238)))) (node (node (node (node (lf 9518673074317735018500) (lf 1044931877552914446) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 9002857885867424759972) (lf 140754603163894) (lf 98415417835528)) (node (node (lf 3288440841) (lf 8707709964190497603610) (lf 3288440841) (lf 3288440841)) (lf 17248559281) (lf 3178813) (lf 1044919782925033498)) (node (node (lf 12819095707) (lf 1153051255569743942) (lf 12819095707) (lf 12819095707)) (lf 61029942616135) (lf 954862087250018328) (lf 666607514460258312)) (node (lf 24741897609229) (lf 13577380161132188991536) (lf 954873085050814528) (lf 8707556834106585333772))) (node (node (node (lf 2483200005) (lf 129749754937358) (lf 2483200005) (lf 2483200005)) (lf 12953526453) (lf 141303956119745) (lf 846775145632071692)) (node (node (lf 6641530511650192507012) (lf 9445525689442251440164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 598025) (lf 3211591) (lf 127555362160682)) (node (lf 88253503491431971867082756) (lf 62129454227497) (lf 1026906484464451612) (lf 6936714436824497684488)) (node (lf 97318390243469) (lf 16980582645) (lf 1144030867007455304) (lf 792710504929165324))) (node (node (node (lf 10134560903) (lf 1062930883167993876) (lf 10134560903) (lf 10134560903)) (lf 68723570860077) (lf 3244301) (lf 96765009592334)) (node (node (lf 828746454143238280) (lf 1062952873400696874) (lf 828746454143238280) (lf 828746454143238280)) (lf 135254360342678) (lf 3195229) (lf 127555362160710)) (node (lf 1384489) (lf 7449960547) (lf 954858790057263148) (lf 792708308590264328)) (node (lf 104465417232550) (lf 2039929) (lf 1144031967324389462) (lf 81366679191566))) (node (node (node (lf 106507) (lf 1044916484793237524) (lf 106507) (lf 106507)) (lf 12953575611) (lf 3293467) (lf 693635709898276884)) (node (node (lf 4093878285) (lf 1062946276465541168) (lf 4093878285) (lf 4093878285)) (lf 7181492323) (lf 3285391) (lf 8559919828922833928200)) (node (lf 101716705222793) (lf 138554371768492) (lf 8486466138791496826924) (lf 693631310173945868)) (node (lf 1466419) (lf 8389615725) (lf 1144050653250650224) (lf 792723697592205326)))) (node (node (node (node (lf 1204359) (lf 103358791122958) (lf 1204359) (lf 1204359)) (lf 93696104730989123072213014) (lf 2105473) (lf 1044933528968298504)) (node (node (lf 10134659219) (lf 84669777887258) (lf 10134659219) (lf 10134659219)) (lf 178127595175940) (lf 3326269) (lf 806241101328810020)) (node (lf 15101075613) (lf 1908841) (lf 116558434009112) (lf 8707529810309797806088)) (node (lf 59926403964941) (lf 2007267) (lf 116561118363712) (lf 6936714439023520940044))) (node (node (node (lf 10000343173) (lf 9445426601454356086804) (lf 10000343173) (lf 10000343173)) (lf 16711622825) (lf 3227907) (lf 98415686828044)) (node (node (lf 7822230220957683957892) (lf 1062939679261245476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15570903176) (lf 3342663) (lf 140754065293354)) (node (lf 88255274414894044227608580) (lf 66528037642281) (lf 8412490009113151242280) (lf 738665113061720072)) (node (lf 130304007577741) (lf 16980549845) (lf 1026930673720262728) (lf 846753700457709580))) (node (node (node (lf 4899020807) (lf 792714902975676436) (lf 4899020807) (lf 4899020807)) (lf 95509714830349899919622172) (lf 3162383) (lf 12013060110)) (node (node (lf 837756402579759250) (lf 140746078863402) (lf 837756402579759250) (lf 837756402579759250)) (lf 189124053745736) (lf 3162463) (lf 1062977067421630568)) (node (lf 97318121824421) (lf 68726792478821) (lf 954862088592195628) (lf 8707709954294892953608)) (node (lf 1450033) (lf 1153058410315284712) (lf 125358553563236) (lf 1044916484389896206))) (node (node (node (lf 1155085) (lf 6936714446720102334490) (lf 1155085) (lf 1155085)) (lf 17114325179) (lf 3227941) (lf 846758097833058324)) (node (node (lf 12684861595) (lf 1062952873400778812) (lf 12684861595) (lf 12684861595)) (lf 7047258149) (lf 3482023) (lf 666607512983814152)) (node (lf 8560118005452542083208) (lf 69826438324327) (lf 8412526041208705155118) (lf 5682263784414951669772)) (node (lf 417811) (lf 8389566573) (lf 135801497608240) (lf 1062939679260966926)))) (node (node (node (node (lf 1089541) (lf 1153024867290284046) (lf 1089541) (lf 1089541)) (lf 1466535) (lf 70927023808625) (lf 76969236611084)) (node (node (lf 1220629) (lf 1044925280483098660) (lf 1220629) (lf 1220629)) (lf 1468229558448218118) (lf 3547567) (lf 1062947929356861476)) (node (lf 123158188507288) (lf 57731273498665) (lf 810733702350274588) (lf 693629112224530440)) (node (lf 33538393350157) (lf 2023635) (lf 1116998268758130752) (lf 738667312084975628))) (node (node (node (lf 11074183301) (lf 8560027921910960783380) (lf 11074183301) (lf 11074183301)) (lf 105016045559963) (lf 3326211) (lf 81371846574094)) (node (node (lf 1677893641) (lf 1062939679395774500) (lf 1677893641) (lf 1677893641)) (lf 185823237136402) (lf 3260747) (lf 1062947930162167856)) (node (lf 8412490009117514285188) (lf 136904835899561) (lf 864783494948585512) (lf 74771488653320)) (node (lf 130304812884109) (lf 16443416757) (lf 1117002666804641864) (lf 1044912086343794700))) (node (node (node (lf 110512261111943) (lf 8560136008302017871892) (lf 110512261111943) (lf 110512261111943)) (lf 139100906021021) (lf 3195157) (lf 127551335628814)) (node (node (lf 1286173) (lf 8560136023695180660784) (lf 1286173) (lf 1286173)) (lf 2850844) (lf 3342687) (lf 135805524623468)) (node (lf 128104984289447) (lf 68726792429613) (lf 8412553061706957799468) (lf 1062924286098456584)) (node (lf 7583703087) (lf 1153058410315186360) (lf 1135043459767304312) (lf 738675003700232206))) (node (node (node (lf 11543879812) (lf 9445471640749164757018) (lf 11543879812) (lf 11543879812)) (lf 70922862567473) (lf 3162411) (lf 1062947928283119636)) (node (node (lf 12684861589) (lf 9445777904215524180028) (lf 12684861589) (lf 12684861589)) (lf 130307766132901) (lf 3539315) (lf 792708304429236232)) (node (lf 90068884532266470469812234) (lf 70926084202605) (lf 123159530815534) (lf 8559955859918876213260)) (node (lf 1466515) (lf 1153060609606975724) (lf 806221308240166920) (lf 103358119886862))))))
set_option maxRecDepth 524288 in
private def p15632 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9c4dec2af052526ee150829282fb07240be49b985c626de1f68372926f00f449b49b5857226ce49582dc9363059c0d881ec935f01bc0c7812500f610dc22749ad93220b7a275c0bf014111f623e84ea935704940984929806611fc494491f80660bdc48f89a989020a524d3c49d05252696240813093470fa425c49a180660be414c499f869a10e24cec3a30485266e25884bc9333071c0bc499785d21314266499580620a4a4c9c1b700fd11660e68458932324ac15c498f88da003a4c6c2f912370d2448d494b859a0f7e14983df05b105860b0894a931725f403d498988ca13520bdc35302f5261e01a807c930b121c21d4983837a00f40414981836e02021dac39708a102e61da80b892ff0b344bf40b1815e0efc058497f861e0a6a4bec3af052925461e9895092f702bc05883bf041d0ef61de8212842304ec09f8303042125e61b683ed05b925de0c7892e92eb12c42684973859a0a72497c353024a24ba11ac4bb09b102e611a83da816702e400980b292e30a944b6496f82de01924b6c2f705290f761ee843092d70fb41b643ab85fa0eaa4b4c2f306e110fe02382a7087e12ac149454d819a15324b3c9650525258e17b82a512c5259625684a092c70a5418784a1095a0a7a4b0c2e909b612ca4acc03112b1034604a80e301a11166043845902f50e2e1f8838b06d10d5e1ab82e286b700c41ad835905c6134c14c495f824a05ea4aec4390941255e4ab817a92b7122c032495986c6132414c49578912130a0e0c1c103d92556147811e92a703cc277494582e607aa497c1cd02f5248e14781ea8a0b03ac014807a894703cc25140c5818a05ba281c03f12a5140604a80d489ff0c3c14f44b589e212d227dc03909f513f60b281ec89f7059403244ef81320362270c06509bb0a1c27d44d7818e2512064c0c1019208aa265c28f0239128e04c80b0893f0d240e5837a8933060c0f6416f82ba05bc11543c980e6128a164c3c9059105e603a817882ff01d40bf418180ea06020bec07502f9103603a892287830f0420640d580e60352069c07301a50c7618d831c81a301cc068408780e2021a03dc06f00f5117624f845c887f126421f44978932125a244c499091111f624c847c88e3126423844658932119215fc505057d12ee28284ba88e71384239445b89c2116a24ac4dd0929131e27784ca886f140421b44b18a0212c225fc503097d10e62818438886b140c21a44c58a06135a1c8c4ff0721130627e8390857f131c15f44bf898a0afa15cc4bf057112f625e82b8897712ec15c44b989820ae221cc4b90571003e21c800e887f10fc007443b8876003a21bc437001d10d621a800e84730f1c11c43d7878e0f5a20ac2b1125d09160fd824487bb0f2420a43cd878e0f72108c1f904210c7e1e5831e862b0f2c18a412b83fa04aa169c3cd05a50c4e1d0831289b713bc26d49538456032410380ae92a3102c2f7494f859a0ae414e84bb0a0a12ba278c4dd09e12536205837a89f70a34245c04f00a208aa224c29509920d8a10bc499089101b60b9806b80d60044036416b87f20b820a2c217072213ec245413d82d608aa00ac145002a04f24a5c17504552526243846e891b085c24f848c88d3141423442f1868e0d141788314889b1414226494785c60a4c269c4d309de129a4a0c3f906c911fe4a0847e928b00dc0324935878e24d2121c1fb04850b461e682d08033006409f4943803204ea22fc50508bd118628084609283140c2504933807203340b4806c924311fc281848e90bf031c033449389de124a22ac49908a9133e28284ce906724ac1704313843e0e9c189433986720a522f6c43d095111b6277846c89d307fc0fe801c88ef11dc1b243e989ba13a213bc3c904ee0fa2208c3c90821130e26182b887b70f1c1ed44f781121d3227ac3c7124108e611c89208947041c068449d8a0a128a1d7c455093212aa1d5c2fb075508de1e38237075d118e0a481d486030c040a0440f81de217a1f2c3c907ca103a1dcc1f904c208bc1dc8210842707e4109444181ca20ca209c44109390f661e383b5046a0f621f4c3e908210ebe1d783d8880f13dc27a4223879209ec209420f83f2083a0e9c18f0e8507460e8822303a5100e253839789de118a106c1f904190e562038395080509060fd8240861b0f1c4994307860e0e5c186421b8436088c0bb459f8b3e17b420e85ee87770eec182493f819e24f607e84e3807601f219cc4a9067210f621e84e2927706f449cc03d00fd132627384a58a0212921efc4a30a0a13221ccc3c7046e0f7a167c2f50712179a164c2cf044a104a162c2c507320b221d1c39507460b0a49bc1af00fd0b3e1e482cf0746103a49ac23907bd24ce11c83dc87af0ec41eb417b80ea05ea498c50308fd24be17a8027052924b6228892b89de134a494c2f90529249e17c80330529121e21e8486924b00cc14a8135090312a423dc4dd08f5116622c848092470d4c0e4817a92430ebc1ed491f8066054c17b8130923b006400a850782e601a227dc50709f512b628184ac92370e041b14919869a0d8a48bc16500d124560b6806888af140c22b454d818a08aa233c50308cd152e23484598a0a116223bc4e909ba114a197c50108ed0c7e0a6831486330c642f5832f0a950c6618c831f0a990c7618c831d0b7d244e0b8815f0455) (q (ReplayFast.packedGroup 6 0x1a3a11fc02d00e207dc0fa80e5047e11ac230843708da1b0602486788d43022c34180710d421ace01689ba8d43031c01681f703ea217c0358043086e11ac31a86890d1a01b40b2868f12e21a1a348c18f12ad1a0e04484e10c2918d6072823e8c3b060c27744e1854627b2033c03710be031c079806709ba27f2251c037018e128a11fc1f703e60352042c085047e18d4044861d01161b0403884e100921b4a2fec0391435138627786d909c21b4a277c2b500da05cc50c82bc89c300b40fb81f5086a12842fe81ef09de0a944b889950d421a0c27e8165018e1382277c1f703ea007c01c84350d4212844b8402983ee07c401480eb014d027604c80db09de09d401b80c7013a25ba2a6c03f13ed12160fa81f1005604d2007c1f703ea11b41cb800e847f021403889ff0c3a01fc0408045003e00ec11f868288db07dc0f880a6847f07dc0fa843708d607cc06f80f50a990216042861d008a08fc360807108da060c0fb81f303ea06bc0db86a10db61acc0128985138111b60448634810b08fc36084850c6a17f40f7846d0d42021406f80ef01d6039436486830d220a2406380370132273408d446d830607cc0fa81ad03621acc36486db138224842364085847e1b042428635030607dc0f981f5005601ec22984870d6605e404289ae890b060c0f981f503e220fc0d786db0d421acc4e082f909060cbc019813488db07cc0f880ef07f2096211fc1830d6608fc242846d03e60234045861d0c6a261c49e80f501be1a0c2a6c5010d2108fe0f981f51331035e0ce898c818b03dc11f810f01ad019e2a68067018a01a22a6c051009e15340b7806a903f06fc03f454b8a96207a42fc03710bd152e47288ff11f60a94024854b094212b427f89048f7b128425688788a97239447f82a50a9627b43de4917818e13ea481c039122d23962a587bd09d6240c472491580722452469c4eb11ca152c3de818911a5240e045881e8eb70ebc28244eb89d61d6c47d82a30a961ef401682b502e601ac05e894a9127261c06f8865938e26522a5c9031126152c49e8865142e207c068846b096221e447d454b89d61d6c2a582ad11fd13ae50f87bd09d6224c481c0f51206207a4dec32f090513ae01389bd143e1ef449e886501c6287c3de893d10ca02542538397004e13aa50fc089103d26964d282949207240c4c3875b0562287c47f490391a601c449e898710ca1d6c4ca808d094a23944c08903069a12f2041c03b0105287e49e88650a961d6c01188fb054e02fc4a5454b91f6261c15a881f120a037c49e80f510ca224c04a82bd022a01b447281cb0a9528760868952887711ec21d4a1b82ca04fa50cc11903d9285e083881e861b0ec41864a159262119c0bc800d01a9284e092812e942307140f54a0f87fa0dca506c1b506e527ee0cb807a87670ecc1864935926a0e64035454b820e0f242a58086929308f44fd894902f91036092840c941300f450441b9807a06e403f4a0b807a01f2504c1b90105095e13f825682fb0d4c0be423384660832095c12b0039281e02484fe940b01cc501c353087100660d2807a8023004400c4a0186f213ce24484f293ff00d403f425787ea095a4fec10f02352676087899c88df11bc243817e93f708f407380d4813b027408680d893f308c410649f7841204ea4fac0ff051609a24f9c3f9069211da281c03f0412050400d81fd024e140a4f8c073069a065411e82b9097211b424380d5001a27024f7c1bf01010a761558047059a258414e49ed805a0a4a4f5c29313d3134c16e49e780f6113c252829893cb0bfc1b749e381be0b7a4f0c4a5052114f610182f702aa14f22d5c2cd054616aa4efc9df0fea0bd43fb49df85ee0be441449dd85a21752450c1ab1141276e4ed88d9035623324edc197032623f24ecc1a9032e226a450c193034a22824ebc821020e225209bc153040604da4eac3af00f5274e23d812e93a311ec4e2c45300f5265e02280490dd926460d581a9114d22b64c888e1034a22b24c8c19f033622ca3cdc79b05f21f1a4bdc2190799021e02480868f2f068c0ce81a10f2d22ee01f80ae916b025c05745d58a26175416a85c4915724b416f489f893a265214fc049053d20fe01a8992892f102c175447788ee01ea1acc28903d1034e069883f092e1e6c014806f138a0b7c26884d5094a115414c807b1322060c179835906e222ea43cc2cd0e67012414e469b8a02029c12682e2892f1a6c253892b092d1a6e34d89bf0e651a6e069883f138a00d403e80f5020221e4458889f047a140423384cd092f271416f446989a60b8a226c49709a9034e49e80d2849f11c426a40d38f361a6c07980ff10f21fd445889c5116a041c16682e909b21134267846905c20f240698005049e01ea34ec44b00f51a6e34e869b132e1fd4045808911561ccc063897b0235273e01689c98526271e26982de932f04144e288b505be0b344cb49c5938a1ccc4e4879b01121fd24e2c9c501be271c4e289cf1156022c3fa49cf818e00dc06f869d0d3625ec08d80e501de21e44588099139b043c08689cb9386122c4b7497b818e00dc1438289051a25ec245809712dd27264e280df09c5271e271879a938b27143cd883f01be03b4458898701021ccc0d988ab011a1fd24e2c0eb107d270e0658205840a02ba4e0c34d02fd0d5e1ab8298937f) (ReplayFast.packedGroup 6 0x20643ff82f5069a11241be881c886700b434343b383021f5a186c3ed07660c3421946d981121d021d9c3ed08660ecc2e846b38fea06a435988028da701e416f46cd879e1ae2364c1ad03e51ae615b868e879f0f3c350c2b50d1d126616682e88863102421843cf89320f3c35c86a08d8301bc4ae46b98d7206a40cb872a8d731a5435c86bd8f7a138235cc02d0e620be449384a908f6121c39f86b3869a257c4d581c5029e248a350c499079e1bec34782a1124e1954384449989321a56150868f85da0af224cc167051e12643478167079e0a3c17682bd03da07ac15a81ad038a0bb40168293094212ac22b845500f6037c077811d0ea60414043468f82ce0f3c14782ed057a07b415a8183035a1c0c380868d805a1384344c0ef13a91a1e077819e8d0706b40f6467981de19e2336c14f14210f3e17682bd05420a3c4df84a7098e24ac16f82dd01be0fb40908433017a0f3c16d43b9937e0ee42504655894201bc1344451805a03ac4ac850506af1144495844f094a0d5a328c2ad12111926156876681f3082407c463580f60bcc4be450381fe140a2fec23d142911de07583f108ed02d60fc80b48beb08bc115458b893a249a28fc469137d146e25089be814302fc07180a08137026c16144ed84d2128224ac3810692265426481a0849f125412780d089a72654269849581c60b7a242c1c906a604944ab417b85ee06140bd447d897613b2236c075133d10ee4ae8926886f0a5421ac4c906cd0ee625683b5808e25ca13ac4a5052509c600d88ba84d30d2421c426380ea280a0adc15b0951081e49481da8197032c1034261869a0d244634139827208c4131820c84bf00cc4b6416983f207f41cd83a7060a050204bc097117505660b481590455081e10388ba84bb09d413341db869a06444af418b81ce27c20adc19d07d20d340ad818a834306844a0418b831624620adc48708f626ac0ed895e827b0fe44da413182b604f206bc03305f2035c23e813081f3026407c88ba84b30be40ce8362846f00541dc81ec83ef07e40fe814283eb24b403d41f3841203fc0f8c28904d107be07780e51121067e03d83af052505c6146817103d906063ad899482f7049433d4161824a05ea058c74103261d52021c04702e900a60ff81fb01b5003e01681f103ea07cc00780290306010c058865102c201ec2298487092a09540ee81790c91058607786508163010c0148183001e07d40f8802d0376192432280b100f6060422981d913a502c60078043011e1804014818301d6039431e81610c81010e014800f0c9606d432880ef001e192c01481b10c8a06d4328818303e607c4016807b046e114c179849512d60962014c0b1001e192c0218651033e07cc0f8802d01de01ec229844b089e1254233846104aa18d401486410c7a03cc0f1851a808702c4007864b03ee07d4016806f011e18040f786410c6a11ac23084a5086e00a4021863d1376217a0f7c00f0162192c047860104ba058431e8505076a00a20b0c0f70bea07bc0fa8099018e00dc0628669143a02bc245895b0412217c0b086450542247c32d425d831219220c0c1f303ea00b40c4868702f104ce04c80f9007e082405b40b1801e04cc0c0860106e20bcc328802d01de11b411b864505fe196c15882950952121c0588648846f00b40d289d1090904ce0c0800f0c0207dc0fa802d00de04cc32d82b1046e0bcc14a84a1086a011c32a4237851207b432d81f306de0ff411b846d0cda09741c183d30b1504ce0c0800f0c0207dc0fa81f1005a01bc12f8645051207b40a7837105e608fc09980570875097e17f89b102ce0dbc1308014847f07d40f886888303003c0f981f5005a11b4324835309de196c11f864502ca079c0f68655038a0a940c08483094a09c414a81d505e6052c2fe423f83ea07c4016818f05ee1a0c11f425d83e20ff4336838304ba097c03c855a84bf097c12e851e8d1326a40994687890e2712341c483065e04d233ec209002919ee01989a48cf306ac4f94137805e04da21fc027087d19de0c389488ce700cc4b1449f8702127a283c2b50a0d19c60d189908cd300dc4e14615835627622fcc031053117de15a891c885b038c2804239885a08e2236c0850cd108fe0f981f506a605fa107c28903d902c61a980b082eb0a9427f40b183e607d40c9817e808b0ad415e400f801e129c1cb8029008a00b403881f703ea12843608434813b043408d4045805a01c40fb81f5001e128421a804500921854016807103ee07d400784a1086a012423386350d1a003c250802d00e207dc0fa84350086012404581ef0d7217e4079809c801f1a0c045823f001e1acc3398671025a026401b81ef018e03cc50e846d00d602c405785f70d7a05d40b080c5041d19ce0f789ed054a1ae42fc80668ce311b434a86bd018e17ee0b6806a88db07bc063806700da17ea007c08b0d0600b400780eb01de19cc33b846d0cfa0a6417c82f50ce219ec0d684ee8cdf13941b3446d851206d427784fd0cf619c4236896c801f022c341802d00e207dc0fa800f0ce61b0421a844b00f6060c277867b052611b61528678801f022c341802d00e22654236800f072e012422885050d72060c27782ad0d9908fe0458683005a01c4350823f0cde1a240758995053211b400782a1072e010c48184510d0e141417b818309de))) (q (q (ReplayFast.packedGroup 6 0x7b40b3872a8573022440c427790660ae20f8c3f1069201bc4da41c181121caa091c063005a07c40e0812305ea0a54255845500f6231c0168276824707040f8812306020604016840f033d07060f881230382018c0168289035a0b3c17a829509520fa421e83b3011213f4043814f079e0e240c0871a879f0bd422483690aca0cec1a684270e8d0ece01682cf05ea0a5425483e903e2048c031875b071221ba167c1c1035a0a2427e81f1076602240918301059d0ece0f8812306020eca167c1810e2907c6091830100c600b40cb81ab03e2152c2ce82f507120a5425483e9059e21220f8c0630382048c0f883cf005a0bd414a84a907d20a240c1808909fa0bd40cb87470e1e0e2416743cf832e0c040e081f10512060c276435b92ba26520f8c19700c6202401681f105ea0a5425483e9032e048c1c487cf059f0fc4075835a84eb02f405441f1832e0c04401412383820c04031802d059e09d41e782f5052a0224255845500f6037c30a88c7051206b410481f104ca17a41f6823b02461d1a30ac02d079e09de17a827683e306b410481f0886f0fe421b4457873e0b0a1f9c1650022245a1e7c3cf005a06b407f820903e20fb414482650476048c1f982f3086e02241a485e90ecd0fce18681650db109d61678063005a09d422b82f5052a12a425583e908aa01ec463838906c60da41a683f30ffd115e18082cf04ea10cc40c4275859e07041808063005a0a240d680ff041207c413283ed0476048c40182f5052a12a41f4836907122022091c03f069a10dc1798143024605fc13a8482859f07040c181970356115c16786ad0d56022439e84fd018e137427d459d86aa276a167c4570382167417a8183041203fc0f883ed005a0a5425483e9059e065c04487450bd300fc0638165128613ea2cec28908ae065c0c181c1060213b627e86d886c30d241bf836088af06ac0cb87ff005a0c040e0819710060bd414a84a907d2060c07f820903e20fb440382cf86920df41b040978192025c11541c18602018c016845709da227414a84ab08aa01ec30a81c10512231c0168277852a12a41f488d28383185401684ed113a0a54255845500f612a421e83e906aa0c1c03b82770382053c463838906d21a9c2ce427789da227430a802d052a12ac22a807b01be12a4243847b07d20d5418386950cda1c2c1c483690b3a0fb4213841d059e17a41ec827704cd1a56016829509520fa446986da8c2b00b4276889d052a12ac22a807b0c2a0a240c0840e8c2b13b444e80d3005a0a54254848708f619b40c0884c89db185434a819703520d5418380d3114a01e40cb81a9071214bc07b883909a621d222bc0630602115c27646a7884e0cea352c0ef0ea9115e01687bd0d4a227414a84ab08aa01ec22b88c68d4b1ef4016828901fe227414a84a90956022423d848708aa01ec47286a50cda1adc35a8747018e00dc07288fb11051a9607f86a50d4e1ce4063803701ca21fc47dc099018a28744e548e5913a115e01684570529234e1c483f106d1227617c884b85ea034a3dec1a9032e06ac44d819703520d54183869500f2034c45280ff071214ba34ac2f50352034a276c30106aa018c01689df052a12a41f4847b090e13b4144884b0d2a1d6c3de886f83021f723dec35513be0e243de469589da212c01683550602277c14a84a907d20c1c03181a90d2a1fd43fd87cd01be0e241f8835b86b60d82276c02d06aa0c044ef82950956115425483e900c613b403d886f113a231e077854a913b00b414a84ab08aa01ec1c480ef103121be1b4885d87e20fe42a5484b805a0d5418089df052a12a4243847b07d20c1c031828901fe1a543ad87bd07121fec33688088f7b1fd433688028eb70d8c1b4834d07e2202234ac1a90fea1fec1c480790a5d13b60d481ab0fe10c0603184ed0602060c277875b035200b404480790d2a1ce23adc1ab02ce021c469802d00f21a561f889468d0707e40fd8264860313b403186950d061d6c1808927011219543b5475b82e60ad415e806b018e04644a281c513da12a424386db03b61c2e0c088528db70604422430181121ce2113c167056a17dc01c8915057a24cc0358051023207ac0ea822705e202e418083da89db018c27646cd8df60ed43f946c1904e0ed438544ed8d0600b4037883109da0a4a336c1db0cda26aa359c0c700d91a560318167010e0f3e1e78683805a0a4c22bc4a71256115a33ec3b5102d115e1f882dc879f00b4343854a861b06b433e408785121a0a031c6950d9a0f3c147802d05da1a3c18686b3030606a40cb84fd03da07a403181c512aa041406982f5052a128422b808711391ace14782ed0d1e00b435986c105ea0a5425484a10956121c22b845500f6037c090811d018e018c08281eb038a021c0c0883d10d624bc42546c18d660bb436080c701a60604493865510dd1b06147802d0242037c03d844f094a249c06946b385da0a3c016816509fa07ac0d681c503021acc17a8295094212ac22b845500f6037c0778121023a031c082808710b91ace21988f5119a0d3436084e0861b1b34147830d030606a40cb84fd0fd90c3634786cd05da0f3c1478355005a1b6c4ef8295095212ac1f4847b090e115403d80df0242031c03181eb038a060418686b30f9a0da41be81db100d1b6e36683cf051e00b427e81ad0866) (ReplayFast.packedGroup 6 0x1ac11c82fb05fa1a84066811907b6091c4a2423986da08e41a34247863e0d1211bc225012e08dc04482e5048e089403c8183005a0bcc14a84a7125626e2123c097044a08dc044824705cb060435e8712848f0894016818300f20dbc1f68946846f091c1dd8183046e10f2123c2e503020d0401682f3052a128425682ff0d9a063c123434185ca06040c1837085cb00b43ea8967076908de0b382ff046e2792112c097005a089415a82bd02e601ac05e86a102220464162894504460f7c29982e50b5d0cfe40d81931009089604b8063044a0cfc04481810e2d0cfe03180890e2e09164ca84a712561b4a112c0630fb21c1c0e0c9bf02df129c49580ab81d60b7a04ec0ef10c1025e04b81c1013a02ac112802d0526128425584ad08aa01ec07780e510f2225447a86d10d9e28744a9810f036a05bc1074225815602740e08097005a0cfc179829509561154044807b0c32185c35280e5036a0a24392820f03d202640a48245018a089219fc1c1005a0a4c253892b12f102ae0e980aa815b128c0798953133a036a055c1c1013a025c055802d06860a5425484a1095611ec24384ad08aa01ec1a082ff10f2037c016833f0e6206d4056873e86870bcc1a0c3430d7a0cfe016875302bb0a4c07789c68157022404ec097005a02740e980ab0d0e2062055c1c1013a06d4063820f01fe0a240ae80aa82ff0354006817e856f05cc0da820e813b070404e8705137e129c49582df05ba03bc1f68819036a07cc122820e83eb0adc15e414d805a03bc0fa814c857303fc1448120829b0fd4170409d8382025c016809d05e60a5425084ab095a115403d80ef029a06d4144820f06820cfc34785690ac215ac21586c0813b027401682b906861a340a64343836a0dc215cc801137e12841318824848f0ed4400409d805a181c30182930956115403d80df01de039438086f9036a0a2404c81ed018a02720e0c1c1048e018c0e9802d052612842568879120d09be13781ea848f0704031882903a70ad435941c180c611240e0809700c600b40b381d30112021c14986890ead074e0e0809702ce018c016808705261a2440d41c180c600b405880890e6a0a4c25484870e8625dc3b440b180c62014031802d05261284131882e815b04941078289029e07a409781c5040205e411d8264812f060c04b8193015a070401f80b102ca04ec358813e816302b404b824703a6022405841d3815a025c0c98802838302b404b81a501a502b60c184ef015904fe01b80c708f902b60568183027e02b40c18097032606940e087ed027f00fc0b382ff027e049c0b389b103ce0a1c0ea40ad812e091c4ed818309de025c0c98063100a018c0448742812f025c05680370306031c27786c70d8a11f40b288b1031e23320b8c09902c703cc05740ad812e02b415c802d02ce0534044872f031e1cf20a6c96702c502b604b82b9030605c40f381ed050e0a3c0e980ad05fe05320e9c18303da0a3c14381e702e200b405683fb029a0bcc14a84a1095a074a0a6c36f03aa13d40a6834287f71fc40c787fe83a721e4044875282c719f438040ad80c6206c0448756812f025c26e815d01fe060c06382890157046c0f4827903a9025e07f80ab030602b40e984dd0112186430b8289048a07a4104816302ae09941398096848b0a2410dc1e90292086c0ea41d3830619743308289041e07a40a481d3041207cc13283fb04e60914112c0c901f1074e3fa818f100502b622880ab81fe02b40c180ab09b902b6056806309ba059c044815f83a61cd204ec15f1226032404e40ad81fe13740318477030602ae0b3815f051207a40ea822504f209cc029811b04ca02b4055837105f604aa26ec183041d11de23b83ca892f22040c7887a88fb019426e81ec85730ae43aa447782ce021a228c06308931d940448828887b1bec0c786fc881f039439343cb8fee063c40243b1820e125a05cc0b907b60ec40a040b583fe02d2186c1ad005a006c18680df0c690f1e1e583c7068904ee0fc81fd02750eee0c086f686ff05544d5412983f217d200dc03f04120c342a6801b02520eec05b41db85f2076c4de89aa86d3098c077869c859f098c28d41f1851e07a209ec47d1299048e15782a30ec1018e031812303e204f416743638a0a03ac45542cf855a0a8c4854227855e0a8c3b1413d824607c4031806f055e0b3c0b38227010e1dac275834902790b3e0318123059e07c415082bd055e0da403686b302e6033408a82c506c60dfc1d788451342195443943af8a0a0ebc2fc437f85420bcc17c835d068e211427a80eb0a590d8e1bf845110e60d241b1885304c613921bfc2f9108a03ac294436980de1dac39c8357869225744d041f186ae048c1bf8123059e0d5c1b482af054207c40b2806b018e00b415682a31212219c1a48476879f0ab415782a30eb90da61ab812306d20dfe1bf8389054624221b4c357059e0fc421e8349081e0f3c1b4443d87e20f3c1b241f183e21922207c2f905ea22f21e7c02d09ce12944d0884b05310d5e0918063079e059c04382cf044e0abc1f8802d00de07c43ac80ef136a0d5c03d43cf879e0d241a688a307e227a44d043cf80de0fc44da43b3894e0e5c05442cf82460ab40d581970352060c0918355059e0abc06989db0e820c060b28086859f0b3c15784ef0e790b3e14482af09de)) (q (ReplayFast.packedGroup 6 0x107603a895680870d4c4cd804287e703d403e43b585560ed20edc3f311c2206c0ed808d0ead076e0ed88fd055a206c1f988e1085224f4180841d10c1076e15a86a10a962404205842711ee0a8c16681da884f0fcc470881b056a109c0358115130e10a604587ba884f0fcc470881b02da22cc019808b0f76261c06f88f7054627221f9c8f70546206c00d80490f7624dc459803305260fcc25043b985460ee220ec4d3111d09d6155827488370d244d1891a88330d8c434440f881e10642cd84290bc1106620d84230b31103e2ed8597083a17721ffc11900d5046e06380ff02350fee077801886f3281c25a837887e712b44b9437986fa0c3c1a4837880f3041c06540698036018c15680788027004c00b806887cf19c445643df8766167c1e5c3b307950eee1ef859f07660eea1efc41f0846106c2d243cb885217ca1d9c42b08420eca1ddc41f083216821d9c4270be10e8e01689e6873f1e6c17a82f70f390e7615184d283430d241c081a0824f00d440f40f9847a2854247825481b7061424240cb859a258439940c3858a0264065839305ca00e424580db018608ac093801c81b70b1404c83a301f2036a1c9c39308ad050e01f820902850da63bd80e30f1503f607e898686c30d840f181df0a710d8629d81dd0a7d05fe238848902fd058e01b8162868b1aa441f860e868703fc132416383f207fc06381628683049411e802f012a263c21640b787360ea40fc81ff058602da132c1fb03f20a240da826483fb06c40b382ff002905ee0a9817a828307f40fc803f02810cfe08089ee865f031c05a431f847a154a186c1fb03f20a240d6826484a707ec0fc81b304a50c0607a898684a70a24132418983121a5c0c786a88313066c0c486928497094c125858085fb0cbc09740cd835e03320c0c125005e060217dc1b1019b0594066419385f61a4c0c9869885f7063c0d286aa85cb0e6c1d482c28257064c1b44041808204aa121c18d12bd036e12180da827704ec0b3863285930bfc1b840fb81f627ba15cc3b305250a7e16683b5081609e625984db05cd09d64cd83b484cf0fc41b0425f81da05aa123c48708a61412122c3530f4900660158018840301d41a981250d2107ce23884de83e30aa44bf416186a628040b040bb81760b4a0edc5b3059216c20cfc0e1047a04941a9818d08de14020c0c2030269057e13184a082af1a0433f822a827f00cc0c881da823b0a8c15687be81ab189c312822a819b00e409d40c988161e8205ec23300d502c607289c8815b02f416c409d8dba1b7c115409381de110203cc2a3120d006e06480b1003601e404b8063005a02740668063005a245c00b819f015a024a066c063005a033404ec2930956115403d8181013903360638063005a033412f82f709521284255847b095a115403d80df027e0472066c8b30d1a22da064c0b1003601e4031808908661d5a049c0ef01ca223a00dc093060201e40c08097062e01e404980cd0036018c122401b851206b4031802d01fe08240f9803f061a1a0c044826502ae006c1f380c90132103a066c0930602018c3838665012606b403c8097062e0a240c087d901fe08240f98237007e0c3413283e701ca055c3f480990191024e0668093012e0c5c183807900c603540af802d04be128425684a908f60bdc03182c503e226ac0c08869053e0c942eb41f18302213a0afc02d05ee097c254847b0956115403d80df018e04fc25084ad00c6047209fc037024a26ac492814f0402019400b80ae823b21e446a40d58d7a22da066c093012e01e4031802d0fee097c25084ab098a115403d80df00f2018c14480cd03021f62066c0c71046046c08284988127024c031809700f2022439a802d04be12ac22a807b01be129c49584a9090e11ec17b806305121d0c09289ab05ba24940a783ed040207ac13381c5047605e2049c079012e0c5c03187070fee277c0aa867b024a201203cc097012601e409f81f1023a091c031802d019a0bcc14a84a1095a03540c988d5140e236a06ac901140e23da066c18300c600b406a80cd094e0e5c0af424780c60b9403188a111650336031825f132a0332122c71701121f6209fc0790126060c04b828903e213f41228063027e03dc2698496827f0c5c183813f05ee091a122c289030613f40318841031e213a105c0490ce507c608e808900f2024c03188650e2d057e0b28011002a13ec1008274827f0b14292411d8126018c12287d881ab21840c9884e819b21040b2884f0326021c430409382be00fc0668183012e0c5c0448079012605941f985e90276082c182839d027d024e0c1831700c600b408e801b8c3600fc07f828903e6082400d826502ae08ec1f380c90126026414987270942119c06a411d8eae064c3a140c9815e02dc1db82c307fe0e7c17681f1019209e408e415f80c601e40af82b905cb063c0d288ce8573018c123415f80f2033404b8317060e060c03180ff0512057c06382b9041e0bb41cc824704be0bdc25085210a6212b4297842b06420a7c4874247916e271c270415f819a0224031815e819b060c0318247019a17a4104833e848f01e40318707046f271c4df40cd80c60f2a04bc097019a08dc1238181005a0a4c25084ad10f2219a123c079139d08de06680970fae05be0b78994844b12c424140cd844a08dc0b982b5057a) (ReplayFast.packedGroup 6 0x1154014807b03060c5c10f821d03aa0c4c0f481170a5214ac19085268053017406f82650052024a09dc0b5013a017c10f821d0432088430d81c102ad02d604e805f00ba02d430d80dd855e006a05ac0b5007e01741a1819301ba04ec07780890ca504ee016810780f6113c25289be81bb064c02f861301de037207dc049038502d602f805d016e0b9405a8115057a07d41508317012d03de03a8353098503a60fd81f9031a080c18f40d580ba027402f83a70736087c10e8219044207e449e893704a60c240bb80cf0dae0bf40ab853d03b5033e0db8370813b017404e822100be0e9c1cd8355126e0c2c49e8219075224fc163825304420ea41688355074a0e6c10e8405019e05a406a82ed051e0f7206ac39b04320f6c42e82d50bbd033e1aa83a50736101428a851706ba146204ec0fb06aa017c02e83a70736087c10e82190442018c2ff809d060a18cc15882f5019e07dc01f862301d20c3407b84d301a903a6317819503f607e42af85730ab20e24124863b051e158a067c63307360d541d3830500be17fc02e821f043205dc314820f02aa06a429b409d80ba018c07d81f9019e027407440cf80ba018c18b80fb06aa0e9c1cd830b02ce021c09d803f019d03ee02f805d01f6018c15785fe81f701741d3839b06aa03ec18581ad05e6060c02f80630bfe18ac3178027069a10da07dc18300be017407d80630bfe18cc20a82f509520fa423d862b069a09cc1b3862907f206b431740fb80ba03ec0b381ad0282033e1aa805f00ba0e941cd8219075208840fd81f900c617fc3178623019e0b1c05f850f0a220934202851881f7017403180e98c520be402f805d00c617fc01382af052a128425683b50c6102760b3801480c30734103405f813a062418983a70736041c184805d0356053c02f80fb01d2197406980610d5e073409f81ce80c31b3c15180970c65017e0d5806100be13a20d5c09d03120c4c1d3839b020e0c2402e821903560a841e681f30cba034c3578097039a18cc10381cf907e1b5a0d5c05d043a087c0ea81eb07fe0af20c4c05d043e08741d082b502e60622083c05d043e08741d08165020e0ad40c4c2f103aa0af40f5842f04dd05a62e385cd06ba1722066c965046102760b4805d043e087410c82210c6e19ac36a8231019a20fc15184af0d46162c04e416987360ea4161832f0cd61b54342804901d6070a083c05d05f605940b440dd80de0b7c26684d508aa01ec01584390d460d4c349408385560a7a02ec3a50736087410c83a904421aec02e82ed01fa10441ed82d105860b342e485cf083e172a02ec0dd0c22020c34b8039073608641d48221057a0ad41e682d10586175402e84e881bb0ee435d40838d861aec04181830c9a0124354812501ba0a0c083868a81bb1aec02486c30106060c0fd81ff024a0a0c08280dc825b0eec1ef85a881f70e6c4bd4083825a06ac3548075024a073c0c4818d0c5a013c4ff80830c2219d418a80fb0d150c5604a843f0d75073e10f86bb074e08741d482210d86073c18a82d1059a15c42a883750add06ae35f86a9032204b41d3839b06160be41cd83a9058615b20cac1ab032e06520d5c62b03561aaa0d4c31d035206ac34c431d8c52069c3174195832a18ba18cc2b100350bf649b869e84df0e6c10c83da82d300e40b4424f8dd203ac3884241820e093a008c16d00222452071c0e501c61e12074c24104dd024e07480eb012503a60748368854b0bfc1a34241863a09042de832b0b7503a607480ed01ce1dda074c0e9012509be13782a50bc60cd42f242a5864e0c8c2f3426f8b7216d419085b684830cb419885ea83e7090418c85e704de17920f8c3f901da14b20e1c2a305be25d44b940a180460282027c04f0e9226fc25084ad076a2372027c80b009e215417e8995094212b443c88dc809f013c06381f100d5013e0f8804f02da202c0e188dd0a96237c0f981db072a0fc449a82a907a6170a0e1c1f10d1d013e02781f110be215440588dd054a1eb445381f303b60f9c17c83ae809f202c46e805f009e0a9416982cd03e6070c1f382a30acd034608380d0854b0a9417ec2a311b90a9601a83f3110a24f4269885483e707cc471422587060f4c2f741f3854a012446f81f30f5a24ec4ff88a7030623040ba8225125d07ce0f988de854b1a842a5840b054607620f9c049054a07cc27f41f1856a0bf425781f085fb133c24e82fd0f5a278c4c342fd89c223720f8c8dd11be07c447141d9859a09e443c40f9824a08f407c825503b20bf42484325859a0b5a140c2f905010c6e43c8965124d0a0e1a9845884e700941bf426f864a151a120c24104de151418d854884df0ccc19485e284830cdc190832b0a8505ae1e0838d080e1422081c24104e609ba041c103010503f647680fd07721d4207ec16b01fa216a0f9c96513d9034616680d103e60ba2118c2a310f105ae01882310f6a0a0c01a898701be0fcc080888b0a9602541d1846b08ce118426680a702d6080c478893b115d0e8e04a83c910290a0e3a882af132a1284464826311e50a060d483a2846303ac01889c9054623b207ec0fd0f6a23b427084a1095a0a8c43c8814810706fc041422b83f208c411542158506085414043b38776167c1d985a287cf076c3cb83e70f590eee20483ba881b061420642538202094a197c037065d)))) (q (q (ReplayFast.packedGroup 6 0xf4c02d82db098e1112056c175059a12cc25b84c7042e0b5c1e986f50f0a055402340a385da0a3c0fb83170556265c05686ed0efa1edc0128155017e03b410180a300b502b60ba82cd019612cc08284c7015a047a054c06101e60b1411a829d01fa0ad427782b702e601b415e823902320bcc1b589450152088c20740fd823a03f214ec68f0d420a8407ec0fd04cf00cc1714235862e047411a82490706174c15d85ac84931f140668784846b01540eb841705da0a3c2c9809108b6126c10a803305ee0b8c12440e387060b1a030c06101c608d437883b90f8108d60798349065201c421d40e381e601541628267056a1a840b982bd00da004c03581190222251406c8223046a0a8c2d685230b1e16bc21180e284cf075c3e3877f060e0e7c017830505321ee4254809105120fa422d859504ce126c10a406181e6082c18b811d00c103ce195832d01a6074c3728799064e01e4041829d0f0e1e8408280f305da132a196c79905520c2603c80cb06121e1a195c779019a1e62100c1cd0401091e02486730641063e0c7824712ed0c86151809680370ab400d42f18dde014c00a83210de908d63e087c5046a1e32155c2ab0dda0acc3df42ab85560aa437740618f4a01843e041a785e2034a0b0c987056a05cc03582bc826b0e040b040a5834e080c052813486530abc15186ec863f072c18f43278dca0aac3cc432585461f02191c2a30f310bc63cc82f10ef10c861c18950863f07343d1429782a60bdc19d85ed052d086e10d81ec863b0bdc0a983388637072c5038379095e227c3c042f185e2265218ac19f009d0c4e3c780c30f010c3e20587aa860b03b4182422184421efa0c0c5fd094102a62a587ab0f0a06044de80a8846b01c41a4823507610c361a6846d0cdd04ae0958742819f033c37541eb812e1bba085c10b137d045605f81ea81c30d3408a4095812a00bc10180e1079211ac23080a686170d4c3874309820a254a182c3f908d22682181c2a305250566236844b13f5019601c815900c9069620581a485fb0124137415b8066056a165c2a3028107e615682f503f1051604a86768217128413187a282130b9c08581090596051217dc183027d0bc64b28a06800300040e140a5801a02920fdc2ad0441056e17c815b134105861a481fa819b03340b042e581861e3a171c2310546259a170c2a306350b56118897505b905fe0bf84b685a3262417141a58392069209ec075070e0d4c0e4813c85930c0c04d41a586a61034279837a829b06940a642c78b2216fc21085c0813b061404e411580e60d6a00ac3d70029011e155804681f3061c07c409d870a0272023c023008d01ae08a806a8497092c07780e70f19092e3db80e511190926163877c81fb025c3df401587b20e6400a40e381c603f43c941f584961624124858c825b0eec09683b303ea10942d3413785ee04da163c0ed053d0b0e02780ed0e210ae60758856826f04dc2fc401d806e0072139c2730f5e06143d2429f938e17e214ac0ed10c90a0e07682de84e7063c0cd88c284af08f412b40c1807e082407f80c11169095e0c380e704ae17f4247401981de22ac00c427181de03943f2426f80ea0d02061c4a301e6254c08780c283ff03b413f83f505c211340ff4137890204da132c1011301007604c801c84b300cc4e4425381de1cf20b4c0e502d108fe10480ff1175050e07f81430412031c138422185ea0a420a2c3d507a2051210fc1b506b1087625089948433200c407840d1055028e221845f0145084e117820c81d303a4027420787860f1414d41ff8332080c1fa825a8303063449740bd93f202f2054c18d0301028e0548005014507f637780eb0e2907ee4d084c904b107e6016898a83ef06d450741f588460f2a0f9c02d0529010e03a804281b701d406d41eb80620ae20cec3c705e1035e0ce80d682c700cc11f406782c6019a09bc199026d07861f583aa839f0efc10941c1824a0d4c20e40f9847a049407c81e103ba04bc50a847480fb040403e414181c200c40a040fd81d620da057c08b01f9026e059809b015d06ee13187a6835b02343d94175809205d20d5c097101d06a64f084bc832b06cc4ff4047808e02fc02d4193811623ba0c4c2af012d05de1fe8209037627d20b4c7230df20a8c35e4161854626520abc3d30649050e0dd8142828302544ca84a1094e119c1cb892b0d3504fe16f84d1094a25a42fc413b899e26e2074c93d107603a439783010fe2090443b40e9927a20ec07481db130203d415784d310ed03a64df84a10fe2226c1a6805c8143025405040d590ba1762067c06303b502d6156899481630ed44ba82de813b0c3c0e48160812700b4058405f83620b2202ec0710871014e1f283728083061c0be402980be017404e802900a6186c2ff8041036e260449b834504a603d4306861301d2182a029c05d013a017c1cd821f043a08641d4822103f2014c49e8253127e0b1c04982fd02ae076c05f82030a1d024e1cd83a900ba014c49e82c70432088402f893f0126035415e89dd067a033a049c05d036e0e6c12983a505da10041b94053805218ac4df84a104c618da020c02900be182449e85fe805300a402e813b016a01dc02f83a7043e08840fc81ff00a60f3c0fe8040805302d402e813b07360ea4163821900be00b403b809713da0c5c25583cd03ea) (q (ReplayFast.packedGroup 6 0x54044801f002a00b4171804101161d2a00fc015005a0b8c015804100ee009400f805b0186022c0658093110d007e00a802d05c6010403b807101160184127801f0e75018600a808b008201dc012802b00b6239c42b806d0169010600a8089008200ac00a8077004a00e402f802d079e27ac041802d13da2724250826304a5010600a80890056005403b8025036200e402f804101d607f438782ad04c612844f64041805601c44d6813f0615007e1a989ac802b00ac020893b003e0054046810a8083007c00a802b004a24f419f808d009e0abc4df82950942098c423401f802a00ac038801f1276018403586e90dce0d4c09e89b5135a12e437a848702ee1bac128804080d7007c015893b00c200fc02d80c7018601ac104814301fe0b22035c11d00d60d4c03884bd135a12c4118824a80d71e9403c878880c3007c00a82c500d61ba40e581d10dce15fc09e806080d70b14015801500b604740e8831f0afa0aec2bf401f802a00ac012893d067e074400f82c500d603d404381cd012a04f42bf80db05da1ce204ac2c505861472043c2c503a21cec39e870f039603b428e406b803e00540158025067e24f4035808701b61c34120871c810f1cf438f872b012a1c3a035c72d0e221cec18a8720803f0054015802503a20cfc49e8071130e0c0406f82c500d6072c16f857f135a1334176811706a612b400f857b046209fc465406b80e20b7c4d684cd06a612b411888c2803f214c44180d111ad0056015801f00aa01ac49b81b100be1ae400a8053137e12840dd82630f560c3c112406b8056007c012898101be08da033c18d0aad007e015801f126e06c402f80390d720bc200fc02b004a24f441f8981036e264c06f801f05c604fc38940398362059410784fd03ce0a341438039122e01440ea405b8d420ad417f816d12660a9427a836c807305940d8803901520842015c07100b6019c015806b141624dc06f89ad06a61d0c04688c480d700ac033806b010e02344df84a104c62312043c7350e9a036c3a1406b80b600ac033893d00d60abc01383b9139221a406f80ed010206cc0ed406b8e2e03343af402b80ce016c0388349135a10e401584bb01be12842578a0b137e08c43984069860e028a033c05b00e2261c06f806705be26b42668353095a08c446a4067930e037c03883491359016e02d808b00ce01a402d84f700b600b4012806700d2006c0c4876502ce021c09581da80b701a4033805a80d3019c034806b005a0b8c04588e880d7019c012806b056a17ec3e080c7019a1e02035c06900ce1ec401287c7023a1f0418d807905c901a60338025015601a419287c1019a01e4189406780e20d24033806b015e00b421c82e30942022c4df874a815f019c035834900e210e425c89b5094213c41f683f107f226fc37a86eb0dd20bb41458431093d01ae0338349004a01c40358167010e10e44da84a107f226fc067406b80c6019c1a48071055601aa033c349004a01c406480670d420ad42fd80c7136a0fc4057824880cf0d240388439097a128425881fb0462019c3df40cb855a0a8c47340c98692009403880630156047421c84bd094212c411882208177040405cc1b3010102b615a85fa8157059401c86a1056a141c2fb893300a202e40ce40a3872a028a054c14b03a9028e44e80d4812f03042814091855e0452041c3ed0d9101ae0d4843905ea12844df81ea80cf022c473402b80e20d5a012c0250056022c041806700660b8c06d87a480cf023437286a101920c8c0ec879880570094033806b00560b8c13988c3039a0702041c0830116024401982e30f7e00cc0388153070a0bdc1568163053206a418e829709420d3c1a883c306220ddc262810905d5024606982ad0f320c240d3408380ce01ac01680830952121c4bb82e31185020e01684e105320bdc473406d805a129c49582e305720b7a035c02d05c622a2033c79500660b8c3d7402583ae00a40128067062e00b403181890642025c150868f00d601b41138731029a1d4c0da837106e60bcc1f689e9053101b6031873504021d0a035c1d309de004c0c184188027074c15a84ef0d420adc0b9806d00260b1415e806b078e046408882390176251406c836b0582088c08181e080cf020c0348091048e028c04b82a10d1e0f3c368890b00ce053420589d7112a23d417580e5036a04ec26c40a3812200ac17b82ad03e612a4255848708aa25dc1fd89eb07da0dcc0da88ca8123034c01682ad05261284253892b04c60b7c16e80ef07da0dcc0da889a810700b40418091048e028c43380eb05f60d8a051c2f7055a07cc25484a70956121c495845512ee0fec05589eb07da0dcc0da88488123034c15689ed094212b40ba883d055a05ba041c09100c6020a048c01b01a5020e00d886d031e2362012c02501e6020c04889bf0772028a048c2670dd9020e03881d3018e047407e80830122102c05482f7048a06a2054c175059a09e2048c20b0f89020e176828f0242037c12c406185da1bd202dc6f1137e128413187a8804b03cc03080a9058a016c01282490122020c4df80a38942098c3d240918dc60334376402586aa075c20b82ed051e164c2e9838f03ee13e4209845d042a024401280a305c61df2051c0bf0406144c119858680b703cc05183170556265c05686ed0efa1f140128155017e) (ReplayFast.packedGroup 6 0x154182801f806a24f400f804d01f5007e49e80bb02e6007c0b140558256015449b80bb023e0c1409f4055927a0592025c04b006a24f402a813501b1015609a80e1003e047a025c1b9006a012c07d813f127a01360ab801f803e26fa025c0350342139427384a5009628144df8126809726fc04d403593fe060c1a4893d006a012c02685f912b212a41c0837d07d20d9c1fc804f02c202d2026c11102ae0a8c1fc84350521012e0808986806b24f44ff8355006a0a8415a819d035e06e417a80d1023a125405a4035858a261c06f803506920fcc025812300e626b2025c2a30a1626b2004c93d01b1000608a805503160004003c2cd0546128425384ad098a131c49589730536126417382d705b20b7400380090096013413683e1075a08b421c84bf091a0bbc1c840018772034c1518001059a0a4c4ca8033030e023408280170262039c08d410592a6030c082808d05d200cc4d384d8800300044e441978346065c05941a9831a284a002c00504e1069e0028218834b00140d5419d800a277a0cac0050c81064e002864283230014333418f800a198a0c5c0050c41061e002876c83030014383417f800a1c220bec0050c9d05de002882282eb00144084173800a1bfa0b6c0050fb9059e00287d882cb00143e54163800a1f420abc0050fa50556002863c829b001431f414b800a20920a1c005103904fe00287e4827700143f04131800a1dba096c0050fd504ae00287e2824f001437c4123800a1f9a08fc0050fbd0476002880e823700143b94119800a1ffa08ac0050ee9044600287d48217001432b4109800a1c0a081c0050cb103f600287ee81f7001438040f7800a1812079c0050c0d03c600287ec81d300143f840e1800a1bea06cc0050f990356002864681a7001437040d1800a1f5a067c0050fb5033600288128197001441840c9800a201a05fc005102d02d60028818816700143fe40b1800a200a057c005100102b600287ce8157001440640a9800a2082053c005104d0296002882e8147001437b40a1800a202204dc0050df9025e002882a812b00143824093800a20b2046c0050ee1022e00287f8811300143fd4083800a1fca03ec005100901e6002882880ef00143254069800a197a030c0050c05017e002865a80bb00143224055800a187a024c0050c0101061c381a4801b07241a9818700ea03dc13b841d08ca122400680a7049a05f201cc9f9041a08bc0f6402b84c60872014c2f90bf1009e0da820f08c6087a00fc4030141006e0bf83b4803301bc4ae89be802b064418640058032022400c8015003600a400c808d003600644df84a71256015400280150f66216419f828300d1006e00c89bf094212b4157801f127a006a00fc005003226fc2538397094212b401382af002a006c02f89810142037c07a801e805324f40d640198052006449e8015005500964f583ed025900660208095005200e402081d3002a00b401289ed094e24ac1718005002a22e400c82dd11f20fb45064041807200a449e80150f3e099c3e14039805224f400a803900571bcc016802a807324f4002801500b600e400b80c3008207bc04580608083005408e87c300f21e4201cc039000900a600a805d00521c64018801500570b8c3b04029805600a4024402b802a01dc01582a310d500ae002807705421a3c0148015054600ac02088b91222049c0ff88f880ef00a4002801500ee1e0c42188590602049c4c389ff006620d4428886301be060c14981c7030101de449802a8053001400a81d7107e00a4009802b005a017c012816e80bf0054171886a80bb001400a893b00ba1c64379803101d6020c02f83cf13910176002893b007200ac024c08b0081007e05888968037005443c87c2800b006c00a8005003e23bc024808d0ed1012649e8871006a0c0403e890d11320b2c0ed401f800a006c00a801f0246007c49e801500921c6404688588093007c4ca84a10092005403b808d04c2017203bc74f0e8a056c39b4049927a005401e81b907e6012400a806902822224046872880d30054027808d0eb1007e00a803507e624f400f82a3112e0904435401f806a24f41f9807d002a007c024c863106a062c428401f932a129c495825f002a224407088d0800b006c00a8005127a24dc05d8871117e076c076820301221da4180890d11b60bf444c4005803600540248123127a0b14024801b002a24dc05d8069003e26fc00284a707da26ca00fc937003d001601380bb126e075c03b8015137e02fc25484a708f60e5c04982f9014a1b2c00288f8812703a40a081f101ea21f2034c7190e6e0c143ac4049803624f4162801b032a24dc0b0889d060e01a417685d08037024c00a801b03260124049c0150f9218e400287c28093022c0244085818e02b2024c063005a005404940058546012400a80850009025601680150116024e17188ea810f04c404b401b80c6006c190890c8107005404580890e9d01c617b81530a81019616880a0807f039c28f4005819a01c417182d50386253c03c8231059a00141fc83f707de03c41a584af057e11cc2604017818e00fc07f80c1041208fc05b80b30136005c1c983b700ca0a1412e811a80db03fc102406b8552055a030c01501f623aa020c01511d6033442c402b802a1e0c06687c2804b0a8c328401f802a21ac1708842802b))) (q (q (ReplayFast.packedGroup 6 0x29423680c8803b002c0bb401980a2006442f84d70542051c00e802d0046272200cc2c500a208a41698021003e0ad448a82b50b5600640418183033613bc0554021858a00b4156802700420442013c22905a60ab44f684a7098e00b44e482cd00d6171407582ed02d9008e07281950326006c091402181d6272200fc06900be006c05440198b560d8c0884015802a0034011800100060d2400c400d8006008c0008015001a023c00c83530165003601382a1003e00340da80030046000401089b713d5009e00f800d000600540118001005600a40138043036a0acc50781b500a606d4144820f0732038c0534027805206d415980270d1e087c144820f04f602841cc80e28053023c014400d8056000c0118001005e008405a80ef001900be0118001002a000c0178353003100ce047804e805f008c000800300420464158815c8057000c011800107720c5c0c4808f015500a615781a4803f007c0ba80230002000c0158001062e062200fc023003e0002011c015000626fc250800b0012098c03e40158006008c0008015005200bc0808142805f037c00480a507f2019407a812c8053008c00080330046000401780cd001202945048029011500560118015000100ce0a18009014a282c271808b060a033a017c009014a24f449b80b9019e022c18281428053056c0644025927a0002011c01f019a000c06e80030046050c07780210019008e00f80cd000600840da82af03120c5c35c8289041e014c06583990049007e04780038136007c0c0802f02e6000c1c0817e8007007c01180fb030200a4000802f02e6068c001817e8047007c0c08029000200bc0b981a30046007c0198035030200bc0b9813302b6038201ac01f030200a40008169005a0562001c3f9069219e41b284e5000609a2019c17f003e0604014800100660b1401a8381026a00a4079806100020384037802d034619e40b4841b01f6026417982f5018203140438094806b00bc0b94033869201bc01684c304d209dc22a84a100f60d7c14c402f80520004017801f803e012407b801b021100be031818080570c6403c40298052002c0bf402980120602011c3630145007e00480d28037001c27040098012006c49d808a8037008c004801f02fe006c19f80f50192050c096814100ae09ba011c0230012007c0bf801b013e260c4c0808b019a054419f81d1042627e41b040238012008c19f81428047002449d808b0036007c0bf8023040600a406681b7130200ac064818d005e053c02c81ed02261432017c08b031a14d406681e50aaa156c0a481c5011606a40ea821b08ea09ac13d831712621574121842307c605aa015c0091302037c0db893b0116006c101801f02fe008c0f481e7019209f40a7818d035211e423d84930952096c1f6836f05e617e2014c0091276022c00d8203003e05fc0118151019206a423d8447008e052a00fc01b001227fc4c3883f030606f40df80df019a03240e8808b028600bc1018125005600cc00f80290476025c0a9812f08ea11e4498849302f2077412a40338012006c4ff81bd037e20fc06681430116261c09b8097022e0112015c08b130e27fc04f83bd039e04e405e82b500e2025a00fc029012e007c17b857703ba160a00fc36b003e078c0fa4029808a007c13f82ed0195006e0048015927a033a006c2af13910026004898101be20fc49e8937036e003401c80f5058a0054014801b023e0e740414029827e0e7405f401b8036080c033813a8037067c1ce80ae802b028c06c8157015a0594088818d06a608f400d400d84ca002619f80290066002400a800d0102037c07a8035007a00ec0cc81c9005500ee0568203012100ae004802903a200aa01ac1d101d204640c281c9005500ce0048938802b002400a800d001227fc0518031067e03ec49d808101c2026c06f80f5040603e4093402b858a153a014c009002b00ec03f400d801227fc0068172801306fc0de893d001203f402780b302c600540b98301033e04aa00ac009001b02ac49e816301660a9c0154009837a06fc00a802901d203c40708009004603b40064029802a24f4014868f054200cc04d83b9015d00ce03a8353081a120c2528995014609d40884029927a06fc06d8119015a07fc0504015927a07440de81bf130e0c0401982b5008a1a8405e8117007a00d400a811904fe028200ac1c9007e0054014403f817a078c2bc403d807e03a2019c301037a06fc01e8033007f03c40048145023d00ce0df81bd007a0c0449e80330d1e00fc026804b0392027412b8122809b01040584033854201340d3847f006501360bd804b826e02b2019c0a900660c0a01fc03f014100f601e80e8807f0224049809d014d00f608c80b5013a02fa01ac01f002a0464014c13d0a95007e2c281df0ae9005610180ad027a05b2005c01f07e600f400580bb002a0d2401480e901e20fe4076807504ed00a6182802902be046200ac01f001602ec1f9803d127a00240ab80ad05f20fe400a400b803e03d4040818307e600f449e8035007e058c051800902a2035c17c800b083500fe1f9803d007e03f401484a108da02ca01fc3f3007a00d409a80e1059e03c200fc0350096015400f83f9009a00fc0b9404d809600d402a801f07f224dc026803f01c10136025803500aa007c1fc893d009a00fc051404d8096) (ReplayFast.packedGroup 3 0x35402e801a800b002c063803705f2268414084a901be03bc01183e9016e02644a984a302e20e2c087810d072604a4115895b024201b4176854a8007001400b8003011e26fc0be8077000e02aa00bc017001500160088197000a00440cb8003005a041c0778032800b002c0618085003e00140fc4011831e064400d81768017004400080090016004400080090062009c16f89c9099a0a8c00e8020804f009c00a400b82ce002c0674011802a00440a6815500360442008c01101d600b44e482ad003d00460b782a3002202ac30e836280230a8c15a80eb06c60a7c0c1819b05e60044041402781be03ac4c380008043)) (q (ReplayFast.packedGroup 2 0xc1aa800d0296042c009805b0d4202ac04180a7008202ba002c10b0006002400083550206003401682ad003227240778023000e02fa001c00b004a000c03180108007004400180050029001e00580ff018e00dc04c895302e20314334810d0456256a002c1970032001c002817d00ee006c05540078106) (ReplayFast.packedGroup 0 0x500060024000800f0546138400d84a1095a081a002c0050152)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15632 : (runProg 6 (evenMask 217) (s15632,get4 s15632 0) p15632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h44 h46 h47 h80 h85 h98 h103 h104 h108 h111 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u47 (R u46 (R u44 Z2436 44) 46) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s15632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7098 u71 71) u85 85) u99 99),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1307,(R Z3207 u110 110),(R Z5957 u71 71)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z7329 u85 85),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R Z1630 u16 16),Z3519,Z6224⟩,⟨⟨(R u80 Z711 80),(R Z7730 u119 119),(R u80 Z711 80),(R u80 Z711 80)⟩,Z2582,Z3854,(R Z6737 u71 71)⟩,⟨Z1068,Z2863,(R Z5594 u120 120),Z6914⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7141 u71 71) u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1385 91),Z3271,(R Z6031 u71 71)⟩,⟨⟨(R Z481 u42 42),(R Z7498 u85 85),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1818,Z3632,(R Z6393 u119 119)⟩,⟨(R u80 (R Z829 u72 72) 80),Z2652,Z5142,Z6767⟩,⟨Z1110,(R u121 Z2938 121),(R Z5748 u120 120),Z6958⟩⟩,⟨⟨⟨(R Z87 u98 98),Z7212,(R Z87 u98 98),(R Z87 u98 98)⟩,(R Z1494 u85 85),Z3339,(R Z6105 u71 71)⟩,⟨⟨(R u80 Z592 80),(R Z7567 u85 85),(R u80 Z592 80),(R u80 Z592 80)⟩,(R (R Z2112 u97 97) u109 109),Z3668,(R Z6485 u119 119)⟩,⟨Z933,Z2689,(R Z5384 u42 42),(R Z6814 u85 85)⟩,⟨(R Z1146 u85 85),(R u57 (R u27 Z3012 27) 57),(R Z5785 u120 120),(R Z7006 u99 99)⟩⟩,⟨⟨⟨Z183,Z7245,Z183,Z183⟩,Z1539,Z3415,(R Z6156 u71 71)⟩,⟨⟨Z677,Z7640,Z677,Z677⟩,(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),Z3763,(R Z6713 u71 71)⟩,⟨Z1025,(R Z2774 u38 38),Z5454,(R (R Z6854 u99 99) u119 119)⟩,⟨(R u8 Z1218 8),(R u57 Z3106 57),(R Z5816 u42 42),(R (R Z7055 u71 71) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7106 u71 71) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1350,Z3211,Z5962⟩,⟨⟨(R u8 Z354 8),(R Z7341 u119 119),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u80 Z1646 80),Z3525,Z6245⟩,⟨⟨(R u47 Z742 47),(R (R Z7792 u99 99) u119 119),(R u47 Z742 47),(R u47 Z742 47)⟩,(R Z2591 u98 98),Z3884,(R (R Z6746 u71 71) u119 119)⟩,⟨Z1098,Z2870,(R Z5648 u120 120),(R Z6919 u85 85)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7167 u71 71),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1390 91),Z3279,Z6046⟩,⟨⟨(R Z485 u42 42),(R Z7503 u99 99),(R Z485 u42 42),(R Z485 u42 42)⟩,(R u44 Z1826 44),Z3639,(R Z6402 u85 85)⟩,⟨(R u65 Z866 65),Z2656,(R (R Z5161 u42 42) u120 120),(R Z6777 u119 119)⟩,⟨Z1114,(R u121 Z2944 121),Z5752,(R Z6968 u85 85)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7216 u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1501,Z3359,(R (R Z6117 u71 71) u85 85)⟩,⟨⟨(R u80 Z603 80),(R Z7577 u85 85),(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3726,(R Z6525 u119 119)⟩,⟨(R u91 Z967 91),(R u37 Z2703 37),(R Z5408 u120 120),Z6818⟩,⟨Z1152,(R u121 (R u91 Z3038 91) 121),(R (R Z5792 u42 42) u120 120),(R Z7034 u119 119)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z7262 u99 99),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1552,Z3443,(R (R Z6161 u71 71) u119 119)⟩,⟨⟨Z688,(R Z7657 u99 99),Z688,Z688⟩,(R (R u47 (R (R Z2404 u39 39) u45 45) 47) u48 48),Z3816,Z6719⟩,⟨Z1029,(R Z2779 u38 38),(R Z5469 u120 120),(R Z6881 u119 119)⟩,⟨(R (R Z1251 u72 72) u120 120),(R u121 Z3144 121),(R Z5859 u120 120),(R Z7065 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7115 u71 71),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1356,(R Z3260 u111 111),Z5982⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z7351 u119 119),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),Z3601,(R Z6285 u119 119)⟩,⟨⟨(R u80 Z810 80),(R (R Z7796 u99 99) u119 119),(R u80 Z810 80),(R u80 Z810 80)⟩,Z2601,(R Z4993 u42 42),Z6752⟩,⟨Z1102,(R u57 Z2929 57),(R Z5713 u120 120),(R Z6930 u119 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z7172 u71 71) u119 119),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u91 Z1422 91),(R Z3314 u120 120),(R Z6066 u99 99)⟩,⟨⟨Z507,Z7518,Z507,Z507⟩,(R u34 Z1834 34),Z3645,(R Z6436 u85 85)⟩,⟨Z906,Z2661,Z5180,(R Z6797 u99 99)⟩,⟨Z1134,(R u121 Z2974 121),(R Z5761 u48 48),Z6979⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7225 u85 85) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1510,Z3376,(R Z6125 u71 71)⟩,⟨⟨(R Z640 u45 45),(R (R Z7586 u85 85) u119 119),(R Z640 u45 45),(R Z640 u45 45)⟩,(R (R Z2220 u99 99) u108 108),Z3745,(R Z6588 u99 99)⟩,⟨Z1001,(R u37 Z2714 37),Z5423,Z6828⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R u44 Z3066 44),(R (R Z5796 u42 42) u48 48),(R Z7041 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7290 u119 119),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1584 91),Z3449,Z6177⟩,⟨⟨(R Z692 u16 16),Z7686,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u121 Z2516 121),Z3824,Z6728⟩,⟨Z1033,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5484 u120 120),(R Z6887 u71 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u46 Z3172 46),(R Z5871 u120 120),(R Z7084 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7124 u71 71),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1378 91),Z3265,Z6016⟩,⟨⟨(R u65 Z437 65),(R Z7395 u119 119),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z3613,Z6358⟩,⟨(R u80 Z822 80),Z2648,(R Z5027 u42 42),(R Z6762 u119 119)⟩,⟨Z1106,(R u121 Z2933 121),(R Z5723 u42 42),(R Z6950 u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7202 u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1430 91),Z3323,(R Z6095 u119 119)⟩,⟨⟨Z511,(R (R Z7537 u99 99) u119 119),Z511,Z511⟩,(R (R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39) u45 45),Z3661,(R Z6457 u99 99)⟩,⟨Z920,Z2670,Z5329,Z6805⟩,⟨Z1138,(R u121 Z2979 121),Z5776,Z6988⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z7236 u119 119),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1525,Z3384,(R (R Z6136 u71 71) u99 99)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7627 u85 85),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3752,(R Z6693 u119 119)⟩,⟨Z1018,Z2760,Z5437,(R Z6837 u119 119)⟩,⟨(R u8 Z1207 8),Z3100,(R Z5805 u42 42),(R Z7050 u71 71)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z7316,(R u8 Z261 8),(R u8 Z261 8)⟩,(R u91 Z1596 91),Z3493,(R Z6197 u99 99)⟩,⟨⟨Z703,(R (R Z7703 u99 99) u119 119),Z703,Z703⟩,(R u34 Z2560 34),Z3832,(R Z6732 u71 71)⟩,⟨Z1063,(R Z2829 u39 39),(R Z5517 u120 120),Z6903⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u46 Z3178 46),(R Z5918 u99 99),(R (R Z7093 u71 71) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7103 u71 71) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1324,(R Z3208 u110 110),(R Z5958 u71 71)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z7331 u85 85),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1632 u16 16),Z3521,(R Z6225 u119 119)⟩,⟨⟨Z714,Z7731,Z714,Z714⟩,Z2585,Z3866,(R (R Z6739 u71 71) u99 99)⟩,⟨Z1095,Z2864,Z5602,(R Z6915 u119 119)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7142 u71 71) u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1387 91),Z3273,Z6034⟩,⟨⟨(R Z482 u42 42),(R (R Z7499 u85 85) u119 119),(R Z482 u42 42),(R Z482 u42 42)⟩,(R u44 (R u34 Z1820 34) 44),Z3633,(R Z6394 u119 119)⟩,⟨Z830,Z2653,(R Z5148 u42 42),(R Z6770 u99 99)⟩,⟨Z1111,(R u121 Z2940 121),(R Z5749 u120 120),(R Z6959 u85 85)⟩⟩,⟨⟨⟨Z88,(R Z7213 u119 119),Z88,Z88⟩,(R Z1495 u85 85),Z3352,(R Z6107 u71 71)⟩,⟨⟨Z593,(R (R Z7569 u85 85) u99 99),Z593,Z593⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3670,(R Z6486 u119 119)⟩,⟨Z934,(R Z2695 u120 120),Z5403,(R Z6815 u85 85)⟩,⟨Z1147,(R u57 (R u27 Z3014 27) 57),Z5786,(R (R Z7007 u99 99) u119 119)⟩⟩,⟨⟨⟨Z187,(R Z7246 u119 119),Z187,Z187⟩,Z1543,Z3417,(R Z6157 u71 71)⟩,⟨⟨(R u46 Z678 46),(R Z7641 u119 119),(R u46 Z678 46),(R u46 Z678 46)⟩,(R u46 (R (R (R Z2354 u38 38) u42 42) u45 45) 46),Z3799,Z6714⟩,⟨Z1026,(R Z2776 u38 38),Z5458,(R Z6855 u99 99)⟩,⟨(R u8 Z1221 8),(R u57 Z3116 57),(R Z5853 u120 120),(R Z7056 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7107 u71 71),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1353,(R u47 Z3219 47),Z5966⟩,⟨⟨(R u8 Z356 8),Z7342,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u80 Z1648 80),Z3574,Z6246⟩,⟨⟨(R u47 Z744 47),(R Z7793 u99 99),(R u47 Z744 47),(R u47 Z744 47)⟩,(R Z2592 u98 98),(R Z4553 u42 42),(R Z6747 u71 71)⟩,⟨Z1099,Z2874,(R Z5702 u120 120),Z6921⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7168 u71 71) u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1393 91),Z3282,(R Z6050 u85 85)⟩,⟨⟨Z488,Z7508,Z488,Z488⟩,(R u44 Z1827 44),Z3641,(R Z6406 u85 85)⟩,⟨(R Z878 u85 85),Z2658,(R Z5162 u42 42),(R Z6793 u85 85)⟩,⟨Z1115,(R u121 Z2945 121),(R Z5753 u42 42),(R Z6970 u85 85)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7218 u85 85) u99 99),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1504,Z3372,(R Z6121 u71 71)⟩,⟨⟨Z605,(R (R Z7579 u85 85) u99 99),Z605,Z605⟩,(R u47 (R u44 Z2171 44) 47),Z3729,(R Z6527 u119 119)⟩,⟨(R u91 Z973 91),(R u37 Z2706 37),Z5409,(R Z6820 u99 99)⟩,⟨Z1158,(R u121 (R u91 Z3040 91) 121),(R Z5793 u42 42),(R Z7037 u71 71)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7263 u99 99) u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1553,Z3445,(R (R Z6162 u71 71) u119 119)⟩,⟨⟨(R u46 Z689 46),(R (R Z7658 u99 99) u119 119),(R u46 Z689 46),(R u46 Z689 46)⟩,(R (R u47 (R (R Z2406 u39 39) u45 45) 47) u48 48),Z3817,Z6720⟩,⟨Z1030,Z2797,Z5470,(R Z6883 u119 119)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z3155 u109 109) u117 117),(R Z5863 u120 120),(R (R Z7066 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7116 u71 71) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1358,(R (R Z3262 u111 111) u119 119),Z5986⟩,⟨⟨Z406,Z7352,Z406,Z406⟩,(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),Z3602,(R Z6350 u85 85)⟩,⟨(R u80 Z815 80),(R Z2642 u119 119),(R (R Z5022 u42 42) u48 48),(R Z6755 u99 99)⟩,⟨Z1103,(R u121 Z2930 121),(R (R Z5718 u42 42) u48 48),Z6931⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z7177,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,(R u91 Z1423 91),(R Z3316 u120 120),Z6086⟩,⟨⟨Z508,Z7519,Z508,Z508⟩,(R u44 Z1838 44),Z3647,(R (R Z6441 u85 85) u119 119)⟩,⟨Z907,Z2662,(R Z5268 u42 42),Z6802⟩,⟨Z1135,(R u121 Z2975 121),(R Z5773 u48 48),(R Z6980 u119 119)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z7226 u85 85),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1513,Z3378,(R Z6126 u71 71)⟩,⟨⟨(R Z642 u45 45),(R Z7587 u85 85),(R Z642 u45 45),(R Z642 u45 45)⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3746,(R (R Z6593 u99 99) u119 119)⟩,⟨Z1002,(R u37 Z2716 37),Z5431,(R Z6830 u99 99)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R u44 Z3069 44),(R (R (R Z5798 u42 42) u48 48) u120 120),(R Z7042 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7292 u119 119),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1590 91),Z3456,Z6185⟩,⟨⟨(R u80 Z698 80),(R Z7687 u119 119),(R u80 Z698 80),(R u80 Z698 80)⟩,Z2541,Z3825,(R Z6729 u119 119)⟩,⟨Z1034,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5495 u120 120),(R Z6890 u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3173,Z5872,(R (R Z7086 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7125 u71 71),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1379 91),Z3266,Z6018⟩,⟨⟨(R u65 Z441 65),(R Z7490 u85 85),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1786 u33 33) u39 39),Z3618,Z6386⟩,⟨(R u80 (R Z824 u72 72) 80),Z2649,(R Z5098 u120 120),Z6763⟩,⟨Z1107,(R u121 Z2934 121),(R Z5724 u42 42),Z6955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7204,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1447,Z3325,Z6098⟩,⟨⟨(R u91 Z548 91),Z7561,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u104 (R u103 Z2042 103) 104),Z3663,(R Z6458 u99 99)⟩,⟨Z930,Z2673,(R Z5336 u120 120),(R Z6806 u85 85)⟩,⟨Z1139,(R u121 Z2980 121),(R Z5779 u120 120),Z6989⟩⟩,⟨⟨⟨Z165,Z7237,Z165,Z165⟩,Z1526,Z3397,(R Z6153 u71 71)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7630 u85 85) u119 119),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R (R u44 (R Z2249 u42 42) 44) u48 48),Z3754,(R Z6701 u119 119)⟩,⟨Z1019,Z2762,(R Z5439 u120 120),Z6838⟩,⟨Z1208,(R Z3101 u108 108),(R (R Z5812 u42 42) u120 120),(R (R Z7051 u71 71) u119 119)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z7317,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1597 91),Z3495,Z6217⟩,⟨⟨Z705,(R Z7704 u99 99),Z705,Z705⟩,Z2568,Z3835,(R Z6734 u71 71)⟩,⟨Z1065,(R Z2830 u39 39),(R Z5533 u42 42),Z6906⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3193,Z5938,(R Z7094 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7104 u71 71) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1345,(R Z3209 u110 110),(R Z5959 u71 71)⟩,⟨⟨(R u8 Z306 8),Z7332,(R u8 Z306 8),(R u8 Z306 8)⟩,(R u80 Z1635 80),Z3522,(R Z6226 u119 119)⟩,⟨⟨Z724,(R Z7732 u119 119),Z724,Z724⟩,(R Z2588 u98 98),Z3868,(R Z6744 u71 71)⟩,⟨Z1096,Z2866,(R Z5604 u120 120),Z6916⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7143 u71 71) u99 99) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1388 91),Z3275,Z6038⟩,⟨⟨(R Z483 u42 42),(R Z7500 u85 85),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u34 Z1821 34),Z3635,Z6398⟩,⟨(R u1 Z836 1),Z2654,(R Z5159 u42 42),Z6775⟩,⟨Z1112,(R u121 Z2941 121),Z5750,(R (R Z6962 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7214,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1499 u85 85),Z3355,(R Z6113 u71 71)⟩,⟨⟨(R u80 Z596 80),(R Z7575 u85 85),(R u80 Z596 80),(R u80 Z596 80)⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3697,Z6518⟩,⟨Z935,(R Z2698 u120 120),(R Z5404 u120 120),(R (R Z6816 u85 85) u119 119)⟩,⟨Z1148,(R u57 (R u27 Z3015 27) 57),(R (R Z5789 u42 42) u48 48),(R Z7008 u99 99)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z7247,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1547,Z3420,(R Z6158 u71 71)⟩,⟨⟨(R u46 Z680 46),Z7642,(R u46 Z680 46),(R u46 Z680 46)⟩,(R u47 Z2401 47),Z3810,Z6717⟩,⟨Z1027,(R Z2777 u38 38),(R Z5460 u120 120),Z6878⟩,⟨Z1232,(R u121 Z3132 121),Z5854,(R Z7057 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7109 u71 71) u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1354,Z3233,Z5974⟩,⟨⟨(R u8 Z359 8),(R Z7344 u99 99),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u80 Z1649 80),Z3579,(R Z6257 u99 99)⟩,⟨⟨(R u80 Z751 80),(R (R Z7794 u99 99) u119 119),(R u80 Z751 80),(R u80 Z751 80)⟩,(R Z2593 u98 98),Z4953,Z6750⟩,⟨Z1100,(R Z2884 u40 40),(R Z5703 u120 120),(R Z6923 u99 99)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z7169 u71 71),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u27 Z1404 27),Z3302,Z6054⟩,⟨⟨Z499,Z7509,Z499,Z499⟩,(R u44 (R u34 Z1832 34) 44),Z3642,(R Z6408 u85 85)⟩,⟨Z883,Z2659,(R Z5163 u42 42),Z6794⟩,⟨Z1132,(R u57 Z2947 57),(R (R Z5757 u42 42) u120 120),Z6971⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7223 u85 85),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1507,Z3373,(R Z6122 u71 71)⟩,⟨⟨(R u80 Z608 80),(R Z7584 u85 85),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u47 (R u44 Z2175 44) 47),Z3742,(R Z6585 u99 99)⟩,⟨(R u91 Z980 91),(R u37 Z2710 37),(R Z5412 u120 120),Z6826⟩,⟨Z1164,(R u121 (R u91 Z3041 91) 121),(R Z5794 u42 42),(R Z7039 u71 71)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z7287,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u27 Z1572 27),Z3446,(R Z6165 u71 71)⟩,⟨⟨(R u46 Z690 46),(R Z7659 u99 99),(R u46 Z690 46),(R u46 Z690 46)⟩,(R u104 (R u80 Z2481 80) 104),Z3820,(R Z6722 u99 99)⟩,⟨Z1031,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z5475 u42 42),(R Z6884 u71 71)⟩,⟨(R (R Z1253 u72 72) u120 120),Z3158,(R Z5869 u120 120),(R (R Z7082 u71 71) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7117 u71 71),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1363 27),(R (R Z3263 u111 111) u119 119),(R Z5993 u99 99)⟩,⟨⟨(R u1 Z411 1),(R Z7366 u99 99),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u34 (R Z1735 u33 33) 34) u38 38),Z3603,Z6353⟩,⟨(R u80 Z816 80),(R (R Z2646 u99 99) u119 119),(R Z5023 u42 42),Z6760⟩,⟨Z1104,(R u121 Z2931 121),(R Z5719 u42 42),Z6947⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7186 u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1424 91),Z3317,(R Z6093 u119 119)⟩,⟨⟨Z509,(R Z7535 u99 99),Z509,Z509⟩,(R u104 Z1863 104),Z3649,(R Z6446 u85 85)⟩,⟨Z908,Z2664,Z5314,Z6803⟩,⟨Z1136,(R u121 Z2976 121),Z5774,Z6981⟩⟩,⟨⟨⟨Z141,Z7227,Z141,Z141⟩,Z1521,Z3380,(R (R Z6133 u71 71) u99 99)⟩,⟨⟨(R Z643 u45 45),(R (R Z7602 u85 85) u99 99),(R Z643 u45 45),(R Z643 u45 45)⟩,(R u44 Z2233 44),Z3749,(R (R Z6594 u99 99) u119 119)⟩,⟨Z1005,Z2753,Z5432,Z6835⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R u44 Z3072 44),(R (R Z5799 u42 42) u48 48),(R (R Z7044 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z7307 u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1591 91),Z3488,Z6186⟩,⟨⟨(R u80 Z699 80),(R Z7701 u99 99),(R u80 Z699 80),(R u80 Z699 80)⟩,(R u34 Z2553 34),Z3829,Z6730⟩,⟨Z1035,Z2813,Z5510,(R (R Z6892 u71 71) u99 99)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u46 Z3174 46),(R Z5882 u71 71),(R Z7091 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7126 u71 71) u119 119),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1383 91),Z3268,(R Z6021 u119 119)⟩,⟨⟨(R u65 Z443 65),(R (R Z7492 u85 85) u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1787 u33 33) u39 39),Z3619,Z6388⟩,⟨(R u80 (R Z827 u72 72) 80),Z2650,(R Z5106 u42 42),Z6765⟩,⟨Z1108,(R u121 Z2936 121),(R Z5739 u120 120),Z6956⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7206 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1455,Z3326,(R Z6101 u71 71)⟩,⟨⟨Z565,(R Z7562 u119 119),Z565,Z565⟩,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z3665,Z6477⟩,⟨Z931,Z2687,Z5346,(R Z6807 u85 85)⟩,⟨Z1140,(R u121 Z2981 121),Z5780,Z6991⟩⟩,⟨⟨⟨Z176,(R Z7239 u99 99),Z176,Z176⟩,Z1533,Z3399,(R Z6154 u71 71)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7634 u99 99),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R (R u46 (R (R (R Z2350 u38 38) u42 42) u45 45) 46) u48 48),Z3756,(R Z6702 u119 119)⟩,⟨Z1021,Z2764,Z5442,(R Z6852 u99 99)⟩,⟨(R u8 Z1209 8),(R Z3102 u108 108),(R (R Z5813 u42 42) u120 120),(R Z7052 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z7318 u119 119),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1606,Z3496,Z6221⟩,⟨⟨(R u80 Z708 80),Z7727,(R u80 Z708 80),(R u80 Z708 80)⟩,Z2578,Z3840,(R (R Z6735 u71 71) u85 85)⟩,⟨Z1066,Z2860,(R Z5542 u42 42),(R Z6908 u99 99)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3199,(R Z5946 u119 119),(R (R Z7095 u71 71) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7105 u71 71) u85 85) u119 119),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1347,(R Z3210 u110 110),(R Z5960 u71 71)⟩,⟨⟨(R Z326 u39 39),(R Z7334 u99 99),(R Z326 u39 39),(R Z326 u39 39)⟩,(R u80 Z1640 80),Z3524,Z6237⟩,⟨⟨(R u47 Z739 47),(R Z7791 u99 99),(R u47 Z739 47),(R u47 Z739 47)⟩,(R Z2590 u98 98),Z3875,(R Z6745 u71 71)⟩,⟨Z1097,Z2868,(R (R Z5618 u42 42) u48 48),Z6918⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z7144 u71 71) u99 99),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u91 Z1389 91),Z3277,Z6040⟩,⟨⟨(R Z484 u42 42),Z7501,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u34 Z1822 34),Z3637,Z6400⟩,⟨(R u65 Z859 65),Z2655,(R Z5160 u42 42),Z6776⟩,⟨Z1113,(R u121 Z2943 121),Z5751,(R Z6967 u85 85)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7215 u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1500,Z3357,(R Z6115 u71 71)⟩,⟨⟨(R u80 Z602 80),(R (R Z7576 u85 85) u119 119),(R u80 Z602 80),(R u80 Z602 80)⟩,(R (R Z2167 u98 98) u108 108),Z3699,Z6520⟩,⟨(R u91 Z964 91),(R Z2699 u120 120),Z5405,(R Z6817 u85 85)⟩,⟨Z1151,(R u121 (R u91 Z3029 91) 121),(R Z5790 u42 42),Z7031⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7261 u99 99),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1549,Z3441,(R Z6159 u71 71)⟩,⟨⟨(R u46 Z681 46),(R Z7656 u99 99),(R u46 Z681 46),(R u46 Z681 46)⟩,(R (R u47 (R (R Z2403 u39 39) u45 45) 47) u48 48),Z3813,(R Z6718 u85 85)⟩,⟨Z1028,(R Z2778 u38 38),Z5465,(R Z6879 u119 119)⟩,⟨(R (R Z1250 u72 72) u120 120),(R u121 Z3138 121),(R Z5857 u120 120),(R (R Z7059 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z7114 u71 71),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,Z1355,(R (R Z3258 u111 111) u119 119),(R Z5978 u85 85)⟩,⟨⟨(R u8 Z365 8),Z7350,(R u8 Z365 8),(R u8 Z365 8)⟩,(R u80 Z1652 80),Z3598,Z6277⟩,⟨⟨(R u80 Z753 80),(R Z7795 u99 99),(R u80 Z753 80),(R u80 Z753 80)⟩,Z2600,(R Z4982 u42 42),(R Z6751 u85 85)⟩,⟨Z1101,(R Z2885 u40 40),(R Z5708 u42 42),Z6929⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7170 u71 71) u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1421 91),Z3309,Z6058⟩,⟨⟨Z506,Z7511,Z506,Z506⟩,(R u44 (R u34 Z1833 34) 44),Z3644,(R Z6434 u85 85)⟩,⟨Z904,Z2660,(R Z5179 u120 120),Z6795⟩,⟨Z1133,(R u121 Z2973 121),(R Z5760 u42 42),(R Z6973 u99 99)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7224 u85 85),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1509,Z3375,(R Z6123 u71 71)⟩,⟨⟨(R Z615 u108 108),(R Z7585 u85 85),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z2219 u108 108) u111 111),Z3743,(R Z6586 u99 99)⟩,⟨Z989,(R u37 Z2712 37),(R Z5422 u42 42),(R Z6827 u119 119)⟩,⟨(R (R Z1196 u85 85) u119 119),Z3052,(R Z5795 u42 42),(R (R Z7040 u71 71) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7288 u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1580 91),Z3447,Z6169⟩,⟨⟨(R u46 Z691 46),(R Z7685 u119 119),(R u46 Z691 46),(R u46 Z691 46)⟩,(R u57 Z2499 57),Z3823,Z6727⟩,⟨Z1032,(R (R Z2801 u117 117) u120 120),Z5483,(R Z6885 u71 71)⟩,⟨Z1254,(R u46 Z3166 46),(R Z5870 u120 120),(R Z7083 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7119 u71 71) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1377 27),Z3264,Z6014⟩,⟨⟨(R u65 Z434 65),(R (R Z7368 u99 99) u119 119),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u34 (R Z1736 u33 33) 34) u42 42),Z3604,Z6354⟩,⟨(R u80 Z819 80),Z2647,(R (R Z5025 u42 42) u120 120),Z6761⟩,⟨Z1105,(R u121 Z2932 121),(R (R Z5721 u42 42) u120 120),Z6948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7187,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1429 91),Z3321,(R Z6094 u119 119)⟩,⟨⟨Z510,(R Z7536 u99 99),Z510,Z510⟩,(R (R (R Z1868 u98 98) u99 99) u108 108),Z3651,(R Z6448 u85 85)⟩,⟨Z909,Z2665,Z5321,(R Z6804 u119 119)⟩,⟨Z1137,(R u121 Z2978 121),(R Z5775 u120 120),(R Z6983 u99 99)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z7229 u99 99),(R u8 Z148 8),(R u8 Z148 8)⟩,Z1524,Z3382,(R (R Z6134 u71 71) u99 99)⟩,⟨⟨(R Z665 u69 69),(R (R Z7604 u85 85) u99 99),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R u44 (R Z2244 u42 42) 44) u48 48),Z3750,Z6690⟩,⟨Z1016,Z2758,(R Z5434 u42 42),Z6836⟩,⟨Z1201,(R Z3099 u108 108),(R (R Z5803 u42 42) u120 120),(R Z7049 u71 71)⟩⟩,⟨⟨⟨Z247,Z7309,Z247,Z247⟩,(R u91 Z1592 91),Z3491,Z6189⟩,⟨⟨(R u80 Z700 80),(R Z7702 u99 99),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 Z2557 34),Z3830,(R Z6731 u71 71)⟩,⟨Z1039,Z2817,Z5515,Z6901⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u46 Z3175 46),Z5906,(R Z7092 u71 71)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7127 u71 71),Z35,Z35⟩,(R u91 Z1384 91),Z3269,(R Z6029 u71 71)⟩,⟨⟨Z459,(R Z7497 u85 85),Z459,Z459⟩,(R (R Z1788 u33 33) u39 39),Z3620,Z6390⟩,⟨(R u80 (R Z828 u72 72) 80),Z2651,(R Z5123 u120 120),(R Z6766 u85 85)⟩,⟨Z1109,(R u121 Z2937 121),(R Z5747 u120 120),(R Z6957 u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7211,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1476,Z3327,(R Z6103 u71 71)⟩,⟨⟨(R u44 Z580 44),(R Z7564 u119 119),(R u44 Z580 44),(R u44 Z580 44)⟩,(R (R (R Z2086 u33 33) u42 42) u45 45),Z3666,Z6482⟩,⟨Z932,Z2688,(R Z5369 u120 120),(R (R Z6809 u85 85) u99 99)⟩,⟨Z1141,(R u121 Z2982 121),(R Z5783 u120 120),(R Z7005 u99 99)⟩⟩,⟨⟨⟨Z177,Z7244,Z177,Z177⟩,Z1536,Z3413,(R Z6155 u71 71)⟩,⟨⟨Z671,Z7639,Z671,Z671⟩,(R (R u46 (R (R (R Z2351 u38 38) u42 42) u45 45) 46) u48 48),Z3757,(R Z6704 u119 119)⟩,⟨Z1022,Z2771,Z5448,(R Z6853 u99 99)⟩,⟨(R u8 Z1211 8),(R Z3103 u108 108),(R Z5814 u42 42),(R Z7054 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7319,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1621,Z3517,Z6222⟩,⟨⟨(R u80 Z709 80),Z7729,(R u80 Z709 80),(R u80 Z709 80)⟩,Z2580,Z3841,(R Z6736 u71 71)⟩,⟨Z1067,Z2861,(R (R Z5552 u42 42) u48 48),Z6913⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z3205 u110 110),Z5954,(R (R Z7096 u71 71) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15632 ok15632)
