import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893987373086) (lf 57349) (lf 57349)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 7449731143) (lf 13154091076) (lf 7449731143) (lf 7449731143)) (lf 16443547829)) (node (node (lf 900812294652502148) (lf 954868683447631936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 516119) (lf 9372062987713613070400) (lf 516119) (lf 516119)) (node (lf 6241869907) (lf 891820486949388356) (lf 6241869907) (lf 6241869907)) (lf 70926889590849)) (node (node (lf 1253513) (lf 1135039060579942512) (lf 1253513) (lf 1253513)) (node (lf 68723839311917) (lf 15838666860) (lf 68723839311917) (lf 68723839311917)) (lf 7584129097) (lf 3260741)) (node (node (lf 15369314437) (lf 125356808634426) (lf 15369314437) (lf 15369314437)) (node (lf 1859779) (lf 891787498379329544) (lf 1859779) (lf 1859779)) (lf 1144046262788341934) (lf 10469531676))) (node (node (node (lf 1138823) (lf 1026927928699289640) (lf 1138823) (lf 1138823)) (node (lf 26941189365801) (lf 9298239962830412316700) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 770140) (lf 14698569875) (lf 14698569875)) (lf 8523849851)) (node (node (lf 14161207443) (lf 963880280748900424) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9150666050922397696102) (lf 1515577) (lf 1515577)) (lf 52232909938719) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 98966515908636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472877) (lf 882803945067020336) (lf 139101174472877) (lf 139101174472877)) (lf 909419) (lf 3293521)) (node (node (lf 11745435815) (lf 136352864600136) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 107761669537806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 70926084186193) (lf 13422911560))) (node (node (node (lf 1122437) (lf 878307492130979886) (lf 1122437) (lf 1122437)) (node (lf 106114751783081) (lf 8486529186987256873000) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 891790800135438350) (lf 134704470204565) (lf 134704470204565)) (lf 68727732019293)) (node (node (lf 7822122132367603810436) (lf 1026937276360065108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 12013649934) (lf 12416524441) (lf 12416524441)) (lf 7852564549) (lf 3326235)) (node (node (lf 1302559) (lf 95668786282536) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 12013535312) (lf 8523341855) (lf 8523341855)) (lf 130307900350637) (lf 3514795)) (node (node (lf 12416589993) (lf 138554572243056) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 129752305074196) (lf 5436416069) (lf 5436416069)) (lf 2007267) (lf 16913031292))) (node (node (node (lf 13355835527) (lf 1035926879670681652) (lf 13355835527) (lf 13355835527)) (node (lf 1482931) (lf 9150485875051465343020) (lf 1482931) (lf 1482931)) (node (lf 2040023) (lf 7231970438291049119770) (lf 2040023) (lf 2040023)) (lf 2089087)) (node (node (lf 14429642887) (lf 1035953271707844708) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 13153894451) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143297191) (lf 3359031)) (node (node (lf 1581213) (lf 131952938975276) (lf 1581213) (lf 1581213)) (node (lf 11806492703664705601592) (lf 5682263782215928414216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9298226494919463764140) (lf 3539315)) (node (node (lf 4094042157) (lf 9150341751067296202780) (lf 4094042157) (lf 4094042157)) (node (lf 1679555) (lf 11811815472) (lf 1679555) (lf 1679555)) (lf 8121131109) (lf 1143997877564981272)))) (node (node (node (node (lf 155655) (lf 954870333990141982) (lf 155655) (lf 155655)) (node (lf 105015240155279) (lf 8855301932278463594524) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 13154385988) (lf 7449731087) (lf 7449731087)) (lf 1040503)) (node (node (lf 1216014782356905990) (lf 1035933476740448320) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515687) (lf 9150611991234194735176) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 108857960038470) (lf 6376087579) (lf 6376087579)) (lf 14167680482238421401664)) (node (node (lf 32437673631771) (lf 1135043458626453624) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 15972884590) (lf 68723570810909) (lf 68723570810909)) (lf 6778593321) (lf 3227975)) (node (node (lf 15369412741) (lf 109964048269376) (lf 15369412741) (lf 15369412741)) (node (lf 11953868501719538221060) (lf 74772965359624) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 70926084202605) (lf 11275427880))) (node (node (node (lf 1204363) (lf 1080971124227833896) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 8855193846986918133790) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 15838576734) (lf 46734814781461) (lf 46734814781461)) (lf 17114833147)) (node (node (lf 46730922074131) (lf 1080973871060746312) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639541) (lf 9372081028500401651824) (lf 8120639541) (lf 8120639541)) (lf 12913288357382577569822) (lf 3244303)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 98418102616112) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906726115) (lf 3359063)) (node (node (lf 15503515811) (lf 138552693194836) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 9530228750) (lf 127008023044231) (lf 127008023044231)) (lf 8657969201) (lf 14228676692))) (node (node (node (lf 1613957) (lf 1080959577409585198) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 9150620980841263448104) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 693635712649740308) (lf 52232641372183) (lf 52232641372183)) (lf 70926889361469)) (node (node (lf 7822230220957885309060) (lf 1080980471888609364) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 9933086740) (lf 1531963) (lf 1531963)) (lf 15369789637) (lf 3162411)) (node (node (lf 10671579287) (lf 125355600674856) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 84671522357256) (lf 17114341567) (lf 17114341567)) (lf 132507057823917) (lf 3195245)) (node (node (lf 3154485283) (lf 139654889193596) (lf 3154485283) (lf 3154485283)) (node (lf 13490512069) (lf 103364428267546) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 810731505138958360))) (node (node (node (lf 40134926082057) (lf 1135006071473012788) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 882802289357127728) (lf 2040021) (lf 2040021)) (lf 140204578824383)) (node (node (lf 31337759285257) (lf 1117018065000661092) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 13289021510) (lf 35738222026781) (lf 35738222026781)) (lf 1108016365720617126) (lf 3359035)) (node (node (lf 1859747) (lf 102266258800686) (lf 1859747) (lf 1859747)) (node (lf 12953559225) (lf 666607517949919240) (lf 12953559225) (lf 12953559225)) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 12685025453) (lf 7822194192156302082076) (lf 12685025453) (lf 12685025453)) (node (lf 1794243) (lf 130853695766576) (lf 1794243) (lf 1794243)) (lf 8389566549) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 1116999920575774750) (lf 548883) (lf 548883)) (node (lf 131404458745999) (lf 8855392004271011168284) (lf 131404458745999) (lf 131404458745999)) (node (lf 184725470322766) (lf 129755660517446) (lf 184725470322766) (lf 184725470322766)) (lf 2089207)) (node (node (lf 95668115988618) (lf 1116998270033264704) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466535) (lf 9150666034429723279432) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 1062958370959114310) (lf 16846119067) (lf 16846119067)) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 1144052856904466556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399665309) (lf 806241099852414990) (lf 103916399665309) (lf 103916399665309)) (lf 8120770601) (lf 3244363)) (node (node (lf 1026919682362589316) (lf 126456722931776) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 125908377215173) (lf 74775381377032) (lf 125908377215173) (lf 125908377215173)) (lf 7584211025) (lf 11678081070))) (node (node (node (lf 1597587) (lf 1144006673658003496) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 8855247895680004816936) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 15838740588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816747)) (node (node (lf 46732801155093) (lf 1117002671837872200) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 12013600776) (lf 3825541145) (lf 3825541145)) (lf 15772475619) (lf 3277077)) (node (node (lf 51131384569877) (lf 136349911810076) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808193998979228) (lf 1112519962998456388) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1941613) (lf 3178845)) (node (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 84672327663636) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175186156) (lf 15436177510))) (node (node (node (lf 4764803079) (lf 1135014320159031342) (lf 4764803079) (lf 4764803079)) (node (lf 8855301943827497320616) (lf 7084360466799689891884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 882786896999645204) (lf 14430036119) (lf 14430036119)) (lf 139105067180221)) (node (node (lf 5838725143) (lf 1144030862913814612) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 11811577904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443547845) (lf 3178801)) (node (node (lf 12819095695) (lf 138549740404776) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 108860778528776) (lf 12819226783) (lf 12819226783)) (lf 139104127590605) (lf 3342701)) (node (node (lf 3959808035) (lf 7084360455804573614104) (lf 3959808035) (lf 3959808035)) (node (lf 110514207752328) (lf 10335518746) (lf 110514207752328) (lf 110514207752328)) (lf 2056403) (lf 954870333587488792))) (node (node (node (lf 9740205152083657170948) (lf 878307492936286266) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685090997) (lf 8486403096093294919738) (lf 12685090997) (lf 12685090997)) (node (lf 16711852185) (lf 8707755012281399296048) (lf 16711852185) (lf 16711852185)) (lf 140204243271870)) (node (node (lf 10268893333) (lf 1080990367493259366) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 753715) (lf 68723570860085) (lf 68723570860085)) (lf 6913040425) (lf 3375425)) (node (node (lf 12148121763) (lf 131953073193006) (lf 12148121763) (lf 12148121763)) (node (lf 1597507) (lf 8707556831907562078216) (lf 1597507) (lf 1597507)) (lf 140203907735783) (lf 3416479)) (node (node (lf 129754989985965) (lf 6862999529118679597084) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925259) (lf 12617121852) (lf 1925259) (lf 1925259)) (lf 16980582645) (lf 900827138327379996)))) (node (node (node (node (lf 1138821) (lf 878307491728326696) (lf 1138821) (lf 1138821)) (node (lf 1071961176731410574) (lf 9150611967044938924060) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 770128) (lf 14698586323) (lf 14698586323)) (lf 8658034745)) (node (node (lf 10134659219) (lf 1144019867797536832) (lf 10134659219) (lf 10134659219)) (node (lf 2023615) (lf 9150621006130030886998) (lf 2023615) (lf 2023615)) (node (lf 1567303803656110108) (lf 130849266450512) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3383707)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557138605) (lf 81370034888724) (lf 106115557138605) (lf 106115557138605)) (lf 1925227) (lf 3178833)) (node (node (lf 3154452519) (lf 139650862661696) (lf 3154452519) (lf 3154452519)) (node (lf 8412670170696942895236) (lf 81373390077966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856716849) (lf 12483387450))) (node (node (node (lf 1409359877) (lf 1080958477897957420) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678124) (lf 8486403086197690269736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 117112149942421) (lf 792711605111881742) (lf 117112149942421) (lf 117112149942421)) (lf 9372081034554964132026)) (node (node (lf 99516339626131) (lf 1144024265844047944) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 882803942382665736) (lf 12416622745) (lf 12416622745)) (lf 7315693667) (lf 3162395)) (node (node (lf 12684861595) (lf 131951999451166) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 12013240400) (lf 4362592287) (lf 4362592287)) (lf 13429788193594314407980) (lf 3162463)) (node (node (lf 3825541129) (lf 139653278580836) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 108861583835156) (lf 40136939708425) (lf 40136939708425)) (lf 16175169712) (lf 16107724912))) (node (node (node (lf 11208302727) (lf 954870335466537012) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564863656) (lf 7822257251347178405932) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150857) (lf 81370169344020) (lf 14430150857) (lf 14430150857)) (lf 139105000128700)) (node (node (lf 10671546515) (lf 1117010364661170262) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 12616958003) (lf 855787295844221082) (lf 855787295844221082)) (lf 7449927751) (lf 3375413)) (node (node (lf 1302681) (lf 102266124582956) (lf 1302681) (lf 1302681)) (node (lf 1581121) (lf 129751499767816) (lf 1581121) (lf 1581121)) (lf 9298240007368016167116) (lf 3285391)) (node (node (lf 1342130966160048162) (lf 7379454319987958022172) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745539) (lf 10335813658) (lf 745539) (lf 745539)) (lf 1728691) (lf 1116976279800709144))) (node (node (node (lf 900803497552822404) (lf 1116994971498381370) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685058197) (lf 9150666030031676768320) (lf 12685058197) (lf 12685058197)) (node (lf 16711753881) (lf 7305793462074738245692) (lf 16711753881) (lf 16711753881)) (lf 70927023808625)) (node (node (lf 1253525) (lf 1144040762276560998) (lf 1253525) (lf 1253525)) (node (lf 35738221977645) (lf 1466462) (lf 35738221977645) (lf 35738221977645)) (lf 8121016393) (lf 3547567)) (node (node (lf 11611218053) (lf 131953475846196) (lf 11611218053) (lf 11611218053)) (node (lf 811075) (lf 7231970428395444469768) (lf 811075) (lf 811075)) (lf 140203773452463) (lf 3309953)) (node (node (lf 3288719375) (lf 9297969746852769595420) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 130854501072956) (lf 6376005711) (lf 6376005711)) (lf 16980549861) (lf 1080949681804935196))))) (node (node (node (node (node (lf 155653) (lf 878307491057238046) (lf 155653) (lf 155653)) (node (lf 7449468943) (lf 7379562406379015110684) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 13154107460) (lf 5302181903) (lf 5302181903)) (lf 16443416757)) (node (node (lf 1171595) (lf 954870336271843392) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 9372081002112122585152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 1062957271447371844) (lf 8255152219) (lf 8255152219)) (lf 70926889525313)) (node (node (lf 1515673) (lf 1144046255204073539) (lf 1515673) (lf 1515673)) (node (lf 68723839311901) (lf 16577822828) (lf 68723839311901) (lf 68723839311901)) (lf 7584129065) (lf 3293509)) (node (node (lf 12148121733) (lf 131953878499386) (lf 12148121733) (lf 12148121733)) (node (lf 1613893) (lf 891787499184635912) (lf 1613893) (lf 1613893)) (lf 1144045712696983726) (lf 13087506460))) (node (node (node (lf 1204359) (lf 1035920282600914984) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 9372026939125384740892) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 15838576732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615723)) (node (node (lf 14161240211) (lf 963880284506996808) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 9372026979807314968678) (lf 4362543157) (lf 4362543157)) (lf 69825364418591) (lf 3326217)) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472861) (lf 1112496871911751728) (lf 139101174472861) (lf 139101174472861)) (lf 876643) (lf 3342673)) (node (node (lf 11342766215) (lf 138551887888456) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 108861181181966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084186161) (lf 13422362691))) (node (node (node (lf 13221568645) (lf 900827139535339566) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849705) (lf 8855464068462118993960) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098995421161226388) (lf 1062927584633536526) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926889558077)) (node (node (lf 7822230220957885309074) (lf 1035944471856726100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622825) (lf 16577052686) (lf 16711622825) (lf 16711622825)) (lf 13134604257418382426180) (lf 3490077)) (node (node (lf 17044242358287) (lf 102265856147496) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575611) (lf 16576938064) (lf 12953575611) (lf 12953575611)) (lf 139104127639725) (lf 3539301)) (node (node (lf 11879653513) (lf 139654083887216) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 130851816718356) (lf 44535120437257) (lf 44535120437257)) (lf 2007251) (lf 17046790270))) (node (node (node (lf 13355901063) (lf 1080971125033140276) (lf 13355901063) (lf 13355901063)) (node (lf 1532083) (lf 9371846803936382615596) (lf 1532083) (lf 1532083)) (node (lf 1761433) (lf 8781496940485470027802) (lf 1761433) (lf 1761433)) (lf 70927023726687)) (node (node (lf 7895918115861830975622) (lf 1080989264223535204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 13154803780) (lf 1548349) (lf 1548349)) (lf 1108016365720846534) (lf 3408183)) (node (node (lf 1581209) (lf 136350985551916) (lf 1581209) (lf 1581209)) (node (lf 12953575613) (lf 7231790284410349322248) (lf 12953575613) (lf 12953575613)) (lf 9298240007367613317292) (lf 3252619)) (node (node (lf 7315267629) (lf 6641602571436743295004) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 11811913776) (lf 1794253) (lf 1794253)) (lf 8121131093) (lf 878288799225069596)))) (node (node (node (node (lf 286727) (lf 1026927928028200990) (lf 286727) (lf 286727)) (node (lf 131404458762415) (lf 8412616103305648078876) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271052884099144) (lf 13288210502) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 974951)) (node (node (lf 1216014783430647814) (lf 1035935129564659776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515671) (lf 9371972920119112007752) (lf 1515671) (lf 1515671)) (node (lf 6107586587) (lf 1062958370958999622) (lf 6107586587) (lf 6107586587)) (lf 14167680481138641338432)) (node (node (lf 10404368998033204142098) (lf 1144050654123114616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 16577839214) (lf 68723570745373) (lf 68723570745373)) (lf 8121098313) (lf 3293511)) (node (node (lf 810742502202294404) (lf 116561118134336) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 11953940559313576148996) (lf 74773099577352) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129856946257) (lf 13087604776))) (node (node (node (lf 1335435) (lf 1116999921246863400) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 8855473070163815612446) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 15972810846) (lf 64327672045637) (lf 64327672045637)) (lf 16980599019)) (node (node (lf 46731190509587) (lf 1080973869248479299) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543145) (lf 9372081032898448162936) (lf 4362543145) (lf 4362543145)) (lf 12913288357382309134366) (lf 3260687)) (node (node (lf 33537051025429) (lf 125354795368476) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697964) (lf 1112497972765573188) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16846266603) (lf 3408215)) (node (node (lf 11745419399) (lf 125358687682646) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789314) (lf 129751902421006) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7583965233) (lf 14362894422))) (node (node (node (lf 1105927) (lf 1080971124630487086) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 9150666016837537234984) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 8781343814799604269076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329366109)) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 16577101844) (lf 4094124059) (lf 4094124059)) (lf 134706081079493) (lf 3195179)) (node (node (lf 10671579279) (lf 126455112319016) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 96766150443016) (lf 12819325103) (lf 12819325103)) (lf 139104396091597) (lf 3244397)) (node (node (lf 3959808045) (lf 6346382606463792283672) (lf 3959808045) (lf 3959808045)) (node (lf 110514274869385) (lf 107762474844186) (lf 110514274869385) (lf 110514274869385)) (lf 2023635) (lf 878300893584719896))) (node (node (node (lf 9740205143286557491204) (lf 1135014320561684532) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363716799950966136882) (lf 9298023803242437673012) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1745049) (lf 882802290296651824) (lf 1745049) (lf 1745049)) (lf 140204511772910)) (node (node (lf 1261038683667218452) (lf 1135032463510175844) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 16577511494) (lf 68723839311931) (lf 68723839311931)) (lf 7584145509) (lf 3440955)) (node (node (lf 11611218083) (lf 105564793733166) (lf 11611218083) (lf 11611218083)) (node (lf 12953559217) (lf 8707529810309797806088) (lf 12953559217) (lf 12953559217)) (lf 110621361578709332567638062) (lf 3506553)) (node (node (lf 15906250925) (lf 8855211860285916020764) (lf 15906250925) (lf 15906250925)) (node (lf 1925315) (lf 11812208688) (lf 1925315) (lf 1925315)) (lf 8389566517) (lf 864776899690758172)))) (node (node (node (node (lf 548899) (lf 1144001176099864606) (lf 548899) (lf 548899)) (node (lf 855780697969049742) (lf 9298113862040845713436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184725470322760) (lf 130855172161606) (lf 184725470322760) (lf 184725470322760)) (lf 2023655)) (node (node (lf 783713206178758790) (lf 1116999922857476160) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466519) (lf 9298239987019668127816) (lf 1466519) (lf 1466519)) (node (lf 137453652033690) (lf 1071965570348073030) (lf 137453652033690) (lf 137453652033690)) (lf 3416479)) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021045) (lf 98415820800014) (lf 139100906021045) (lf 139100906021045)) (lf 13282160192310947151912) (lf 3260747)) (node (node (lf 1026919682631024772) (lf 131954281152576) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 8412670172896167502018) (lf 1062924286098653192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7584210993) (lf 13087653934))) (node (node (node (lf 1597603) (lf 1144021519011135528) (lf 1597603) (lf 1597603)) (node (lf 62126769446953) (lf 8855274917277769089064) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308434414017740820) (lf 15972958318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114816731)) (node (node (lf 46732801187861) (lf 1135017066589290568) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 9127780360) (lf 8120639513) (lf 8120639513)) (lf 15504007331) (lf 3375385)) (node (node (lf 1279055281468424212) (lf 138548935098396) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1564735) (lf 135802840416324) (lf 1564735) (lf 1564735)) (lf 68726792429613) (lf 3195229)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 96766955749396) (lf 1646665) (lf 1646665)) (lf 132507124990128) (lf 15436636262))) (node (node (node (lf 4764852231) (lf 878307492533633076) (lf 4764852231) (lf 4764852231)) (node (lf 1080961229026328744) (lf 9297969755648862617644) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118211661586583) (lf 882786899415564308) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527037)) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 12013928496) (lf 105016045559963) (lf 105016045559963)) (lf 1099008066820260036) (lf 3211569)) (node (node (lf 855771350710796430) (lf 139649252048936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 9127460872) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3211631)) (node (node (lf 7181033507) (lf 7822284261949826400280) (lf 7181033507) (lf 7181033507)) (node (lf 647235) (lf 10335535130) (lf 647235) (lf 647235)) (lf 2056371) (lf 963853892469833752))) (node (node (node (lf 110512261111943) (lf 954865384912748602) (lf 110512261111943) (lf 110512261111943)) (node (lf 103916265447573) (lf 8855337977568157040698) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 96763197915184) (lf 2040009) (lf 2040009)) (lf 70927023841401)) (node (node (lf 10268893321) (lf 1117019160754192486) (lf 10268893321) (lf 10268893321)) (node (lf 33539064438813) (lf 1466460) (lf 33539064438813) (lf 33539064438813)) (lf 8121098343) (lf 3408193)) (node (node (lf 15369347235) (lf 102266661453876) (lf 15369347235) (lf 15369347235)) (node (lf 565315) (lf 8781343808202534502408) (lf 565315) (lf 565315)) (lf 132507192058031) (lf 3539325)) (node (node (lf 1433647) (lf 7084360458003596869660) (lf 1433647) (lf 1433647)) (node (lf 1053962173263921290) (lf 12617220156) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 16712114405) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 900827139132686376) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 8855473069064303984668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 15838576720) (lf 14295916691) (lf 14295916691)) (lf 13872528070710259515448)) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 8855473108646722584676) (lf 1368215) (lf 1368215)) (node (lf 1567320846287716380) (lf 130850474541136) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178761)) (node (node (lf 120407194820755) (lf 92369446043676) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557138589) (lf 81371847163924) (lf 106115557138589) (lf 106115557138589)) (lf 7449976939) (lf 3211601)) (node (node (lf 6912548903) (lf 125357748158536) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172895966150788) (lf 84671925010446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8657969261) (lf 13087752250))) (node (node (node (lf 4630585349) (lf 1080971124496269356) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333678120) (lf 8855337967672552390696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443416773) (lf 8781532962685419290638) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 99516339658901) (lf 1144024269602144328) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 1112497968739041288) (lf 16711622837) (lf 16711622837)) (lf 6778806341) (lf 3195163)) (node (node (lf 103914386186389) (lf 136350046027806) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 12013256784) (lf 8523358271) (lf 8523358271)) (lf 13429788193594314358828) (lf 3277151)) (node (node (lf 10920724719606218145800) (lf 131956831289446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436416071) (lf 9932767252) (lf 5436416071) (lf 5436416071)) (lf 111830139851395718072385586) (lf 16644137080))) (node (node (node (lf 13355786375) (lf 963869285632622644) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 9297996777246626889772) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 81370169442324) (lf 16711868629) (lf 16711868629)) (lf 139105000063164)) (node (node (lf 14429642899) (lf 1117010368419266646) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 12617932860) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 6912794663) (lf 3391797)) (node (node (lf 1581215) (lf 105564659515436) (lf 1581215) (lf 1581215)) (node (lf 70922862567481) (lf 130851011411976) (lf 70922862567481) (lf 70922862567481)) (lf 9298240007368016167084) (lf 3309935)) (node (node (lf 1342130966965370924) (lf 8412471988117571960860) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876611) (lf 103365904662576) (lf 876611) (lf 876611)) (lf 9224480056518695862450) (lf 1116999920173121560))) (node (node (node (lf 900812293645844612) (lf 1116999922454822970) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443220149) (lf 9298239982621621616704) (lf 16443220149) (lf 16443220149)) (node (lf 1117010369560772760) (lf 8781532987974186729532) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808577)) (node (node (lf 10268876937) (lf 1117024662070427760) (lf 10268876937) (lf 10268876937)) (node (lf 35738221977629) (lf 2023518) (lf 35738221977629) (lf 35738221977629)) (lf 8121016361) (lf 3178821)) (node (node (lf 15369347241) (lf 138550545711156) (lf 15369347241) (lf 15369347241)) (node (lf 1614019) (lf 7305793433487435923464) (lf 1614019) (lf 1614019)) (lf 1144046262788374758) (lf 10201686040)) (node (node (lf 7449485359) (lf 7084387479601361141788) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 12617515068) (lf 7449747535) (lf 7449747535)) (lf 16980549845) (lf 1116978478823964700))))) (node (node (node (node (node (lf 286725) (lf 900806796221415454) (lf 286725) (lf 286725)) (node (lf 97318524477583) (lf 7822284264148849655836) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 129755526299716) (lf 7449862223) (lf 7449862223)) (lf 9298276040562678857908)) (node (node (lf 1269899) (lf 1026926277485690944) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 8486529204579442917448) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 107760730112068) (lf 6241869851) (lf 6241869851)) (lf 70926621089857)) (node (node (lf 12416393353) (lf 1144046259834699888) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 15972810803) (lf 33538661785629) (lf 33538661785629)) (lf 8121000009) (lf 3342661)) (node (node (lf 15369412781) (lf 136351925076026) (lf 15369412781) (lf 15369412781)) (node (lf 55531042054213) (lf 891787499318853640) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 10604339230))) (node (node (node (lf 1335431) (lf 1035935127954047016) (lf 1335431) (lf 1335431)) (node (lf 62125695688749) (lf 9298275991627431346204) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 15972810844) (lf 1744981) (lf 1744981)) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 1026930679290298440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 9298276037806919712880) (lf 3825639465) (lf 3825639465)) (lf 12913288357382577635406) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 891811144321777712) (lf 139100905971869) (lf 139100905971869)) (lf 1007723) (lf 3391829)) (node (node (lf 15503532199) (lf 139651399532616) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 9530114062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129722499121) (lf 13423370312))) (node (node (node (lf 1220741) (lf 954858787842981934) (lf 1220741) (lf 1220741)) (node (lf 132504104607919) (lf 9150611973642008690728) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 6936669407425293664276) (lf 1761367) (lf 1761367)) (lf 70926889492573)) (node (node (lf 7822230218758660702340) (lf 1035944475614822484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 9932529684) (lf 16711622809) (lf 16711622809)) (lf 130307497681093) (lf 3440927)) (node (node (lf 52228882915343) (lf 105564391079976) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 78074452492296) (lf 12953575599) (lf 12953575599)) (lf 139104396091621) (lf 3309929)) (node (node (lf 12416524425) (lf 138555109113976) (lf 12416524425) (lf 12416524425)) (node (lf 4899512329) (lf 9933160468) (lf 4899512329) (lf 4899512329)) (lf 2007219) (lf 17047249022))) (node (node (node (lf 13356032135) (lf 1116991672963498036) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 7084387492795500675124) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 84670985928730) (lf 16711868617) (lf 16711868617)) (lf 69826438225983)) (node (node (lf 1253401) (lf 1080989267981631588) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 13154312260) (lf 35738222026805) (lf 35738222026805)) (lf 1108016365720846502) (lf 3424567)) (node (node (lf 105563720745112) (lf 138550008840236) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575601) (lf 7305577260705321746440) (lf 12953575601) (lf 12953575601)) (lf 1957999) (lf 3408249)) (node (node (lf 7315365933) (lf 6862963500321660567580) (lf 7315365933) (lf 7315365933)) (node (lf 1925325) (lf 11811930160) (lf 1925325) (lf 1925325)) (lf 8121131061) (lf 878296495806578716)))) (node (node (node (node (lf 548871) (lf 1080971123556745246) (lf 548871) (lf 548871)) (node (lf 131403519221903) (lf 8855337961075482624028) (lf 131403519221903) (lf 131403519221903)) (node (lf 184723389923400) (lf 13288308806) (lf 184723389923400) (lf 184723389923400)) (lf 974935)) (node (node (lf 86871016292486) (lf 1080969473014235200) (lf 86871016292486) (lf 86871016292486)) (node (lf 2023609) (lf 8855473093253559795784) (lf 2023609) (lf 2023609)) (node (lf 8255135771) (lf 1071965570347958342) (lf 8255135771) (lf 8255135771)) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 1144050657881211000) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 1466496) (lf 106115557187765) (lf 106115557187765)) (lf 8121098281) (lf 3162443)) (node (node (lf 1026919682631073954) (lf 117660629778496) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 117111747322053) (lf 74775381278728) (lf 117111747322053) (lf 117111747322053)) (lf 62129856946225) (lf 11543863340))) (node (node (node (lf 1597579) (lf 1134999474403246120) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 8855211866882985787432) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 1048670) (lf 51132995510293) (lf 51132995510293)) (lf 16980599003)) (node (node (lf 29139004497941) (lf 1080973874818842696) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 98418102820912) (lf 4362543129) (lf 4362543129)) (lf 6913040483) (lf 3293455)) (node (node (lf 51129237069845) (lf 126454307012636) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 107764152664132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16040943843) (lf 3424599)) (node (node (lf 15503581351) (lf 131955757547606) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 130851414065166) (lf 963880284776317062) (lf 963880284776317062)) (lf 70926083956785) (lf 15301959780))) (node (node (node (lf 1006706695) (lf 1116988374428614702) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607913) (lf 9372026945722454507560) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104419007622332438) (lf 7231916391796985692180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68726792364093)) (node (node (lf 2080579607) (lf 1117009268907638868) (lf 2080579607) (lf 2080579607)) (node (lf 4228341787) (lf 12013748250) (lf 4228341787) (lf 4228341787)) (lf 16443613413) (lf 3309867)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 103363220307976) (lf 12819325087) (lf 12819325087)) (lf 139104396091565) (lf 3260781)) (node (node (lf 7181033517) (lf 7084252369413516525592) (lf 7181033517) (lf 7181033517)) (node (lf 13490512009) (lf 108861986488346) (lf 13490512009) (lf 13490512009)) (lf 2023603) (lf 878307490654584856))) (node (node (node (lf 9740205152082650513412) (lf 1144013270727770164) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337364) (lf 8855337974269622157364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852233) (lf 8707746005082144538672) (lf 16711852233) (lf 16711852233)) (lf 1148555360443678910)) (node (node (lf 10330428896601853558792) (lf 1144039659006836836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504365) (lf 1466448) (lf 33539064504365) (lf 33539064504365)) (lf 8121016421) (lf 3506491)) (node (node (lf 12148088995) (lf 109962840309806) (lf 12148088995) (lf 12148088995)) (node (lf 12953526449) (lf 8781316786604770230280) (lf 12953526449) (lf 12953526449)) (lf 110621361578709332299202606) (lf 3187075)) (node (node (lf 130304812916909) (lf 9297933718055750565916) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 107764756545596) (lf 1925339) (lf 1925339)) (lf 7852564533) (lf 878307490923020316)))) (node (node (node (node (lf 9518817198302440767492) (lf 878296496611885096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176731410598) (lf 8486529180390187106332) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 13288603718) (lf 1728595) (lf 1728595)) (lf 2023639)) (node (node (lf 1204243) (lf 1135012668542779456) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 9372026963314640552008) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 108860241854534) (lf 68725718556701) (lf 68725718556701)) (lf 3514795)) (node (node (lf 102814874558611) (lf 105563317338136) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021037) (lf 135799216537614) (lf 139100906021037) (lf 139100906021037)) (lf 13282196226605658472488) (lf 3293515)) (node (node (lf 1026919682631073924) (lf 136352327729216) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 7822338331541218279556) (lf 1071931485487611912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 70926084202577) (lf 12080734260))) (node (node (node (lf 7158066364012550996100) (lf 1026927928967725100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681343016) (lf 8855301938875533361192) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916741) (lf 666610816350584846) (lf 14295916741) (lf 14295916741)) (lf 17114816699)) (node (node (lf 83418980840616371454885892) (lf 1135017065582231619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 16577003528) (lf 12953526453) (lf 12953526453)) (lf 8634112179769926238370) (lf 3408153)) (node (node (lf 1279072875734867994) (lf 139648446742556) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4362592315) (lf 108863664291910) (lf 4362592315) (lf 4362592315)) (lf 13429788193594314408036) (lf 3277149)) (node (node (lf 2751782921) (lf 136354743648356) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 103364025614356) (lf 44535120453701) (lf 44535120453701)) (lf 132507124990128) (lf 16107266160))) (node (node (node (lf 9597689991) (lf 900818890849321012) (lf 9597689991) (lf 9597689991)) (node (lf 1080969475564880044) (lf 7084387488397454164012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 891794096254402580) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105000128748)) (node (node (lf 10671562903) (lf 1026938375871692886) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 11812134960) (lf 138001394393243) (lf 138001394393243)) (lf 1892455) (lf 3244337)) (node (node (lf 12953313437) (lf 95669054717996) (lf 12953313437) (lf 12953313437)) (node (lf 17114325151) (lf 9127559176) (lf 17114325151) (lf 17114325151)) (lf 130307497500845) (lf 3244399)) (node (node (lf 7181131823) (lf 8855337958876459368472) (lf 7181131823) (lf 7181131823)) (node (lf 745551) (lf 129752707727386) (lf 745551) (lf 745551)) (lf 1859795) (lf 1026927927625547800))) (node (node (node (lf 110512261243017) (lf 1080966174479351866) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622741) (lf 8855337980866691924032) (lf 12416622741) (lf 12416622741)) (node (lf 1646745) (lf 1071953475720052784) (lf 1646745) (lf 1646745)) (lf 70927023841393)) (node (node (lf 10268876937) (lf 1117019164512288870) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 974940) (lf 68723570860077) (lf 68723570860077)) (lf 7584145481) (lf 3440961)) (node (node (lf 15369412771) (lf 105565196386356) (lf 15369412771) (lf 15369412771)) (node (lf 581699) (lf 7231916385199915925512) (lf 581699) (lf 581699)) (lf 140203907735727) (lf 3383707)) (node (node (lf 3288719399) (lf 8855247889082935050268) (lf 3288719399) (lf 3288719399)) (node (lf 15906480325) (lf 12617236540) (lf 15906480325) (lf 15906480325)) (lf 16712114389) (lf 963877533110681628)))) (node (node (node (node (lf 1335429) (lf 954870334661230632) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 9150620974244193681436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 15972810832) (lf 14698602707) (lf 14698602707)) (lf 16712114361)) (node (node (lf 14161191059) (lf 954873081494143048) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 9150621013826612281444) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 1071986461069115486) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3211529)) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472885) (lf 806241100657721370) (lf 139101174472885) (lf 139101174472885)) (lf 893035) (lf 3244369)) (node (node (lf 6912598055) (lf 126457259802696) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 96766553096206) (lf 1630279) (lf 1630279)) (lf 7584194641) (lf 12886040640))) (node (node (node (lf 4630683653) (lf 1116999921515298860) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 9150485872852442087464) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295802005) (lf 891790796914212878) (lf 14295802005) (lf 14295802005)) (lf 70926889607277)) (node (node (lf 117110136348821) (lf 963886877818667092) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 98415418146824) (lf 12953526441) (lf 12953526441)) (lf 7852630117) (lf 3277083)) (node (node (lf 12684861589) (lf 138549069316126) (lf 12684861589) (lf 12684861589)) (node (lf 4228341791) (lf 129754385449040) (lf 4228341791) (lf 4228341791)) (lf 132507057873125) (lf 3318163)) (node (node (lf 11879653543) (lf 136354877866086) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453641) (lf 9932865556) (lf 44535120453641) (lf 44535120453641)) (lf 2023669) (lf 16644595832))) (node (node (node (lf 10134610055) (lf 1026919680415924276) (lf 10134610055) (lf 10134610055)) (node (lf 434227) (lf 7379562415175108132908) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 1071938082557378580) (lf 14430150809) (lf 14430150809)) (lf 1139548161054703804)) (node (node (lf 10671546503) (lf 1135024766928781398) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 12617441340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407143526599) (lf 3506485)) (node (node (lf 12953297049) (lf 109962706092076) (lf 12953297049) (lf 12953297049)) (node (lf 70922862567473) (lf 9127854088) (lf 70922862567473) (lf 70922862567473)) (lf 8855504637150434525356) (lf 3391859)) (node (node (lf 1342130966965354530) (lf 8486258964412544385052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876635) (lf 107763951239216) (lf 876635) (lf 876635)) (lf 2007157) (lf 1134990678310223896))) (node (node (node (lf 7379454317793297612932) (lf 900825487919087680) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443154581) (lf 9372026958916594040896) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 891820483728162884) (lf 1794139) (lf 1794139)) (lf 70927023743041)) (node (node (lf 12416393365) (lf 1135039056821846128) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 15838576691) (lf 68723839311925) (lf 68723839311925)) (lf 6912811049) (lf 3195205)) (node (node (lf 12148088965) (lf 105565599039546) (lf 12148088965) (lf 12148088965)) (node (lf 1630403) (lf 882780299124572168) (lf 1630403) (lf 1630403)) (lf 1080995317913796782) (lf 13087473688)) (node (node (lf 61026184060943) (lf 7822257242551085383708) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 108864805060676) (lf 5436465167) (lf 5436465167)) (lf 16980549813) (lf 1134992876326379548))))) (node (node (node (node (node (lf 548869) (lf 900827138461597726) (lf 548869) (lf 548869)) (node (lf 131403519221927) (lf 8412580074508629049372) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 130855037943876) (lf 6375989263) (lf 6375989263)) (lf 991351)) (node (node (lf 1171471) (lf 1026927930309902400) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 8855464086054305038408) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 1062957271447486532) (lf 8255168603) (lf 8255168603)) (lf 14167680482238421467248)) (node (node (lf 1269787) (lf 1135043454868357240) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 15973376110) (lf 68723570810925) (lf 68723570810925)) (lf 8120999977) (lf 3162439)) (node (node (lf 15369347205) (lf 138550948364346) (lf 15369347205) (lf 15369347205)) (node (lf 11953940565910847266882) (lf 891787501600555016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7584211053) (lf 13087522846))) (node (node (node (lf 1597575) (lf 1080956278874701864) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 9372080982320913285148) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 1048668) (lf 51132995625029) (lf 51132995625029)) (lf 8523833403)) (node (node (lf 1220629) (lf 1035937878545055816) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 9372063014101892137072) (lf 3825639449) (lf 3825639449)) (lf 12913148743045081579550) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 109961632350236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905906333) (lf 98418102501424) (lf 139100905906333) (lf 139100905906333)) (lf 16040960235) (lf 3490133)) (node (node (lf 11745419427) (lf 131955623329876) (lf 11745419427) (lf 11745419427)) (node (lf 127007083520135) (lf 9530212366) (lf 127007083520135) (lf 127007083520135)) (lf 8657969233) (lf 14228217940))) (node (node (node (lf 13221666949) (lf 1026927929101942830) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766697) (lf 8855473075661373751336) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 693635711844433940) (lf 52232641470535) (lf 52232641470535)) (lf 70926889492541)) (node (node (lf 7822230220957683957892) (lf 1080980468130512980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 12013699092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15906676963) (lf 3506473)) (node (node (lf 10551960982613777399830) (lf 109962437656616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 81372987424776) (lf 12953575583) (lf 12953575583)) (lf 132507057823949) (lf 3178861)) (node (node (lf 828759099802173576) (lf 139654620758136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 96767358402586) (lf 5436416009) (lf 5436416009)) (lf 2056439) (lf 878287699444989976))) (node (node (node (lf 1122313) (lf 1116999922052169780) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 9297996781644673400884) (lf 1466515) (lf 1466515)) (node (lf 1745097) (lf 7305793455477668479024) (lf 1745097) (lf 1745097)) (lf 115457138711704186634747966)) (node (node (lf 13745439023113) (lf 1117018061242564708) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026797) (lf 16577495108) (lf 35738222026797) (lf 35738222026797)) (lf 1108012517094375590) (lf 3522871)) (node (node (lf 1368227) (lf 139649520484396) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 666607517010395144) (lf 106115557171377) (lf 106115557171377)) (lf 110621361578709332567834702) (lf 3424633)) (node (node (lf 59927477755949) (lf 7084324429206577840156) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679499) (lf 129754184122416) (lf 1679499) (lf 1679499)) (lf 8389566565) (lf 878300893853155356)))) (node (node (node (node (lf 286739) (lf 1116979578335592478) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 9150485866255372320796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099144) (lf 13288325190) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2040055)) (node (node (lf 95667109314694) (lf 1080971125838446656) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 108860241739846) (lf 14698569883) (lf 14698569883)) (lf 3318163)) (node (node (lf 10404369013426366930962) (lf 1144052853146370172) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472891) (lf 2023552) (lf 139101174472891) (lf 139101174472891)) (lf 7583899689) (lf 3195211)) (node (node (lf 1026915284316078212) (lf 125357211287616) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 112713432342661) (lf 1071931485487595528) (lf 112713432342661) (lf 112713432342661)) (lf 8657969263) (lf 13087637548))) (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 8855220874082240544808) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135043605) (lf 130857722298476) (lf 64327135043605) (lf 64327135043605)) (lf 16980598971)) (node (node (lf 46731190542357) (lf 1117002668079775816) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 9127223304) (lf 8120705081) (lf 8120705081)) (lf 15504023779) (lf 3326223)) (node (node (lf 51131384569883) (lf 131951865233436) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 1062957276212330564) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16846282987) (lf 3539287)) (node (node (lf 15503515783) (lf 136353804124246) (lf 15503515783) (lf 15503515783)) (node (lf 1035937878814244998) (lf 9530507278) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507192107185) (lf 15302418532))) (node (node (node (lf 2617319431) (lf 1116999921649516590) (lf 2617319431) (lf 2617319431)) (node (lf 864788446912544936) (lf 6862999537914772619308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 792714903646765076) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658419772)) (node (node (lf 5838675991) (lf 1135023667417153620) (lf 5838675991) (lf 5838675991)) (node (lf 8254873627) (lf 16577151002) (lf 8254873627) (lf 8254873627)) (lf 15906676933) (lf 3326251)) (node (node (lf 10671546511) (lf 136350717116456) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 107761266884616) (lf 17114325179) (lf 17114325179)) (lf 132507057627309) (lf 3309933)) (node (node (lf 7181131821) (lf 8855139800492854706200) (lf 7181131821) (lf 7181131821)) (node (lf 13490495625) (lf 10335420442) (lf 13490495625) (lf 13490495625)) (lf 2056419) (lf 900827138058944536))) (node (node (node (lf 9740205152083657170950) (lf 1144021519816441908) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716797751741530132) (lf 9298023806540972556346) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295834777) (lf 8781532981377116962864) (lf 14295834777) (lf 14295834777)) (lf 140204511772862)) (node (node (lf 1261038683667218440) (lf 1144039662764933220) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504349) (lf 2023504) (lf 33539064504349) (lf 33539064504349)) (lf 6913040457) (lf 3350935)) (node (node (lf 15369314467) (lf 126455514972206) (lf 15369314467) (lf 15369314467)) (node (lf 869299194305118384) (lf 693629115714191368) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203907735787) (lf 3219847)) (node (node (lf 15906349229) (lf 8855220867485170778140) (lf 15906349229) (lf 15906349229)) (node (lf 1794187) (lf 108864268189756) (lf 1794187) (lf 1794187)) (lf 7852433461) (lf 900805696709787676)))) (node (node (node (node (lf 1106053) (lf 864783496760524840) (lf 1106053) (lf 1106053)) (node (lf 1071953480082833550) (lf 8855464061865049227292) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 753744) (lf 5839167571) (lf 5839167571)) (lf 2039929)) (node (node (lf 1812111379) (lf 1135014321366990912) (lf 1812111379) (lf 1812111379)) (node (lf 1564823) (lf 8855464092651374805076) (lf 1564823) (lf 1564823)) (node (lf 1567320846287716436) (lf 129749620605008) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3547567)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100906021021) (lf 98416223453204) (lf 139100906021021) (lf 139100906021021)) (lf 13282196226605524254760) (lf 3342667)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 74775381393416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 70926084202545) (lf 13087703092))) (node (node (node (lf 1089541) (lf 1035935128222482476) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126824) (lf 8412616109902717845544) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916693) (lf 7231916388498450808846) (lf 14295916693) (lf 14295916693)) (lf 16846119099)) (node (node (lf 99516071190675) (lf 1135017070347386952) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 806225706286743560) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3490073)) (node (node (lf 10537361557) (lf 125354929586206) (lf 10537361557) (lf 10537361557)) (node (lf 4362592303) (lf 135802974240838) (lf 4362592303) (lf 4362592303)) (lf 13429734148749317144620) (lf 3293533)) (node (node (lf 3288670217) (lf 138553766936676) (lf 3288670217) (lf 3288670217)) (node (lf 4899528773) (lf 107762072190996) (lf 4899528773) (lf 4899528773)) (lf 16175186096) (lf 16107044931))) (node (node (node (lf 10134560903) (lf 900827139937992756) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880040) (lf 7379535393577343860780) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761493) (lf 81370035126292) (lf 1761493) (lf 1761493)) (lf 1139548161054703804)) (node (node (lf 10268893319) (lf 1080981571400237142) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610971) (lf 16577331248) (lf 138001528610971) (lf 138001528610971)) (lf 6913024071) (lf 3309873)) (node (node (lf 1302685) (lf 98967589650476) (lf 1302685) (lf 1302685)) (node (lf 9371810785588751483038) (lf 9127575560) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104127393965) (lf 3260783)) (node (node (lf 1342104577880981538) (lf 6346436651858344083484) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876623) (lf 130852219371546) (lf 876623) (lf 876623)) (lf 1859763) (lf 1080971123154092056))) (node (node (node (lf 756688309476966532) (lf 1080971125435793466) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16443187381) (lf 8855464081656258527296) (lf 16443187381) (lf 16443187381)) (node (lf 2039961) (lf 8781713125362212110384) (lf 2039961) (lf 2039961)) (lf 70927023841345)) (node (node (lf 12416393365) (lf 1135033563021803622) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 2023516) (lf 68723570860061) (lf 68723570860061)) (lf 7584145449) (lf 3522881)) (node (node (lf 12148121769) (lf 109963242962996) (lf 12148121769) (lf 12148121769)) (node (lf 680003) (lf 792708306576998408) (lf 680003) (lf 680003)) (lf 131407411994799) (lf 3408255)) (node (node (lf 4228259887) (lf 9150395794262824747036) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 129754989428796) (lf 5436465223) (lf 5436465223)) (lf 16712114357) (lf 1026927927893983260)))) (node (node (node (node (lf 1597573) (lf 1026913083346157608) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1048656) (lf 14430134419) (lf 14430134419)) (lf 136905708437688)) (node (node (lf 10403111059) (lf 954873085252239432) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 9150666049822886068324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825364451415) (lf 3227913)) (node (node (lf 6862900449933387776138) (lf 95667980976156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 98416626106394) (lf 106115557073053) (lf 106115557073053)) (lf 8255299691) (lf 3260753)) (node (node (lf 11342766243) (lf 131954818023496) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 103363622961166) (lf 56630687899719) (lf 56630687899719)) (lf 7584194609) (lf 13087801408))) (node (node (node (lf 10000343173) (lf 1144021519279570988) (lf 10000343173) (lf 10000343173)) (node (lf 97318524526761) (lf 8855392010868080934952) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416725) (lf 891790797719519246) (lf 16443416725) (lf 16443416725)) (lf 70926889607229)) (node (node (lf 6641530511650192507012) (lf 963886881576763476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 135798813884424) (lf 16711688377) (lf 16711688377)) (lf 7315693637) (lf 3293467)) (node (node (lf 103364630364308) (lf 94569274638376) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228243487) (lf 130853897093200) (lf 4228243487) (lf 4228243487)) (lf 139104127639781) (lf 3342687)) (node (node (lf 11342766217) (lf 136355548954736) (lf 11342766217) (lf 11342766217)) (node (lf 4899528713) (lf 9932881940) (lf 4899528713) (lf 4899528713)) (lf 2056437) (lf 16912572540))) (node (node (node (lf 11208351879) (lf 1026927929504596020) (lf 11208351879) (lf 11208351879)) (node (lf 483379) (lf 9298023798844391161900) (lf 483379) (lf 483379)) (node (lf 1761481) (lf 7231916395095520575514) (lf 1761481) (lf 1761481)) (lf 139104597409980)) (node (node (lf 14429708439) (lf 1035953267949748324) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 16577429564) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407143526567) (lf 3522869)) (node (node (lf 1286297) (lf 125355869110316) (lf 1286297) (lf 1286297)) (node (lf 11806208975238779568176) (lf 5460875831733246869512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9298240007368015970476) (lf 3506547)) (node (node (lf 1417261) (lf 8855193845887406506012) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972610) (lf 108863462883376) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8389599349) (lf 1135014318682636312))) (node (node (node (lf 900812294652502150) (lf 900827140743299136) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9002857885867424759956) (lf 9298276011418640646208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376104027) (lf 8707755023276515573828) (lf 6376104027) (lf 6376104027)) (lf 70926889590897)) (node (node (lf 12416393353) (lf 1135039055815114819) (lf 12416393353) (lf 12416393353)) (node (lf 35738221912093) (lf 15839158380) (lf 35738221912093) (lf 35738221912093)) (lf 8121098341) (lf 3227973)) (node (node (lf 15369412777) (lf 109963645616186) (lf 15369412777) (lf 15369412777)) (node (lf 1728707) (lf 882780302345797640) (lf 1728707) (lf 1728707)) (lf 1144046262788374702) (lf 10470121500)) (node (node (lf 3154436111) (lf 8855274910680699322396) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 13153992772) (lf 6375989319) (lf 6375989319)) (lf 16443547861) (lf 1144000076588236828))))))
set_option maxRecDepth 524288 in
private def p25400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c30f48178c1e187a3f7c0f9017d1fae2a2854d03251f862d786548fbb21b405988d08fa704c45e8426d84ba0b8c13680b30f4d1b7e1a78caa8d2f1a5c36f431984ba09b2134c31908ea1f4c134466b8c2218a433547d38f1214443d047258ee21c921a0c7eb0d0a1fe218cc26906320d043ee87d30ce61efa3e9c7d31062243c3408899102e23443f080af02c21ffa3f0c16111a2243c04280830ffe12546248c3502b6316c0a288128fbb09a418c8341005200643ee8831121e1a0444c88170fc11f7613483410cf619cc44a802900321f743f0c16101811f7641684670a2222ca3e9c7dd0ce61f821a0c77b104e058418c82690c0e1fbc3e9887502b61e542f287890efe1f0c3c280ad068222823e9c82702c200a400c80bf0fde209c18c8269005200640b080c108ce1f4c42480690f111fbe413802100321fbc212816100ee33da43ac261063a0ad42fe827e8fdf1e24413831904d21fbc43a88d10cf2231a43ac4671071215633c87c2909322e433c88a89073143468347ef8042006403b815b02c200a428887a708ce1f4c42a88050fde02fc0568b68904f0c64134879d104719ec3e1481f8c261a6240bc4670a2222e218cc2690632207c314861119c219bc1a783531046205c34288269047208c2fc86550aa62224342887510722122444c50d1119208e286850711c5207e31486110cde19ac1478571111217e447e882309da207a47ec5f919fd222644483f107de00b401580290caa151425a85db0846117c3d087890a121eb2444c4670f421e2427e87b086330c644444839839620e2444c269111223f4340867f111923f647e8685112922263df82690d02205c3088d0909f6173c444857109ca0a543384cef8f7e1a043ce431986321e341348d0b19de33f43c84d078a2222a2677c3491956072c3cc4cab810a0c7e131863505c10c663bd8cab04d20c643da850d0f110c6618c831f0f12006401480bf06921844010836902b619bc33880770ba6341c14f877f0f2a1e1407180ad16d2117c6774cab84d20d2465582b506de092c6854cab9a16092c65581f09a171efc33f87b4995700ac00c8caa8ecf153432d46f58dea1da43b34d098c2213ec2838889110a15c425784e5052a19b267ec083048a33f2683c02b004215c42ba81b09a03340432d4d058bf21962450c0cd1141340e077876b8d2a1daa680c545031d33fe28387ac99fb15d410b4ced84c20ad413f4cab8a9206425b0c5f90a8a134c2e78654920f1fec432808516c20c24177890696c31fec432802900321f6405f80ad17692d7e2fe8658918717f445ec6290cb11cbe397835f0d2e1bda430c0f90181217608080768fa700ac00c87d284d309a43dd47d3863a196c2a2854d031d09a613487d30f120a94222802d004211cc1d6885509fa218444e850910b9227630785f30d320a2430f42a58c1e17dc15d861e84d3183c015801904d20a9467e861e910302c407542a588e60a92439c6b301d51ca667686b28dc313a435a42a588d20a9234cc4af09cd0a963e9802100320b1403e82bf0f1209a43078029018a0a943bd44e98ee21b6a152c01907ce00b41ca844500420eb41448287054a097430680cf0e522274440806909d203bc35986990dc20a0c19d833511a221cc422c6350cdd13a60cd8199118621142748cfb0af2231c33e88d08e53033c2228021005a0eb41458287054a183404280830bde02c45b1887d0e52054c402833911430a9412e81b5197a09ba42dc6990dc20a0a394c0cf05160a1c3068085010603b45af8b610d661a643948cab028a054c40247d38c1e1e241f3802d0052008400c8cff0c3e0b1415d846908c211cc0628395117a216c3e983ad114201f40588b6299ff00ac2fb801919fb17cc0c84b658db61a4c35a80ea96c701a45b183b716c932ee1418cbb0d6533ee0d6857309d133e62f8861e99ef1e9c3bd802900321dfc06080af02b62da43c24cf58ba60a7a679c6290bb51bc6378835e96d302140418b5f16d205145b046b78c220d4c33786710ba6081c14f46958d2a1ada483c90719ce21e2678c2630c2218d42ed486985f20c044344cef80d21e82676c7750e5133ae314866c84332d4c5a783b516a1085e10b8295043133a60b381b08d631d64358465f829a0524092826305b6171c14f465b8cbe16fc32d4ce784c618bc16f4ce584c60b62553c613035212cc2724aa594f22a9433b8aa699c717fc2694ce1869219ba3a2c2c1038d144e38185130d1f1a3c3a2474b8e961bfe3b186fe99bf0af40e38cdd852a0dba1d7c37d075d336e13380d9194d33660d284e899af020c0474cd5835a12bc2724cd381060234047807b00f2037c1a882c1194d33161df8cc499a3167c66646c98eda1b22667c373097e00ec1c54ccd897e14da665c7590e691b3634786cc9993149c1f946cb8ede1b2a663c1fd01153316028806c9987112c2dd872b19831dc43ae47078eda1c1a65fc51d0a6d32f614186d919771dd43704cb9838601ea65bc053011532d61aa8cb38c5232a2658c3d703b11a963b686a481e703cc14f4caf8eda1ae2656c6bb0ede1a9a655c417089532a6308866e994f184c0d2829e994b05bc0c080349947328c55085031491328e27584f11495328627584ef1521327e0d284e495330a8c12e82f904d505e6305860d153105ae0b581790069) (q (ReplayFast.packedGroup 6 0xe621cbc37b072d02460418090811b020c04644558c2a11522e6c5cd113105e630381788eb315ac25487570e771d6439d41b189c206c268ec05b01ea00fc68dc3cd00f1346614f80f704ea02fa68bc6fd0d3934560e180769a27016c1e68101008201e2688c205053d1d6e39e875a9a1f198c2b54c9981ea3262686c36d1981342e022818e9983015c660425786ca082c12b4cc180b20a7a64cc0c1004601da64bc38b0e971d2c29b4c918202070c03f46a38dde1a8a37cc3bb081d02061de840e80ff01fc00b8080832b0a0c2dd8cc10dc506360ca801d0319023e041805f041e023a038c0710df2324437c859f191532461ff859f192d2da65b483ff0802326237cc3f707f2169464846e785061be437346bb8ede1aea684c02f0189341e21b843f0bb533fe0db806e99fb0dec024839687a700f41ea83d3085a12741c487358e6a1d643804cf9984204bc5e94cf78c6632a2666c64d0a7132ae02a8c93807e01da16ec263069a0b723a6c3d707aa19343a6407180e20fdc1ff8c188e9b1d3429c4c8d836e33123aec75d0b753196087800f03b931761658c6498b700940c74c478932232e399871a8e931d243b7871a80e3232c5f7406f80e2000403748cb988e232a34fc69f0ec61b5237bcccd097e1bda62cc03916a1312e04b810e8d731ae43b686fa8e5b1da439642db84c60b6a296c52f0a5a176a463c3c7118d311e608864d181930d61bd8043079e0e5a5b4cb65191a10146444b6587f60fe4649490f83c614e2483c03107e523ce07280c091db18bc16d48e78702176a46fc27501892366364874691a30ff45d147338ede1cca465c21f0cb616e44e048c7836e01b23a6c74d1996126a45cc08300aa0232457c23d11431b5c39048998522175c27245138a260e2a35ec7590d7922461098582910b07a4127487d84ce099401a46d78e7a1b5a43cc14f02a20a7a3a7c73d0e9d21b602483988adf15bc1f948458c220d3c42248658586071a42ac26101760ae413f42d984c60b62426ccef0f751c5e38b83de90271bf438d42d9869a0b623e1c34906dd1b7e5f587bf02c2056c3c2877f010a2f8c24a87a70dbe1e640848bc68dbf1b7c3e1867308d21eea3f5c7630d3d1f8610981ad0af51dd63b7874885a3097c08482d08e5f12240a2810a8dfb1dbc37e46f78e960e2a379c7390eda1c62374c6f70df21dca36dc0fb00f11a6605883188cdf1dd4374426d84da1e84134866f0de61a6444483ef005a00a422f84230db6203c124802b00321844314866b0ae21f8442a85f903251b6e379802d00520fbc22f84230cde00ac00c85b70b7215142a686db0c2218a42b8885503251b6e33782690de61a64444880e8d6b0d441094699805600640b0824d0e5e21d43f5469382fe0ca2136c26911121eec13682b3055e1e740b1877a84db0ecc379866f04d200a401080190d32118c436881302c20934060887502b601e43d387950f0a1dfc2f180ad019a03ac35a86930db609b466f48138de600641f3802d07660e54337881316c22192409c6f30cde09a433d884d076600843358571075e204a436c69908c61dea42ac3f1005a00ac13085fd11421952411c31319cd1a6613486f311120ecc23d81630766008401683ad0de609a4337801907ce0e5442a88230c26069434c88658a0a221242ac3b3004200b41d686f304d219bc33d881380320f9c01683b3072a2134409882396c2208a426c01907ce00b41d9839516c2141447648138c2215c466c46f384d219bc44485fb08ce115c1f88021005a0eb43798812904713e428288de8fc318a43f0866a90271eec3d685050f41203e3ce88230f751ffe0d284e68de7151432a85b90b62171c3148243101e160a1afc6f306bd19be33787b48e5f00a400c88608cdf09a41f883e7010600b4010866f0e5e11a42fd846708ae0eb440987fe90930d1445c48138c2218a41a486590caa22e467583210aba15f4407c1a50d311cbe337872f0fbb18443148ce08e5f09a4337816100520064444872f10ea058c060472f805200640b080c70f920fc4041816302b61f744658907101e0d8c39788b90afd1f760ad8163005200640b080c707e219e446887dd1026169c2d4872f189e09042bf47ff90aa1eea3e4c7fb0cf21ffa397c0850f9221243978c470b2a312a397c1450e5d212662e859518b11f2605780b30f911cbe0418b988cdf19bc1348889112219e444c872f0bf213fc44247d981a2105c226472f91122244397850b10f91cbe233802d00520fbc22f842311cd19be13483ef005a00a434288c70c2218a436f886d10f20cd4457846708ea117c46587d911b2108c15680cf0c1a105c3378849052a0d4c42688e7045617042fe84e710ca0e74172872f0899239e308862907e20f9c3378849051e176c25786290cb2243c32a48af8c2221b431483f107ce23cc0d2866f051e22bc32c865511ce243e0f7855c91cf00b401084af0d32176c22783ac915f22bc2fc850111cd23ce45784f511e52126314861107e22122485c6110cde0a5c22a48fd815a238e5b28318918f19f434282691112242a45cc1a10482084a459c10100f122a63078cf89143176c2a284b4912b17e42a28654911b00a400c87ee9113183c436c2c319f12126337866b10630d4c2be482d852a0a1c0e34827857a0d24126836e8fd71fac2dc461f8c1e) (ReplayFast.packedGroup 6 0x38760308cd68ccf18843334e1b8bd20ab417e86988ed7178c075876b0c350cee33b833b06c138662b886709c2f385c51e8a3909da28da70bce170a0e13ec5424e17951e13c45444e1587f2102c37984a48deb1a04157861b0dea0d8268fcc9f1a3e1bfc1eb871d081d384e2d280809c230ff42078e0f8d5e022a706c5270abd382e23f849a9bbb05142448ddd011138262d7857c9c0f0fec2c8840e9c0b1abc65b4e0380a234a42c88e019bd602026ffc595081537f637187470a710d361a68d229bf70fb42ae4d35888234d26fccdf1081937de1ef8ccb092d37d643a818c9aaf07cc04847239aae1c62357c6af0e4537ce37187189be31a8c3914de39bc60e926e1c4cf1b8537be267855c9bdb102c6f5c7090e3937a6690805f1bc9379e242870c9ae3025c6b84de596ca083443c836d0382093a6f1c4f119891b4635286d09bc3002c6e84c9786e612fc2cf8c969bbf149c2bf48f38df623ca6eec6af0e2d376e04c829e9bb314746ec4d799af2043a6ecc59f1a3d32ae07d8caa9baf00d405c819299a3078c6684dd5880236726a1c51d03c6350c29b4dd380a6100c04448f380760e24035842511e5374628e81e303b1373e28e81d89b7304946dc81208ebf016c1d7875f07591da66c387690df507f60fe8cb70d521c24694434d869a04926c3c03d1b0d373627283aa898b124424784c50996176a6e5c5690eb61ab26e4c4050dc5334628e8cd09a2302346888cd69b8f0ae413f4dc5841e084414f4d1186a234426dbc1750069237e0b3829e81fb03f446f472788a20a7a246c3f51b6d0e6e02483e30922123c698839a8917122c24684310e231c9c3884dc383d606321cac3f5087a0e526e0c025032136fe1be8cc89b7b019414f4dbb869a0b6a6dcc34d0e7936de2678d7a9b6b01340354db3811e21e445c4db1880213641d04daf820234526d6c52b0a52176a6d5c55f07e618ec23e849c9b530e940f98da789aa15f26d2c02500ed368e28289e09b4312dc1c54d9f86f60fd41f94d9d8a421c326cdc045018133f61fa8cfc9b17101c6c54d99889e02742114d97805e063a67ec4cf19f9342e685827e81931da434d40c38192006c0614d958296024a6c9c48f0bb536460a58d3c9b1f01140c7802f018136361a5873c9af7149c0f58d7a9b1705140444d8980160e9267dc3f50796133c67d4d5f808604046af4d87885a0e225b4c1eb16d1361602484cf073519b61a786350cd935de1c585851aed360e25784e491db10244764d29880234a202ec879011a024402e8209053d3606046805d053d35fe21e839a9afb18ec24e4d7b8b5e1572663c409198d35e635e83de9aef12dc2ae4d17836e0f140368d17071135d602080551ae7070c42e4d7189121c5c360810a9adf14ac2948d6d886a10ec2ed4b69808216bc0e1825304ae09641038b6901e703fc0794d6b876622ca6b4c45101c5359e02d83cd00f535960b3821c9ac70fd426585610bf60e6a6b0c5fb0cb1357e1e5805b00f1357604b812d02150b7631b82dc9ab70a7c6acc0d901ba00d26abc6a501111aae35e86ab011117fe2ff84429aab19142d1853a9aa71bec24286e29aa3016c01a4d4f8c8a168c29c4d4d88ba0eb26a5c1e303f2352c353808a9a971b2c28e81f90e1a004c0ec4d498a3a1c326a3cd1707153516080807e9a871b8c3a34d41998201da663c04d198d34fe280850300d934f609b8d229a77082416d4d3982ce00d269bc485021934d621c85da9a67011c1cd4779826e1de2698c4c909a2176a68cc0451a3134be3ad85689a5732bc2428d2b021534b66578485021e34ae00886e2989712146254d2989b20e92693c3a51a4b15a43ad870a9a2b010468a4d2381360482686c3651a19324e07a8c929a43083466b4cd38a3a1b8a650c04d01112da6686807681e303c407b829e96cb083404848ed809a080c04547d980c2024a3bcc09b01811dc631a834f05b51cbe0a2872f001202223b7c02f017d1db6030808c8ed31a940fc8cb68ec701343b0c1f90115197e042865e8a270dcc289475f80aa334a37cc3f70df102061fb80808ebb18343ec438986e60e221c3c373070d0e2e1b9838a88971834225461b8c0e186a226c60d0899199e304866687430dd41d043a586ea0e923a0c4ed194109ae12e826a84df097413743a386ea0e8a39ec26311d91bbe5b483f716c90a0e3b48282802b1bbc00a46cf8dde1b3a360c6ef0d811abe37786ae8e1b1dbc38647278e821c9a361c7410d851ce63b8875c8e2b1cf43bc47098ec61c22371c76d0dc51a363b6868c8e271db439c45bb8ec216ea388c75f0b750f7e38983de8e1f1c441ef470d8e1e0f7a372c71507bd1b8e38683de85071b9414146918dc60a0a00ac69100291a3634680149a3f0dcc1e284bf0076325a65bc403196d33ee02183968fff184c3ff4ceb8c2233aa436c37b10d933863098cfa99b318446704cd58c263352667c61319b1048e0428122823f021408f4125810a0492093c085024d327e1e28cce87630df41d843ab86fa0eaa049c08301250b8613182e085bf098c16f466d8c2219b2090c0850241108e1bf8422872b0dec1ca46718c2219c2052c267014909fe130827e89cf184c27344e38c26138a54cc5ed153122663098c9e89cb184c27243ad86fa0eb225ac38109690e4e1bd839287370dec1cd439986f6))) (q (ReplayFast.packedGroup 6 0x10146fc476b9ca628f2159c2b30ed5380e1e38e029bff0fec6ff4011802600426ecc1e31bb128e67288a389c1308347044ed785523b5a71dc4031c75312e0968c4a8e971d2c1c54f0f938e266434089c89e1b3c2c2074e718b5639c2685cd0b03193c2e409838a9e130d1410d4f0787820e2c4098e069e0b0f047034f0388fe129a780c6f309513bfe30084d291e71a6c4794efd81e202fa77dc27901853be601f80f50ef120c6418857a9dab010476a4ef7895e2262753c0451d4d3a462ce8e909deb03c47234ef387ee0ef47444ef182720b4c0a6811e83fb014c0fe4cb9808232e2777cea9053d326601f8c98916701544594de18e321a9438d86cb03f237843b04eed9a921c6a69fcd3f081d3bae1fc840c91cf0dfc4734e8d9d1a0202774c3c7133d3b9e1ba847f07fe1b8a69dc491012234ec69c4d7f808e35fa772c6a50ec11c7e24c83f919961c7a6c2c3f51b090b7637d87050dfe1a94351871d011601b4114840e823b047416e4d9b826e03e46cd4ee39b0e03aa37bc3730ded3b861dd8d289dbf0efc6944edd8b3a1be26c6c3151b1935e616585211af134e604d811e8dd30df40328d3886771884374833a863317b418c4edb8bbe186a3f0c3f101061f8410b4ed988e202fa1b0c5eb06310abe15785df05d618941b086e98dd2193a76bc5e504d53a0e2f28e829dab070c0c74ed386a619c2364c34b05c1076e1a5857e801f1b2465781db03ae0f74007810e9d5f102475746f58bbe1bd252ac5af14a932ee65d80ee9da316ac20742bb857609fa6d4c4031b513b3e0f785608ff70fc41f381eb0abd0d061a087fa9d9b1e2428687ba9d970034045470f8dfe1c3a3e1c2bf0f851b6e01f86da9d9317cc30f4ec783f23812762c35d0c921a22761c04104e207140c54e059c0a1be2760c06100693afe2288ebd89c20a7a735c4071cd53aee3b086d1046d3aae3528719078e103a086c48505963aac007810c9d730fac2c14e218a4238820eec051077a077275bc0610eda0eb40a08445094d07760ee80809d4301843908ea10eb60f742b34eaf9d5e022a75ac4851d553ace465849a9d63083470e4df39be6102a62dc01718b53abe356875b0ad53ab60128aa7075d34962008d251d111b3602d83ae8d7f12bc27143db878e0f661fe804d081e07766f8806c80230f6400883db1d560b2c35f86cd03b93aae165812f021d3aa604f814902413a9e13c818a9d4b070c12c4df98a4237e2751c4cd098e176a3acc08d19ae05040f987589d431c8438c875b0e2612a42528141088a024c1d881f309aa15b274fc1570ed93a761fc84109bf70f8c6fd4e9b80860e6274cc3fb1b0e204c6ff46e784be0cf43734e9782ce34626f1c03b0e361c6438e86fd0e0e1fac6f1838a9d2b16ac2094907810a124416a89069d270fec2074e91878239147304da980a61a943838da901153a3e0c7818d02d209ec2ed4d578a3a079416583df0dca1af4366810f001e38b2086ccaf0d9204340eb896f8282355a4b6c96d12e213d44b74e8d8e9214da745c03b07860e22744c05107493a1e1c48735092d0e4e66a83929d0b052c3b6436786ce070412c4881854e2202741c2a90c3536f60318dbc9b37026c6cd4e6f8536071a6fcc6630acd342602683fd1bf201aa534c02f003a03124e8c0451a12064a218c41708611c7e38f840c939b39bc4e680af13a1281e2d6841293a302b453449cd93a227324e9c37d07e527464e880b313a5281603083ac9407280c5028385140d3a062d384129cff24c449585071235241e48381249cfb0f0c2064e7b802e370273cc3fb0b32103a738c3fd1ce136ee0928dbb024139de02280c51ceb00bc0c84e7385ce25d271bc4031c6d244e4898921016224a2738c3c1081d39be4e689f301622812736c3fd081939ae0a28ca09cd313b44ce45e38bc6186a733c5fb0ca939961aa86708c0f181c15980cd0505394e17f830505e62992527ca4f147a278c17289e6947b293c17482ef14a128e67298a3d09e628e252ac1eb1c19293e4f28a4f05f62952731cacd15f205145604a5b9cc6297c52982e514b5398e7318a5505e22942731c2eb05fa293a06bc0d502a5034e06b80d30069395e1fe808a96f72dec72b8b7c8e5f32bc35284070e5d398625f83c10715397e06d80349cbb0fb472dc6130c22160a72cc6970b75395e1e283bf18f92dee1e083bb078e2dea72ac3fd081d3916409840e946f391451b47738d2e1dca50dc4fb1435394e28684f7151d394627a850b0a1e2922727c3f7081d393630986110af5392e026806c9c930f1c0268e109c8f011405f4d178076345a68fc3c31a3d376e02280c3018209846ed4e459c8a391c28785011489391e7228a4b0a122a7a722c50b0a2214145214a37946e3914543850715213916281850d151128de51d8a3d09fe28da721c5ab0df1390628d83fb0dc538fe2d284108957050422284aa9c7b11fc1fc870c88b7116c1d64e3b80a60e9271cc36b04a938de02983a28ebf010c1e5875e816b312c05a82f1093938d6326849c9abb12146ae4e33871238c639a84989c5f052c0464e2d8a3a0772715c051074538a640983888ac70a940c5455b8ab60f942b14e27835a13920d3c03510fa069c14f462b8c5618b41f94395808e0f241ca4e25802e00940c94e23842205440484e2183f6076a70fc3b50819) (q (ReplayFast.packedGroup 6 0x3e1a7cec04504f23e74753802f02d2338c0634fb5896e3caa6d0c6fd1b412e367da8c8f07722e327dac3b507862e1a7d1c1371f453cae0f48f2a910b0dac4424fb38406343a1afc4e906bd1b8e20386e29f630f145c64faf854a06426e3c1e904a118063008dc69f5b016c6d74fab829a0d5a6a9cd531b0d3ea623f84969f4309e47d04fa7805e00740634fa587ba125a7d1c09b1a313e866618ea69f3f32cc2bf41d98d9607627cec1e91bf13e361b58f8c9f37016c65c470f88fa1c3a75fc3ad1d7e0eba79fc1e91e7d3e6617e89569f2f01143bc4f958a36162c29b4f939b26049a714ce29081d3e4607c876e9f1f0a2410e4f8d83d209627c5cb6d085a2e3a7a6c2791e9938d6216847f1c6902a61a1830f0e7901ae054806a81fb011407e4f2f87fe3cba04ac0550129147e1c081690069121e28f84870dc53e262838a169eef0fec7bb4f87856a0a7a7c2c44308f53d1e1e68f82993b0fe464e46f78b3a1bda63bc59118ed163613980c280e301c42c683b31e8e3e0e02088b29bb31014797458d80e2306c5f0858d16a601c45f08dd91835163602a858c9eef146c2b444999b0e1cd424c42b3819a0aca7b8c44502823c0a24cc485085a04b424c4f2184ea030a77dc74908153bb62428df29d13172438d859d0815325e28e81e3192d14ee6e4871883cf079c326853a80e30f040384e618e1a1d4a038c07117ce2f8c2ce8be508fe0fe41b98e60812b144c6d9407180e2376404a4e45827a3bea088c64d025e126a087cca90b050256611809500c23a24608409580760dcc614847f1dd61c6c39087190e3a1ccc35d86fd0dae1fac7458d87084a2f0404a8dc9185d025607c80450ef22f542d581b700da002404a8129027a335c087849b17ee07cc17a8236812b0254061827917ed02560618275008a030458180950422083c6ed4095812a024c0a082cb022101c60388b5906e639145aa4e619dda2362722cb5707f22b7e23f8eed1dd52a5e776840e91b30fe420545c986e635222b6ce451b0d144e02080ff1e410e8609e82730ad901c608083a10b4a010445983cd0a2601c42e488d915ee2b7c0f3864d097e102c515c7490a75236602a804100ee07140df887911b2024a2e4c3830b8a174c2eb8f4515b63dc457945bd868a0dba289c101008222cc289813d04f215b623380c28a270154080804100ee071445983cd074216941c1851307f216f42b685d90b8a175c7a28ac715e6110c26984bf085a23022dec3830b7a17242e58af71596134c221842d097e16e454b456d80aa010403b81c5037e16941b988791b66024c205871b0e321bf42b681391cc228aa2b6c56d02c928ae5de8bb11eee2f0a2b6c3630429144e60783f715f62efc6078af9007a36cc2898c2a874330a41fc8aff1606015402085ab020222cc03b83cd037e071460888791b66102c0498c2f199e16d4390871903e613643ad8707145615b425183a0998700bc72344278856109c6614f81869219c27bfc47f1a913df60f98580821b04bc0864f7b80763a427bcc4e107613cd61fc8e909d130fdc79a8ed09b4f369c744448b96362c642458c48921f05a425a47118a3a243a11dc1cd047510c620b87110861355e25b83869a5f031c346c02f032502a6054868c8e9712246ab458d91b2335a289c4d9097e163428d838b0e96144c38182211a5d23662cf88d89eef12147204f75813e00d27b9c26104ca06427b8c4d30cba12fc32688ea9edf00f47484f1d885a3c72730c03d1cc13db62078f6b914208da6bcc0971af13da628389be9ecf26fc27d89ba9ecb098413285c50bae134c0c84f63838a06fc14f4f618276049206ac0d5053d3d7e798871899a30fdc2d28cd10e9e1c8479248d983e612fc28e81e311b200143a54f5d8eb63d2a7adc485025e355a46cccd111b237427a5c5211e953d66017818a9eaf08443ec4b3787820edc59b4f558c8e14e265fc1e3197d3d261e08f489ea713c411b456b83f615aa7a8c09f024d3d3e3ba86d29e9b026c09d8e469e9707ec2b44b81876e0f145c04f49876e302a716c2cb1c593d1e1e28b529e8b020c02a804110f936de0c48db69b2f006c6cb4f4384c209940c94f41838209d40c64f3f84f204f414d4d1186fa0f443d2429b86d60cc202fc3e307da157a02ec04500ba06347128193037a070479c826501b90176130827500ba0a6c02f8d10829f01843b6814f1a213cf6309861500c20ec279dc14b024538c62168e311b0d3ce6104815101252dbe242847f16dd1ae66c386b91ab902461068e230a4e16bc2bf80910ba632a279bc61307613cd61fb8f3380a2378a798c3f91e5f12243714f2d81ca06cc0374243831a38941218cd69b9311fc2908dc89e5707047044f2984c2098c1974f2784ce098c09240d981b203547234f25876a103a768c3c11da13c8e1da8e4e9e43071403b4f1f813604ec0228279018d364e2488d929e3b0e24409c81308253c6e1f183ed0ac13c6638d8e9c88df391c23780c69e2f007c019818a9c1309c40c64d81865604e41704d2185c20ca206ec8791b01024610685271c1234842bf825304aa024406e8355057a329a06fc61501be0a7a687c4051a1d3c5626c858f1547198c5514f1386da0962788c6631385394e77387189ca30e2c4098eea9bf309e40c6433b8cee0cea6eec4071bb90abe34082ae947b) (ReplayFast.packedGroup 6 0x5fc48d8ff11262144427d8927125a12bc2f1839119c6151476d89328bc724c42f189289fe324c44978ff10a1a246a7f8c93102fe3a0e74189209fdf0dcc6e44cc9810633227f0c5d50b9e124a72ac4f71489290e72a8fe1148613b45234fe18a0e13ec54d4e558a1a13cc27f8a409a4b11fc203804d1a951d462908d248d831b043a84d258b2634926eacdd30d5e387a6cec14b1171299e6ce871a94bf375438d4a539bd6395239fcd5d0e7e3c0a108c211012529465298a5106160c145354a5194a6297c1848a5094a70bfc18182fb14a5280613082b7053d27c64f882ed060e0c1450049f19fc227c41858a669fc30bd417989f894cb0c1c17a8a64955319ec33e8a4a954b0b9c18082f914cd29f653d8aa5155229f27cdc425092d29ee3308a7a8f6301243d84f2f86ea3cba5c0c3c117010d9e0f48366829f3cf40a74e498b3a3922157c335055d37561ba8dd489bb131c26e4ea1857e205a1a6c09b069927ce0248fe08bdf17bc4f9475f9fb61d7a59ec07316791d6620287589d1f10147504dd79ee63a3a51ec0451bad1c2e6c484d9147a1c2a318c63107e53dde1e38eea9ec3011c07c843d0ef114ee29d8eea9ebb01341018e568e470ff402687231cf939c6738804d07fa3b9438c4e23811e388c06e4f338b163dda6f8cf5d0e412ca627b8ef289bb05a426e8b289b6b103c6f88db49e170f2467e4d2589b207ec6924ec19062084a731c57b106233da71ac457140938be1dc8da89c2313dc71d4cff878a33fa700c57319a9378e1fb8dc187723cca6d0c3fd1d22000470845698b0e136428d84010ad1317e62f8c6b028a30da00ec025003a01ea10acb1d04292aae5548aa514ff2aa45554a7b94fe2a945548a7a94ff19e433e867514fd2aae3418aaa95531a1433d8aa894f719e43398a7a95531a045544d5184820af42de4cc797fa014c5d0423583f208d43b04cad828a35746568dd28aef15dc0d684b0997712447b04a4f826238d2035c03900d527ee2cc83fb082112ce0d484b309cd27ce15380b104dd1dae527876b13f627c417389f293f70be417689fa9963011413c8192976b2fcc5da812d179131963398996965314a425a445b88da116a592c05107ee0f0c6f18ed0963b335c1a8808c962301046e0807c8d9f01040c782b71ec633047ba40db883e036c052422b929a251411589408d831b043678c64956f380477943e587ca0f8c1a483430c712ab6212886c87970f2c7cd4a7180e614c42e985c504c609841b581e90caa0caa36ac061075d096e53881cb1a4901d635d810a80e701d40398ae280eb2bfc12d807484cb3c2c73e408b9a7e022a12dc26504c23f8c0f58ab1078600ec12d8b070b22381c783871b0e3a12dc37e87eb031a064c74581b3008a0f640378ac7158202c4121897884b709847f18ab100760f0c0f5809115820ff458685a707b2103c0d9871b1b42063203ac0750b562b4a03ac07515fe1b5412d48058e423a4a36ac291050a071c36a879784ca098402281908dab0a4414281c704ca098c1308045031607bc2a4855312f2260c4e082f115b5096e03a825b07822ac45698ac7036e07741ec8ae91582018466b81f30daa3fbc7f88af309322b3236ac2370da61b5436b86cb0fd61c84036840f001632c2166c3c31cf21abc663425b807600f455b41cf81060994133837d1d8101d6020880500ce175c148825b0bb20a4c1318261039e2ab4588808300aa3d141e08d511c5e1e6c22a8b290f2e21743d284e7164a2c7416687ab00ea1ecc224877d09b60a9c65d41cf86e6098c560808300aa3d142d58d511c5e1e6c57c885d15d22b3466b83f9091206cc79281f30e361c8438686d7039e08da402c80515a63f9457448058782021c14782931aa202141e681531cc6201267dcd7500e121f6131826106d607a4194407395fe012403987b185220a147f08ff303d6071a039c0490bae0a442678d8519fa3fcc67d807308da139c43e87bb0f6213b43d64ff384ca098426781909fdb0a4414282651fd93fc61318267029604e408f4fdb81063f6a368c1ef065508d636882349fdf078456d4fed84c2071c0c54feb80723fa62d581b703b93f9e4ba897d05e2265a7f2c5ab1d8d3f8e0f58fd29fc3099413084cf03253f4e0e18fd29fbf0dd46a44fdd878e2ac26a8c26504ce0df46a84fdb80aa21f2720c00d1c813d8604d82d51ec134c60518d30896312c42724fd9999e1afc553818e9faf133c1fa8d7e8edf1dbc7534edf9c7a1c6c46c4dcf9aba2d226c4c0511dbd28f63ad8a3c8eab146c20085690ea61d5436587091b12373a727c043079e22ca43ec37b008621f239fc6c10e7d34a67278deb1a51322e1e083b7191538ce23f8e328d732f0c5eb86b918493f565678acd053d3f4e0208fb89fa30fec1fc8c2a9f9f140c4cf4cf58b8e33d27e6c2fd13d93f2e09e8279065134be13c8d2e9f9328e45488a8d09f628ea7e3c92f124a19f449a4d3f8d4e1aa435286fd0fd61c6469f838a9a5f01146974fc5954e342a7e1c1c1037a0a7a697c38b071212dc2128d2e9c3f0fdc70f41a7834e06ac14f4fc184a20a24143821c8cbf17c432c43d78cbe04821eac3d507ae31927dfc6491c153ef604d8137017d204e409838a9efb13547be4fbb869215fa7dbc2071f6d348e09d8d229f730984132818a9f6f082c14f4f8784c2)))) (q (q (ReplayFast.packedGroup 6 0x1b8a594c3731be501b601d8051165201b238fc47f0e3d17861dd85e085bb01341fe803b07860b7268fcd91029604dc69d4ccd9ba61abc76e4b3f8c4a0b4259ec9f50162273a1edc1b707b501d673581450912025c03a86a69677107c1d84b35883a3a8a589c1c718b52bfe497823112492be601d8d471c952ba6143821a95b7019427083ae95a7311c205475589b207ec3aa4aab8b560ff46f0840e950714740f28ccc81170f0c01d808a94e3097419c8cbd04d521f61a48cf68e530d446ad40d586a20352135c5eb05fa09aa370c5ef0dc22202226c32516bd0aee2fb82ba81c3038472f41a3863a0dba076c0cf082e02c4226872901d905ae0d1816a8f630f1c703470f87f6165420846f783c238821e9c3fd07f62eb2149c25b0b9a2b8a12dc25b13c1098e27f89a084b72bb43878ad3156200ec1e1851d04c6096c37b426386e60a4414782850526098c13081e910fa0dac094813d02720cac5798ac71faa18ec1e98d528e1f17345698fe3038601047b245cd95a60f2e57685cd15d20f2c55885cd15d201cc387859d0792073c4cf470f80ce3f722e6caf30b9a11fc57c45cd80e614741dd859d07ee0dd46f9453d94f62aac541424382b602320e7ce8d15fe090c0e781e315a5090e29e85af0b9a090a29ecb3d15da29c40e7825b83ca2b6a121c1cf03be3f4c2c282630a6216bc3d88073157a2cb459f8521078a096c59a82431626102410188ed1a3e372a121c37d039e077c7e987b10a6201cc55e8b2d00760dcc2d78b3f0a4209840418243167612dc29e8547080a0e2c38783f29a3f00ec1e288ed0d4e1aa437e87eb1fb60e2a12dc521073a13641e8825a900b01cc59a45d787921b520e7caed0b0a3b840e7807315c6347c55841cf9dc2073c0398f550b0a3f742eb84b71f2a1d3c40245d78092175c1248f429dc33d547fb81cf00e6146c2988ff51ea92c1e0298ee0839f073c5834fdb89e2392a7b9c15302c93d567aa8aec9ebf0f0c1ec4f55839e01cc29885b4964f1f14560c67b0f79073e2c281cf164e2bb4560807307fa378474e8af89e9f07e47244b2795a63d3c5938b3d039e16145868aed15622b041e383fd0a3a3d527a7cb27039e16145698b3d15da2b041fe851d1fe52b360fc8cbf1e9e08da2ebc0491ee5073e0e78b271fb6073c5768ad30b0a175c2e98291051e08345b28e1d1952052c27385830a322ac45748af9159a0dd47af8080964f14c42d78073164d073e0e78e8d8a6227860398aec839f161457f89e10bae17147fd84b709a601240e78aed15622ba428e8e8c8e9332fc3a48edc9ff70a14148821f038e01c47b9804915c53fe627687bc9297253c4a584ed12913fde0e18d1a9fe73fcc7fac5d70b8a2b8c26983c10dee00f456381c30f2d3fce28e8b0d07962ba41dd8f5588161c6c53887751eaa2b6a7edcd7519f63f6c5904ebb87fa3aea379c3f908221bcc2534ff1891237ca7e4c97b05ca261a7c3c7491c7d278667d8fdb15c5276619f80cd10b5143e1e18cf88a17142c4f08a0f0a1e287a285cf8713b2142c4ef4f878a2214345064f7983c62f7254ecc2903c62f9248fc91f153a24724a9c67312a53b6e5e58c01025a2eda72acbeb0c8a2f9a509c0411425385e4b1895f0a0e24fa6dac2a5146d2dee5c08b7a9b4704b45e34cf987fa36d21f7c3ef07d200d2509c1bf1425328e498892b09da24b25dacc27025a2f1250cc3e707e2158250ac3e107d615824eec9a11cd2266a0cfc3e707c2067a168c33d05a11fde3fb87ad0069276e4ed8edb1431276e50a89db09da277250ac4fb0a0e2852550c05501252a7e49989350ce624c254ec22112352a6e4ed89e109fe277a547ca1f0a062862280c501151e14246d14a8f943214444ed4a45936e271428289a29483139c5204501948a282a27ac50109e92a360b485da948f2f6c0978bc6944f33e45fa4a25811a084a0d5c34503563e1a511c0651ef1287650e867f0ce6288a509c167031d1f4e3e98bb493fb247449182f5126527a64f489fd05ea284a510ca21130e0bcc4b24a2186160bdc4ac4a1d9442289433c8a268e830dec26944f98e823f2451c84f90a22291a50dca1d1436277427989de9437143450d4a1d93c2287c27b8a1c95130dec543c54509a526f627b89bc8e833f2451c8aa109fa292a280c7410a022a3c27f8a8c950b12dc72a8ca2949330140f28bec8fa71f4c5d8812f17791f4e09587d2948b27642838a0e9483385c52084ef0a1214145244a41948213e427e8a44948329042888a9c89eb2a1427a8a9b0a162a7227ac4f909ea2a7a542ca89150a13cc54345018a0214145504edb943a13c44f04e558a0e13fc4144ca3905623ec28188e89487290c6518a9f1caa2a72757c64d07453a0e1a182da833f068c0cf4d2987761be46f58e369a3704041e7807e99c7016c0808d1a8a87150c32d452f8c8a382a257c3ab075a12bc0d785db1b06124429789d294a7014c1dd8ee10b22294a662c4f719891c2e2c7870a95bb0ff46f08e3e9253080c75745e387fa1bfc38e840c8bc3164469443a397da2fc42f08add15b212fc5f783f706ea1674298840f1d221c6c38c800100761bf43528707169a0e1c1d183a519f6135c5cf8dd317e614746a480d1090638f421345e187760f0463c439192620e4449585e10c350e4649883911d05067e0cf80348723) (q (ReplayFast.packedGroup 6 0x2cd441b8700966b0f846bd4a33825603bc59a83eb0b5e0f841c0837d11e21ffc2738a851bde239452a88378c523412077c12b07d60dec0778837166216bc726483786f60df459586110c1e184c26c88f511f219ec1b5888a837706ec47b440186f60df45fe8c0708022e8240ac83d106e13ec40a4401998e148410184d9080103be0f683eb07c228cc0e78d770ac216bc019801f1b46158c0774cb986f60df45fe83bb17fd03be1be838109c6009c6d580ef076632e2363c8190d0220aa0ddc8f50d02222a077c37d0702138c07788f7121213ec41740ef80ce0df41c084e3043e04ac6d988b111ea20ac0cd836b11260aac33b81bb121a399422f84750d8e204446d87db0d2a03440774db382561a041b5888b09f620626d5c37b06fa0f445bd881b116213ec4534da382560dec1be81c31d9209341e88b7b1b1321fc4588681116d28ce10f829314652e363148c3a92032e3448088fb0d02223a6b9c4251ad703e40624d118c5230ec482867b11f520fe41f883b0cf220f261dcc3b0cfa1a144864ccb999619f434189109997241433b89009877226c33c8892971b2e3444b867f11252e36342868312112cd63de867f0f812c363148ea2958f0fdc6e08f24957313ec3de4a4d87020dec55c88250a0614344708a4d11e92ae61c0837b09e613dc275882b149a2082558c4f3155313dc4154a4d8be6352a525c7ff103128fe47288210a1a23a2518c2e517f528be27888a69123184c14c829d0c222242095c37b025632145188d11145e2fac00f80271ae504ae5178beb003e009c6b9812a94670fac1f081ed1b9528c61bd837d14622e3464083bd16fd28c600f80271ad528be1bd837d145e2dec6884a2f983e0df4013821f0b561ee40e785b70a262c3c60a8db31d8e2eba095c37b06fa2e3468840b5825602d2516c0f91e9902d601e80b48fdb1fb443882f7112d060e0b88183006927e65e78bbb025a305a4fbc9f713ea19fc4fc4a2993c63f344f347dd8fba36ea3b7c04504f207bc09e876e93bf3b242b14265807609924aac6691bbd1f7613380a31d451bfe0a48f508a7f306460b895517750c3e1c586ff0e3a204c74a806d8b4e2faa01bc30f00da0ecc25b803707161bfc38e81810a8a17e42a8853f003e006431586591f1a0fcc23e80450c761f74743842d178a3a045dd430f80da006400f85510a8a17e43158659076606047c6830e84230f44040c45f076101b60368041099e08445a78ae3077e02045fe421180820f141db8ab101022d42036c06d006e133c31d821117fe305c60c8955885a24fe23f8e86842308440228041006e133c29f8545096e2edc5a38ac70716020437d8bb90e021c1c6c48bc28e0337bc40f857a80db1c040228041006e133c31d806d16ae2d1c5a7847f085a0f04743406d8e02062402284cf0c760f1c0368c03176e11fc775871b0e66125c24d80b312ed01b61e38037096e0e2c37f871d1c0e3ddc0368c2a8e03010401b84cf096e30846008b5504cb0fe41e082648c4f169c4cf40818032005c29f85510e02274a036c3c70a6201cc01b84b707161bec38286ff0e0e1a8c38e8eeb00da2bec3138c0e80db0f1c03680808c4f006429f85510c4e274c3168ea28e032cd41d6428f928e0a3c4cf45d998de07e461d428f8a1a2682114c961127e08a44aa4211899e154c2fc8545042201041478ab90bb20a4a147c04104b617645584211851e18a43088189003e006400b853f0aa2154c2fc8ea30cd60fcc2478cf710fa21141aa83530422196419481290302154c2a2825107661c04187c041099e30245a7830f17b91c060228041003e00dc00c853f0aa2154c2a284b70fba0e2c37d87010d4a332c6d5842d168e2e645df8e6b17611f760208c2716aa2f8c187c5a9061d0a3e31486110302131c2a8854519520a3c751866b0c4e32cc14a828709ce22a427c46278032005c1d6841d1b7d0c3e2a98545030206dc51681890bf228ec1878323146a088c51f8a2f06a632ca187c2e31462277c5548a35061e3a845198a4b1dae1b6433786270fba2932313c62705a2056c5144aa9945a0d641118329145e0d2c6598a3f949a11cc55445d980ce087c2ec82850522071c7dc8045158e2b8c0db844315e62c3421685a9147d2cd630a862d1669352e0f584d29a4f016c0d784e69a07101c23f8d4a90a31dd439986451f4a353a200c4011a4d035616080d48deb368c5f1461b81623f522efc31d056a09142de42b98be6134a140c8510d02213a03fc5df0dea186c1408d02803b0714020807f003a0ae40c54f75810a015c7ba4339819a0ce442d48e3854e02b42f5830911c5220606788809feb033c3704ff3857a091c1b74fdd8be63a827edcdbd0761179615385e49fab0a9c1b04c49892a312247ec0b3015e1f2a2f2c5e511f91b9e06686e693b71f4c4ed4def8af606b42bf4a9387ea37ba539ca7515260bac5394fd38966139c1c080349f2b0a7c7e18ce90352062a7c3c2f113c535567c38d549ecb3a8c04e87ee81ab068406a4f5584f23e9c6cc4a8d8ca2194c6c284cf08722a346cc4ee18c2a184c1d54e5f8b5e3832710c53f0aa20fca6e5cd770abd36660f78cb09aef194432988e69ab711fc322849685bb0f0c16e8d7707b11ac62fe827e816b025c242842d1b0e1bec3808caf0d62332c05a4d5389ba36642ed4d3b88fe) (ReplayFast.packedGroup 6 0x64c1c08740909f3de4602484187d620f61a28fba906f0d141094833819a1b820f8c0ef03e220cc1b585b8904b0dec76d8815803e00c43f741f186f620cc0f8824b01de29243c745b387020df441241f181de20cc2d985bd057e20dc1c0837d1056139c1bd81f1149220522d9c38106fa20ac273883301de16cc41b83eb0b061f0c41dcab90f6520de1c0837d0ffe20dc12685b2906704ac077837b0f72166c2d38c828f9b20bc45b850911d5177e5428a3e8487009c12145d9919a232433c88d289ef243433b890888f318bc32f440182561a0433b8e651219091e2ec820303f630da11fc7db0d021f32077c23f080211e4123854d0a8a03bc1c08033003e0df447a87ff031d03be20082470a8a15340e7823f01de00cc00f84f70a0e177c30886291aee2d7c0c948258ae2138a2efc5450a9a073c09588250cf6206441985df1d7216da2efc033003e177c0c9483387020df430984e71aee20ae1448cdc904b0e041be88f90ffe20ca40cc38106fa292c44544f78a8a073c095838106fa238430984e309ce15c46bb8289052a23bc1b7867b110d091e23c8401047e04ac1c0837b06fa13dc0d9881909c615c4415883b104a091a41dc5090a2223a2415c40106fa0e04077823f08f213dc40c84e30ae606cc1bd85491076213c41e822118ce31a41dd882b116120ee1be8381047e100423c84f71032138c2b881b302561444123882b86f60df4412c3d1003e009c42e481983660dec00f802706fa293227bc479080208fc09587b307020df427b84e28d2f0e041be88e10ffe208227bc38106fa1ffc2b8882b105e19cc4194479870200cc00f837d054a11e43ff889d032111e611f87b2880304ac3dc85a906f603bc5ee423f847e100427b8479025603bc1bd86970b52169c6344697825608fc412840109ee1a5c298837b11ca223c41d8281103120ee1f583e102f6157a412c3eb1c9a2aa240cc553107617e46bb88e71aa218bc42581cb10ed1a5e5588b3511f513de5198697057e223c27b8818880308fc0958401054a1a5c78b8825108213dc34188210aa620ba420c82909fa20d623988ac904b13ac2788828880308fc200847989da13ac47d440186b203bc095840108f11a5e1618a3288f30dec1bf88fb120223a42d48c3b16422c8c586440186b214c4095837b06fe185c342867b1202239448286110c523a8c140c073165908fe0958033003e073c140840108f228540c988890bfa08fc261869709da19ec47787438c2218a447346978502100423c8a150bbb22243de44c3912613b4443423f850211e42008a1511122094019801f03261354077831d106e08fc598447988020a0426a80ef025615340f7847909da23ac34085b7106e221a23cc7bd08f210040bb81ef0a9a0a041bd837d098623ac42f82fd18f22fc423983bb1149130e200861f0bba11e40bb854d050214c427784ad09861d0c34b8473106a215c135c2a304d511e626a840103de03bc2db883702ee0a04449888709de12b423c48379aa2209c75c447981de14c41f5861f0bba17d426187430d2e11e43e18d510b0511e6429887f110617bc23c87cc906b23ac27788b6904b20f427688348d8f227c27788c088030a04019801f080213c427d8faf11d11006019801f104213b47d7882a85031524140883715710a0626684011d9215142a484d507020dfc1408eb919e21e3c3c981cb0f350a0609585750f8a09263e086730f79091e45888b70ce622ea122c281108108fe0f0837b06fa31bc26c8c6681df091c12485451b46209412382490a8a15241be8381047e138c077812b106e09143638815166213ec63d46c78d8e20ba63dc9090602224a55ccab90f1510061bd837d17fa136460342458b0a009c1228cd719721002598c37b06fa31e426c8c7a904b091c12485450a920df41c0823f09c620940958ec9049a06ea412c37b003e009c1be8825106e293647a8511114e0f4423a8076906f00cc00f85628493091c1be8381047e138c095883711c2293412582490a9a20940dd850908e6229a526c37d070208fc271883711c20dec50a8a4d111223d428288a703860f42526c033003e063a41bc3eb07c220dc41fc1eb0ac120de123854d06f600cc00f837d1daa063c1e88b7b1112229427688b0848f087c11f829306fa0e0427183eb07c2091c2ae8559106e20fc47284ed09e223ec4448828907f13ac52684f3111223a241bc3eb07c2087c11f8293048e15742ac838106fa138c47888e1149a13fc44488f4848f0fac1f0812b047e091c2af8aa901de0dfc7518837107d2aa61be838109c60dec5958b3109b2163c478483f825608fc123883f13bf00cc00f89de907f0fac1f0812b047e091c2af862f06fa0e04271883f198e30ec6a58aa909e62432554c679155221ec12081cb109d352e47a867911f12aa633c8aa8998f04ac11f8247107e0fac1f0855f0c5e0df41c084e311f623c448288770cf6223c0e5884b04822cd2123c37d0702138c1bd8d4b0aa617cc4808247149a23ec4788b3589f620a211fc23f0b5e0a9451982c303d63c5a519c3eb07c222a440b85f30ab1171614285c5102d08fe1f585af01de0f8451984d50afa15ec59a84f709e613ac474823f10552cd62d78a3309aa03bc1f5857b0afa0f8447d84ed09f62394414823f847e20dc72f4a3386fa03bc1f585af1466))) (q (q (ReplayFast.packedGroup 6 0x4ac0cd80b108d204d40f881bb10d603bc1be846108e611dc46e88b70fbe0e1415388eb1d92227441780ed11ed07c62348261047d06ee0958675016211a409a80ef06fa218c230847308ee235c45687d703e20a9c764889d105223c4076c069073e03b209ac8cf0cea2322058c473016602c409a88b68163073c0cd8661037611a411f84770166217c2398469003e00c4062846911821f5405882a7114a03bc23088d5048a1a5c1cf83c501d909161bd801f004e0df40d9807d16c506ee23981bb048a11a41c0837d0a1220743ff84ef11890916234889e8377188430481ba847f183c1f583e9003e00c423b85f711ce18e4186816101820aea0ddc0ef070a179c23b82a508c21f3c42b88a3082e097425d8e590bdd066e05680ef0256225c33a8469111e220c0598473110e0e1443f40ad81de04ac05686610cee13dc665847308d202cc45b88cf070a23aa056c0ad0f8104d647580ef07660e1446785f50c3e1f32056c0ad11ea03bc2348135033611cc0cc83530aea19c20cdc13502561a0c07781f1106904d6095868307020dfc1be8ec90be6227423b80b31996232441487d711e2118467885e90556182c0cd88d710ee033c12f833505d6216c36c8699054a218a056c8f5025603bc0568469026a06ec6658473016606620ddc12b0d0603bc1f5837d1cca11cc0dd889d016615f20ddc1bb115a206c4528571145d06ee0f8857103760e1441084fd11c106ee36388c4826b03bc7648473033204d42df861e833322ec477838511a502ce0dd89de815b23d4077838106fa02cc23980ad03be277c50a846903320a943ff8477047e14cc6458843100e229c42b87cf0c16067415180cd14e108fe46088471016238442f87d5066e182c0ce825d0546386c0668cbc833302cc05681df11ea277c23980ef003e009c1be8477054a11a403e8199170222ec40d85b3145d0666460880b0faa20cc42f40b391ea04ac341838106fe332c425880d08d2118419b88c911ae183405988e51d9217cc414847719e20aac0cc82270fae21dc12f82eb06721bc2059c12b0d0603bc1c28834815b02b447a80ef0066007c013803108e602cc3f287f103761fdc1c284690fe506ee2a482b8816723d4239801f004e057c03c80ef06fa2e043d240ad815a04a400f8031016606ec1528ed8837702cc053830302561a041ac838106fe240427b85b30376182c21f846b08ae33c43ed88db10f60ab4067825f066a03ac359866f10b62cfc0ce8811048a15d4200413586aa32a2059c129003e00c443040ad825204ac340868306b203bc1b8837d015a04d448084f7121a02cc46684950bd216cc58c8c55163606ec1db84d71b12315c22f83f70916236c6f98623086102ce09586810166115c433846b11b61f6c06788e283e323941c288c8826b02b4152846901de0df42398135076e2ee209ac30310ae227c23b82a306c211843e786dd11461a5444040ad815a0a9447a40b386f60dfc3018442815b04ac056846908ee04ca056c68106b2219c05680b3047e11ac466413391fa216405687d081df04ac1bd80ef064e04d418a81f109a60f84602813312221914628846910dd04ce077813502560f8442982b9064e134c0f8867710d623ac15182fb0b8a1f7c05683190dba1b0c48281070265171623b813487c304d42f884d3064e04a407783eb07c20dec32d8655120e3b6a269c1f11495130e2f885c50e850c561938129003e07c40188135062a11c40638a32862b0c9c09481f1003e00c405f8a3e83e30a9409ac7bd026a195c0f886ed121209842fe874283e304d409586810cae00c4193812907d20c5409281f101de24042d981bb09da23ac4458824826b195c1938129062a07c4077812b07020dec3a08901112e1fb460285b30c7a19140dd813510060d5465485bf09a6130a3a0c1f11126195c077812b14921d0c2fc88870a0e13b440c46ed950a292a32bc031064e04a41f48315024a0dec32b8a4b1db5195e09581f10cae224c44d8673112e2a145544657825613dc018832702520fa418a812506f6195c37682791db51bb6094837b06fe23e42fd88150885195e077865a862b0c9c09481f101de04ac00f8031108a30ec37684f70c5e195c73380c712120c5447d46ed825607c44228c3b01de224c447889b0ce6225c3178657112a1d0209ac87102120b4437686c3026924361f48031121913de27b86810cf62442554c031064e04a41f480ef0cae04944824a8581de09e432d4a4d8c2218a40e788e694970c9c094881494930dec0e78b2f111e168c149490982560dec1bf867b121217ec2214909864e24244378a3f864e04a4519c3e900622414486c845024924261bd8bb6920b0dec76d486f91a602cc43746578bfa18bc189865691f304a400f8031018e23e218ac0ef0cb60c9c0948033003e00c432a88950bfa031c47c8315032523e61bd812907d200c40928eda91170e041bd8efe85730e041bd82b890a707c43cf4741910e0e04019801f06fa06443ff84ed11150c9e3c181f101de04ac1bd8033003e1d0442988970cb60c94193818b032617e45b08ec90caa2e34447474190a61d0247ac12b0d021ef2429c12b01de0dec602864518011d063c181f101de04ac1bd8033003e1d043e0865b064a0c9c0c985f916c2344432a47418f821e0c0778033003e196c2f88325064e) (ReplayFast.packedGroup 6 0x185c23d460988fe3acc74e45f9890a1aec6a485f88c0f167463b46038b4a2a5a2fcceb517ed0e861d08eea8bef316c42e45f587a2251a2f9c51d1bb917be37d8d868bcf3c846ed45df854a11ea2eec51d0bb3394c77545d383de37e22e2c61101363e4c3b88cf11e3e106469145c386aa377a2d9c5211bcd14ce2998c4c8adf19dc4e145378a4a1c32299c5ad18a5143e2d781ed0ca238320c1c1ef151a158200fc01f030513f600f8f7489ef007c710416b803e05aa277c01f1ab1134e00f8728834f007c0d340e1803e0382069c01f01a5130e00f8cc883e3007c0f84495803e36da245c01f1e89121e00f862a88f3007c51e446b803e15ba225c01f19490fce00f83f2806b007c01a443f879e33f20c7c01f0ac218ac0c740fb80823a9c01280fb00ed109e0508ea2882f37ec6dc44019c861c8438a871b0dfa16ac1da864906ba0c9c345850709f60e2c000819887d712cc2c143158b3a0eec18a439f8b4a0e7a1f4c8a108210f863b8858287730f0455543a59be2381a1d0c72f0e31050e1fb812f00a60b2c1c08143070a0ed424283751e4634a40cc871b09ae1aec3868eb50a4a000c2138e28873f12fc5158ed0870b05146ea43818d5634da16fc63705bd00460088f5a86ff16940f183bb0ea90df63598ee286f71c6438e87070fd63314779437180a21a943838e571efa3bca1b0c14709021b14396844a86bf14740f28536868f0d7411e433d8b42104a19cc64d0a721d3477d43358b86124a193c5ab1d020d7445743219b320bbc75343198b3a0c56207871b0eea2a0a0c7c18f031a05a430185da861304dc69c43058a4207ec181ce611a1d0bbe0d2881e85a3109474d42b58cee19ec4e242a79a7234f42488e8284d70c24182896484b70bc41778932835f260c49782ef12f106a600f81a9035e00d2126c01f19ee18c4654424b855a0ce4439419987ee066437c423f9ed226ca111ca37103e13e20cdc1f31c0900ce17e8032833337ac1d2412b8076143a077ceeb01673fbc38c40b1834215f2056c0ad076a0f0c5c240ad847e3222019c5eb04d61dcc327402d9782078c5d9402784460d7c54c401f805a009c00f87a9005a073c05685fb0e86066c593812a804f11a4059401f884a03bc00f802708ee00cc0584027803e009c230824b006610940cd80ef02561ebc0cc83850cf622c2125c0ad06fe0df4314890a8067066c0958ac1005a02b42fc8032804f007c212802d016611ea00fc47308ea02b400f80270bf21eba013c19b005a04ac056838106f6009c33d8a8711d1009e01681cf015a1d0c12588ee803f0e041bd801f004e0df41e880770ffe3fe43d9424b805a02b41c08a88805b04ac01680ad0f3e1ee4125868509861ef2125c12b005a1e7c3dc867d0f89090e2fe85da834718a432f419b805a1e7a019ca4d0f8900c60388bfe805b00cc121802d056a0dbc01980ad005a0ad40d187c510ea090c0cd878307d20dfc1be8297068e0d343c3845505a21eaa016c0ad005a1ea42fd819b0061090e056802d0f5217ec0cd831d00630dec00f837f00621fbc2214033805a1ea40198303043e03bc12d80ad06f60dfc01385fb08861d0c23386db054e22ea019c19b015a0dec019801f06fe092c12682430bf6110c40a831d1a010c0e330812b060619e41b5812b005a02b41bd837f004e0c5418c85d90bf6110c18fc4670db50c6612280ac862b007c0cd802d015a0fa40188315119a1fcc23b8479018204943e9431581de11a423382a711610c0e077802d015a0dec1bf8027119217ec22184670db60a9c4564243805a1ea211fc3b91715066e094819a805b02b4121823f005a06cc21283030f7202cc2b8883a860702b412183490c52184401681b307020dfc2c283030bb617e42f885de860703bc056828504b6087c117836f06421e3a121c12b015a1f1418187b90cf2090a181c0ad07020dec18185f9150d0c0e21280b30f7a00b428387ae816703bc05984730161090e12287bc805b02b43c5802d047e1f1412187b9015a04ac33c85dc848709342db402d8f1602b41c0837d005a073c3ff824306061d0a121ceb904862122016c02d108232cc0564303815a17f42fc8033003e209c1908192805b0fac00f802d004e00c41be8def1fa615ea168c4a3144d0ae60fd8203187102b605687c085570a2c73742a786fa2e020d1c349034509761df875084930c04532419d8cfa0672122c5f11d4108fe1a48cea815b18ec05641f184c21b3a0ddc3c71a7d0436657810c833b161453f4197880a121a099c0f9074103b67f18b6881631ebc3d283850f5102b605880ad0f3d02c60768469033a02c409985d319b102c605887c482670d8c1718161006211a40b183e902b6048415f860f004e1184071829f032e0c7c3cd82a50062007c06083e9024204cc40087cb0fce216408480af189104ce12f803107d204840f88133047e12543e88809117e0a9c0668fd5067a06ea11fcbd102121e1a0f8c25f0fe61f8c3e387f5067a0a9c066861b0377183465e419d82c200c400f816301820fa40ad81210fa6066a076c0ad0f3e1ef4058819b02520fa4018815b02c604843c387c50efa0674076879a833b0d24095867f0f72097c31282f7067a0b4437586071f0238642ba87b3033a1e4a0cdc1610f0504d61a182b5061a0dba076c349063d02c609582490cc2)) (q (ReplayFast.packedGroup 6 0x7ac0488ba0800b2ea457d809480072eac5ac8b0301290006002800300020ef41fb8fe517ba37047758be4800b0004002800100060fdc1ba8fe502162f9c2ce8edd199a3924016c02d1a51042e1fa8cfd099e36142368d7f176600e403683bd156e0f6427884fb1369024e3578e9c800b3f945f14003800600041fb8375000a2f8c2ce8edd199a34a4702802d867e1c6a001c00100060eec0028be717c62d2c5ee810100da066c2938ad515a2014c1fb840f1c0a066438d871903e6135437e86a51b0e374c5d9814103fa2f6c0a18bc707c20c22002cfe50001000e0008fe517ce10fc5a5400187ee0dd4000853100060ef400281dd00e22f746008ae50b3a3b7408581b7156e1c6c39087190e3a2edc26d86d70e0e1fac07c8e2b00de033c0498f4d0a3a379c5e5400580060004024802d17c63b747f58fe90e362ef400286cb01f210f40eb877903c62fcc7168bd0805b0dd4016859d0a3a188c5f2402d877a0fdc70987190e0e38ac38e87eb0e421b5c2d28ab70c161c6c29883751fd606dc26b84db00de0394067809303ae2b140168237047a1d24301848303ee0ab425e84810329075e21e8e44812716941fb81e3046e08f419b82ad01d61acc42d831515b1000e00085310336012c0018093173a33445d0409380e22b8c5738095169d012e57b8af30095000e00083750b3a1474311861a8003066c1fb837500e600045818c2317ce2eac31283bb1c860254602871b0e3a2d6402487eb1fd63fa40db806f1782000c072843d0ef22f5472285f8800301cc000809303ba075c5f18b25180107765ce8b251741075e039810b03ae0fdc0ee869917b9077607c8067073a0f441de83f706ea16ac7f481b71c862c9455b80030e361c8438c8ae709aa1aec36b868f0e0e38ac222823b03ba12dc7518517086e18320eecae70a52341c0ee423b8d76092c5e58de71d6a08ec5f6835903de09e409e86510661092e2488d9083bb011407c877908f62f2c1528eb513a207bc5f641d7976e2c945d9410b9fd62f740ee8ac6812700041fa84cf1afe024c5ce8feb1731024e6c2843b086a0fd42678d7f077a066c29383f706ea130c23e809317662b245658ac50b563fa40db8e43156e000c38d87210e321c7426a84db0d761c3436b87070fd614a411d8e2b00de176c067862d0922092c2b08bb1021607bc3e940938336361421d8cfd086a0fd42678d7f08da012401c81d7012607767f5806c81272adc0ee84d50366024a0ebcfeb15ad024e29484c30106149c0c785db03de124409f89da80972e9c04a8b548003066c025800101262bdc04a8ba6812704040498b9d17420eec721871b0dfa361c5cc81d703fb09e409e8e47018600bc2128d571b31075e5cf81e108022eba049c0410336149c1fb809500aa3e0c2e385cb0c1e2b5c72688b91b3a2bec42e83b30926390c2d5814108fe17640d984c30e421c64587854b0dae1c4c11d82b509510006025819b073a0fdc2718b4b16aa2d145a78ab51c8616ac38d87210d761bf438a8d87168e03e4000819909aa024c10781d7169a07bc3b78279027a071c72382bd005e02747e583311b3218bc75141d783c210045ae409381f2149c2c1866116ba3b145a68279027a391c0118cd68003011400080091e1a38a425b84250ef22d2475a8b4d027a3d52025c19b07ea33f42678d8507660f3c2128435087a10ec5a58b55168a2ad45a38e430b56130c38d87210e661aec36586d70096066426a85290bb612445ab8b49025a1c7a025c3f5098611f467e83cf0106361421e8b47156a109426785270016012c04981f303ae15742b08573090e14a46b641d783be07bc11c81d7169a0ba4175849c8127185c0494111890a04420cdc1fd184a066c0fe8c2f1dba1c6c1fb837507490cfe19f80d181a214746a48de70c460d821d2cf7f18550dfe09c82d5024507f60cd81fd06fe1784701856a86ff35d47018b59093e2d5a0feca5306fe01c40fe8c05093e300a1bfcbab06fe18f20fece4f1c062d2c1bf8b5883370e940fe8bad161614c403983f70d2a07ac34b8c0703362d6c34ccdc11c3d066e02081c310ba3434752819b049d1a5e67e84671b09066e2c2819a8d2b3f945f4456b8096014c6d78b4483fb0e9470186950d2e15ac31e83bb0b320fdc26c81fd174237c478246978202345402585e08d2b294c5a2463d94a62e722b5ccfd099e19d41d98b4503fa2d2a29bc01b1ce914a6294890e874b0e9429b8e03185514de1de853100e60fdc7018b0b184a11fc775871b1b821ccc60383f5099e36146bf84251ade2f0c24b8feb0c7620fc5f445138a4215aa271c3b319fa08621d2c3bb07ee138c5ab8d7518561a545f284d90749138e29b839d09c635d434a805500820eec2db89bb133e119c080847308be269c03b8917137e26b4276844913661b840bf897889c7015428980410d7e3f642718aa7199e07bc2e08191195609fa29bc3bb0c7a2d6a0d4c1a91fa508ee11d823c8907120c29b46958b2216ac5f4467587ea30d2337cb5b1aea2eb224fcedd0e321c1c390875b0b3a0eec1fb84d90a3617846d88567093e390232fc3f70e36103232bc0ef184d193e56f8ba68c7b2d54775847f14bd18c60f68e388c570bf44bb462580e22eaa311ce3d1e31186e5d48e4f16ad185e6ca81411b9d0b4671f871b1aaa214425b82d08c1b) (ReplayFast.packedGroup 6 0x17661fc8f010819173622284a48b97018436a8a3b0b1b15cc66b456b827a163228fc1311f7d120e242812f0905138e1fc873e89bf34745d944d7879a1b32036c5ab00d9134e40f8580898b11fc6238e9c898304fc3e9877e897b082c1b28254896b11fc71844a18e361ccc7d4449f88fe04c4569449d8ba2029224ccd810535122e66080a10069120e3248eb30b4e102a240c1ef1c1111062ab842f890e2d7a215c3b5093110a61f08126880303e40f6439d825e2f3a1c0c87d0afd08d65bd85f4828b051469941ed83de06540178cb0839b052c1844145890e34d2064c429085e1ce2007c001182e003c24680c8801f08d4064800f00020e742008b7b17fe00040f68bf100a6100c5a98c19039a2f3c09782cb028a0e020e6c04500a6026c09b81cd11e507b62d78527000207b409e8b53007634bc71786fa8803050c06443e18ee2377a11ac0c9001e16bc293800117fe2eec1db8234819314c4064432189660c821eac48b0129003e298800e8193032400743bf83ae35846c24385813a026c249437b9fc20fca18ac7890f6a08cc3ce4239810a026c01a42359b5217ba064c23504723f5c0008be116a606dc1df8bbb0072032211cc43f046b00045f0839d17fe3d2411a8b53036e00ec064c0c91c9508d61ce800117fe3d2460b8be1062a0dec5f88001046a0d7460f423580a6100c3b081f9046a1ab435486d70e12384411c437b80020dec5f0431580022f8418a800117c2305c1bdcbff073a3d243b48bbb00a6100c07a81fd1dca1bea1b0cec10af90d1e1b88cf6866b121c19a8658801f003c1c2418f810a13141f9400f801e0d82086c5a9068d003e086818f001e0cfe0f5809083bb3d9c28689bc801f3f5c0008c1717c20114293839d17fe3d2419f8bf106f607745a980510076345c64684250d3a1a6c35d86cb0e0e03e43bc8bcf059604bc00783d503e6369a0eec00103b90e960c884b314850dee0008bf117fe2f842c28c1f06ba07745a981b7007608f434f8c8c867f00045768aef012a0cfa1afc1c502de134a19fc1ef073a00045ff8f4904970f444ae418f831e07ac1d2423b929a252427f894e842b00d421080a4831f04340418527042a367c23e83f50002305c5768be115de2eec2678d85084a063c0f78bf1026210fc5a98039036e323434e86a10e661b5c6be85270ab216141a38c1e831f020c2938d9f1b0a106402484cf07ea0cfc2b0818f090e0aac416837b1ad908560008be117762ffc01e839d1e92305c6c387050d46323410a41dd95da0772086c10d070a077c1af410d8496000411d8ba5021a0d860008c1a821b077c00080470a4e358c1fa8083099e27cc2b084870cb22bbc086423b84960e140ef8001073a2f845ff8f4903c22fc413c823b00ce01441b08d17096e1094658818d14d2059c3a2421595da0852125c1df04960e961af838580022e921afc0010122306a125c00104960d7c5d280670002077c041804917c22bbc60d8aed099e36141fa85271ac6367c0f0856108322fc42438dd70bb60aac416837b82d212d426f8a0103250d7e1af824a86e30a5440f883086bf0144000835e86c300ec6a38c8c86bf2f845ff8bbb182e10b468b433f887e306a19ec1e1173d0c560f08bf0849700045d2823b80022bb4000821596a60776577809483af149c0f78a9283ab11f46c841d381f2075a0c1c0850136087c2e6804903d209e40c1851f099238920e6c5270b5e36a20cdc1c3110906660f48f9c832b09e409e8e46830732ec69a8f1e821b361422084391b5a0fd426781828217015410a8cd680d702542e3806a81a304f46cc827901ea330a035c0950986172c6ce8492809728d42838a78805b12fc1af40058c9612f429a4003898210ac1c3400180063b74000802d000a0ef40018c2107ee0dd438d87190d4a1c1c65b8dd31c6e167410080d0800300b400283bd000600040cd83f706ea2ea428e8b651842052c5e9859d1dd900b60018005077a0fdc1ba804b005a193a025c005077a01ac001402d800a0ef4001800103360dd45b2814b005a168446c87190a3a188c7988bd0805b00141de810a800b0eec002804b021a065400183f706ea308461685a1067a33340168da0832b00040e18d1b180504360258b56800b012c000821f0526066c0028b5680970eec025410b80061774613404b86ea0fdc0cd8003009601ae03587191db901ae001865f07ee0dd435287071ba638dc2508d4880972b7c025400380060434035400382162d646118c29008201ac1da80030002178c1c28d8717aa32440808bc108ce1de2085c0010336050c0858b56828716bc2938e4d01d9042e001806b076a066c00085af032901ae000819b00d60ef4085406b8006050c0cc8c291846066c000800300a60dd42ec8eeb0e321c7435287070fd632dc6e98d8b1c6e07340ea81d302822f54251806b06e221141848bc1130600e41bd406b9862308c03581e90ece2fdc3248987108a2722035c06b108a259a035c30914ae2f04233806b14b10666000819b091a16bc60181958a4e3bac6d48718828700040cd810b82861234573810a828730147fb8b58821712340768b4e8007066c0008003021607ac0488ac301da2d14086cde31c3d000e000821f0526066c5d58b0300062d941de808f1852052c6f28bd503be07a45fb8eeb0e320434611410b891a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5436186ac80c702442d7821f0526018c09f869d0145018e04885af0d3a018a065cc1702622eea031c2bb03d6156c34f86b10fa61b6a013c0910a4e16bc726821f052607ac0d880f904ea36f401380cb02fe018c06982528197087c14985270b5e393413a8dbd01f207ac0d880451af60f9c23c86e902da0a7c6b4806382aa0962013c21f0526149c2d78e4d012209d46de80f903d606c4022802717e2137432780c119ca116c04f8063092a068c3fd87f90fd218a43e48c5c80c7087c14985270b5e393413a8dbd03d606c40228d7b07ce018c01a409f873a305a048c5af03d612f40f580270a4e16bc726821f052606f42f38091027e021404f86ab0d5102460f5809117e2087c14985af01960f5c28540cb83d602442d780cb07af1cf41f785fe819707ac2d785270ff6017c1eb86a101961f4a1ebce4d0ee2339408c8def0d563c4c1eb450b83d616bc02f85c30a161f4a2ffc1eb0db9170e0f585af00be1a84672850b813e04821f7c76b109217820dec1eb0a4e16bc726821f052606c406b80f9037a07047e18dbd0b8506f6022821f0526062c12c8253004a0db40aa80d282bb364c09040cb813e0492031c16d0d35009e29385af1c9a087c14981eb00c6009c26680cb027e01140ae80b9017a05d40bf885504ea1a546de849507de1fec6a986291bde170c14f415d8b5e07ac25e8063019604fc02285270b5e393410f829303d606c40de836d02aa05746de8d691f6e3e520dec1eb043e0a4c29385af1c9a018c065813f0362011412c81c1037a3f0c6de80f1018a11441a0c4670759068e21b8ea281a735a47db40cb8b5e034c1058ddf0ee2032a069c06319ca032e03180d30fa6123401384cd02860cfc0f585af019605fc15d8ced04a207cc0d183b30a15068e25b86cf0a7a169c4ff89eb05ce2822069c5af008a009c0d1817503d6087c14985271c9a05fc34a81b104ea36f401a84cd01a63a8476687b481a716bc01381a303d605fc12c40cb804e050c031833f03d612342d781a30fa6032c10583651bbe1dc43b58bf5173e2fcc06982a9878e0f045bc40d387421c7c630842d1889032e031802703461f4c2668143067e149c2d78e4d043e0a4c0f5848d19ca0aa4750834102de06047e18d510196377c6598cd90ff6174406985ff0de227c44f489e30dc2272a378cbfb13ee169c4e786e114210d060f585af0dba0d02376cdbd07663afa375c72707591b762a880371a0a121c015818a86830d04350c9f113da3e1c4f2434197f6169c50d8253143e15e450e42a98fa6087c149876b17ea2fec15481c102de06047e18ec91b7a0d0407080d3075a0ecc5cf8bf30b4e0e8438f8b3d18890aa612881f3173e1a842d38e9c8347149c2d78e4d043e0a4c0f5804501ae082c6ef86691ec9035e022821f052606c405f846f15b603c2013c0630b5e07ac2ad8ce701ae04fc3e986dd0bce0ccc10583651bbe1dac0d18bfb0b4e27ac4f78a1f13ea285c50482a9004d1b763e9813f05761ac436dc1c10d35179e03180d70fa604fc2d781eb0ab6339c293818d196615fc120876b1f8e2fea06bc5af03d612f406b81eb1e8201146bd83e70b5e149c726821f052606c46de86e9053e03c42e1c1571ad1035e0f58f41008a018c2d7855b1af60f9c19f85271c9a087c149845d0d8606c42e286e901ae170c23385e68db304bc5ec46c38b5e082c4618dde8d372a6c547850d1f111176022868d08b906c60228023005e02647e1818b04ea0a7c7db81b08b8b0114374829f1b7a114407880e288bb01147238e25018e117423783ac88532f140988c268147149c2d78e4d0b8a1b0c05142498d36296c1248a6b05da29ba20bc08501360114374864f1df9018e10f829300c6105c36184288d9f2e7c3508e6c8d8f0f1c1e08b7e8a7b30b46048b5d007639420ceca7b0a7a29f40ce867f15011b0e0f585af050e1a5435886ad82fe156a214c5270b5e393434e80a383d6156c6fd88750146096220bc5270b5e393410f829309ba027c2e284cd1b2610a410f82930b8a027c04285270b5e393420b86ab838236f422544178a4e087c14985af1c9a027c20b81eb043e0a4c354c25904a60db40aa815d040e36f4351cd69053d1a8638c86a51cae01345a645c5813e149c2d78e4d03d6156c6fd818d014610a6105814d0851028e7e1873d0dfd027e29385af1c9a07ac00d802f013e028c0c581931d4607047e18fb712a9105e29385af1c9a087c14981eb09ba105c2668d930fba3aa4092877105ae37bc67a8fc31e25018e29385af1c9a087c14981eb09ba026c09b8063082e082c0a684cd0b8a377a34fc1eb0ab6105c35881c11b2d1a760f584cd02fe33b412c4417882e156a34ac5af04161a5234dc359154a296a34cc95d12ee0c1c17689a30e7a25fa031c09b008a087c14981eb0c9e031c05f846f08ba0eb401280631f86062a34acddf0692094232fc5af0416377c1a482548b87149c2d78e4d01be082c2e140df81be36f41d6464f8136021413e82751b260d346dc8dbd092a156a05ac3c50169116622c83b08c9711941d8463d8ca6158230dc63705b512862508eea8c2f232c705460d8ee2076c16d408180c2020436a460b87822dd22fcc3c9140917d66c98dbe8bc7255c4ac82e512b517866598dde828b0fd40a285588bbb01846ca41bb807606ea1edc5ab07b5) (q (ReplayFast.packedGroup 6 0x6346cb8b5f0c5e04940a2415589ba155c6c682131b7e090c19a40b581220bb429880910a4e15641fa83e3016a009c0b281bd1c9a39ec06f847302aa06743b883ee81bf054c27083ad01be118416341458fa6051217dc2a30bc5098e4cf82631335018e489806285db0aec11d40b59e4e02d2107c01b0d1904365f88bf50c122fca05fc027105a1cf466f82ab1112149c72681b30122177479d81f3041e37ec3168a0103be0efc6b080bf07660fa41768429019601b420987210dae04345d9813117c50bb61768a0913fe0b944fa40bf817e0bec15480cb07820f1c5a742fb87d2032c0368a6d05f629d21f4cbf117b62fec13385ad1ed502fe1f482a9018202fc5ff83c514060d745bb40bf817e0f041e3835d16e90aa61548bf087d3283450584ff141d099e5f88a0717b5090e0a58f3b023e123c3168267048614da1f0c0db00690a065f88bdb17ea08f41fc83e884fb15fc16b821284df048409286e90d6a0f8212fc1bd1ead076e3b881db19c905e60308cd70ae602020aacbfb08521a6a060c6c71f62321205fc9cd1412280c29940b580e60a0455e8b1f162e2fc405a8b38812303e404880bf054a09d413e8027018215342a58b5f0c52121c0158d0b1a3a337c3c6880f01e1030605f8045018202e40aa805b00ee05b40bb8a19006905560608e9f004e05840ab80bf017a04dc05c8091054a09d40e780a70a4e14c40aa802100ca071c62d84390a9e36f46df82df04de0acc0bc83570ae6252c113c50709f626c20bcc2df056615d42b88669092610740bc8227086e1a0431f86430c92263c4be898b1322263412f84ad0861089e5f58227086f254428389b6844f0ad4113898f09e22642113c22705d625a215ac943055e2512159c985138a0bac4ca4155854a054c2708571038e055400f817104733c3c15a8c65132905c60788e1682ab1e143dd87a70ef6203c15940c19a3a02fc13a8027018205540328b1282ab054c27081c701a6363a060c091017e0a9413a827d039e011401384dd0a4e14c40bb854f087205c401180211b7a03046df843708ae119c6c984930cd239fc2628a2702aa13ac52284e90a0e19cc2888a8a82e302442a780bf02ee05c41528585008a14c411c81530ae2131473f809f144e05541fc8269082236fc38c847d0e26129422f84e909d6141c4dc8937094626aa275c9c71276128c4d744e992a2254c4a744a5875a291422284a50ce6253c4da85091341131616c815b0322055478782b5131e265428389448323248c4988933055e24920a9c3b108be0eba05fcd1d017d03c65f581e117f502fe05f8161004e03c44168e7b0122011405f8191031a153c09b802b1b7e0b7c58e84c481e302fc09b8027012233940a980f119be1db407c84c51c4a034c4e844c58a9a0a14137c02717b62fc41ca81b1969a2fb47388b9e81e3054c05f80450a4e009c21c8091039e064473d802f02ce03c473b816108d20b1c351415382ae02fe0138045017e20b413740d5934219cc4d240bf817e149c0138045087202440e781b10322337c1a040bf808a009c06a882d032200bc0ac80be81ab03642938027008a10e404881cf098a06440e780d9097a054c0e780611c3a15cc06a83b108ae030a262c02f1d2d12f6022808501361ba47d144798c2a3cda21ccf3d11210bb60368be10b52307a048cd1d01210a8e15182ed1ce50a8e4b982f912f9068e5f88bdb17ea16ac2628bf28123009c048882d03460a9411d423f9326265433c8998835706f47268f9305ae18320d1c027012220b40228e7b032200bc0698d6a816f20b411d4091804e06ac05b85271c9a0a8c048827d04ea02e46de81a3117a37bc512857e834715642ad83e7003d024601381ab0a4e011407c823f012221940d18e768123149c0138045035608fc05b813701220a8c21c876d0426377c6728478847f0a240b380b1032108ee11d823f0a1a140c4da447982c2119c659828517e22f6c15485ab133d116603084590da910e602280b7026e339401381ab0a4e03e41518531018a39dc01180b1057a0a245128ddf19660fbe1428bf117b62fec2d68291930626fc4e082af132506ae14881aa87cb37bc1c8c2130afd0a8e0ab80b6850b3f9c7e482eb05fa25ca0d5c285038e1e5a0d1c8651cf6116a05bc3910a4e06f40d1827504fa0984726802709ba06ac04e80b70bb6059415183e50ab106ae0d18527072206f401383ef03560d0607c816483570a5c2938e4d03560d021f7c52704ea09f421c801f07ce0fbc2ac443984ea09f4293855b07df03e4151c165117a0a8a0a2c92f1256140c48d409f813e2fc2048c5271c9a13741fa8d85028a156421c80910fc215fa1c8c1a304ea09842938e4d0722026414f83d794460e7622f8ada8723009c0d1826104ea149c72680f91b7a0114060845b073a098413a83910a4e3934015816702e21714109855b196a377a1cec045006a1eb43dd84ff0f690e462938e4d0722026414f8dc509c215f21c8c083008a1ba443c85c481630aac05881c686830d246ef42a38b7a15fa137cf91032106f61aa83510afd06c601781671de9068e07c8e470186008c069415581462fea069c457068102c665380b081471b6461340918bf633ca031c92f124224ac49285ed054609bc274876509d624b4270886512621a141c840278b5e07ac0488063004e) (ReplayFast.packedGroup 6 0x56474680df0a4e393403184cd09ba1dac5ed823f0aa204743e98aff123908fe3b581bc82b3009c11f81590a4e20f413a836e82b3018c11f817f01be009c0228fed02b2099c41182ed82e60ba617682e905fe0bcc4be42e992b20ba44ad42ed92462474173892484cf018c11f817f01be009c0228fed02b2149c0ed81731442248c49282eb126505ce5f88bdb0b5605ca11fc0df004e01147f68527047e096c0c5802f004a3e9c2378d4d1c8d096e41682bd016108fe03180df004e01147f681590a4e3934267823f0aa2076c3b582a904b63a8c446848684b70274063846f08321e8427b423f80c6037c0138233837a2944140892505f224820decbf117b62fec0b885ad1d9205ce4c98961045a25320acc5271c9a133426e8d93069a105a0a2c0830a4e393426684dd1b26052c79d84f71d5204843b88145003600bc0ac82bb02fe33b40ce8beb07de03c44eb89eb0466279a0acc18b05860af40ce83ef01e228a45fd40df8a4e393403184cd099e009c26e853102e606140c385550aa6278408e81db01be1f4c13e8dbf02b21ba401a806106c2248449183a704b60aa449341598a4e393421080db014a3a8c511828b052e18cc711839081bf018c26685270aaa061c0c2817b004e037c4158ea1037a36fc0ac838100c220da0dec0290f121eec237883882b3018c06f80271056149c2aa8dbf07020d140ad8a2481bf149c26e8063099a39342aa853113c204740ed8553030e061401380df0046031c7238471050a05c206fc06302f6061429889e10a4e393407c81650186119c0de80de823b02142fa411784722fec07882b3017f256c4b282af12b102d611c82f6812319cc49a40639a26018c013809104fa02fc2a5848716be36fc2a685850c7602d466f811d025204fc08b82fb021904760488027016a337c03180bf0a9a09f42a5848716be08fc6df8e251ac216140d9811d02ca1d142318a22823b361423e8141023a0bec5f882a917ea099c2ec86f302b21c840a9868f09aa145433d898b122a3fd44ba423f97f610a4492892105f2247205fc0b50a4e009c0488e8d105a02c41448063017e04fc176876d0739043e11f810f0d0a19f44e3439d8426178205fc0b5004e20b4031873d017d05ae0658bf0821f26fc33d89c2817f02d4293802701223a3441680b1056e06c466f80bf0fa624bc49289311242248c3428a30817f02d429380271d1a20b405882b700c602fc1f18557041e36e205fc0b50a4e009c0488e8d105a02c4160828900c609f4126857f017e084a031c063004e02d40d88cdf012209f4293810f027e05ac08b8771022a274c11c854f05ee0adc0be819f038d0bde5fd82db81e20a064ad8f9912c905ae048810f027e018c01380b5036220b466f82ab04fa3a34293843902d63c6c0ab8127003600bc0c982b71402329c1ce8fda82d7153c140410f80c6009c05a81b119be024413e853102d608e43b8810f0fa606420b5cbfb085205ac492893302ee0bf4490410f836220b466f810f02460f8c78d8281849a05dc11c828517f506c64328a2308ca2b6a0b5cbfb0852046e492893306022472087c82d0556149c21c811b1e36049400d802f03260adc500827f19b606842df810e823720b466f854f02ee36fc142811b049a2fec0b588650471018e293855907ea02d401380911d1a20b405882b705820b0c1448cdf02e20a143b882db0afe06742e885bf042610a42218061011a0b64089806282e32fc45ed8bfb0b5a05564e089bf0d02264a05ac09104fa02d40aa82d702c605540af80b502aa024423b846308ea0eac2b8823917f610a42804155816a02440b881550a9a37d20aac17102c205c40138091016a16140ad876d05021f4c26081b1031a24842a78dbf05be248c12d869702a906c615d81b085030d641f48f1b10fa12440ef8e83023e14dc15d82811cfe10a427484370a0e260417b89b6886f261417b89c485032f6c1408227836e2d320d8c7d31cfd05c604880b5036204fc04282d702ae089c78d818d1b2e049c15d8771047202440c682bb004e05c2113c027012202d40d881570eda04fc04282d70a62153c6df81170d2e055414282bb05660ad421882390ae2089a218c0c1183e141c29e42b5856a2542217c95b0d0225920d8c091016a06c416b827d810a13020d8c09102ca09f415d81b11e36365c73f87d3024a211421741b1812202d40bc854f03621f4c042814d1b7e33dc217c23907df10a45fd427d812202d40bc81651d1a13740c68e7b0a9e11e40d887d3010a05346df80df1b26119c23986048363009c492893304fa2fc45ed8f0b03610b5e2a6854b085e063213ec77f0a4e0bac1808923123a04742a789d2828b183431a82d71bde33d205ac0b508ee08ea05ac0b502c202d40a282450475051605a80270122149c2ac83e304fa05141f4c121024604d429b427d837a0dbc15f823a816b009c04885271c9a137405a813f04fa0bb474683e9010a17f45af84411b2618bc6cb812687d3024405a813f04fa3a3404285271c9a13740c685571b7e364c2f8823a85db149c0de814b196637bc35a857e84fb024417685270ab20fd41f18091016a04fc01385371cf6090c3b6812702a6183431a84e104f9090e089814b050a05565f881b117b502d6013852702ca06f405a8cb51bde15fc3f080270122149c72681551bf6))) (q (ReplayFast.packedGroup 6 0x26e04d8228828b2d2c37a803b061e313a09dc933126219fc49741198a4e39346f78639084e0a7a06cc527004e07bc1fa855b096e02c4138817f01b204641308e4d0a6221141528291028a0d4c08d813b17d505166de86ed02a6037c2bc811b0277169c5f0411b845608a4110822f12e10466152811281b3009c0f7855b016206240ba817f04e2098425b85271c9a0fd41f386951b8e1bb47db80e11fb615e415280d6816b2ed45ec40b1804e07bc2ad84b70a4e0fd405a8e8d01b2096c41680b106560b0c4228112821b03c41e3860a8137026c4a6822112e1036601381ef04663a3429380d906c60da40868845022f0584197410d9c9a36f46f7829f02b6058c6b440d987ea04341d9802703de0cac2ad84b7108a0362086cadb004e07bc19580b50a4e2114086857e822706740ac410d83de0cac1a583311d3e084a078cb77078a31a205ac0b50382009c0f7855b02de060410f8293096e149c72683f507ce0dac063857f017e0ecc06cc47301af067406f40c786d60cac1a78635017502fe1058fb71b7a03841d640bb86d6126205acf8d004d02766de86ea8123009c09e8090813708bc11289408123009c1f383e3012209e40f7809d065e0cc41a1809b0b5e151c2e98cb105c20aac15e816719e9026e04d809d804e09e40f7855108b9026e2938e4d004e09e40f78f290662026c12d80a28137009c0f7827906620cbc1a180d6812309e4022809b0276348c1a686e908de3c9c06c8ee11a31018e1fc804d037639aa013cd1300c6133401384dd0a4e02ec0e785490a8e151404e8439023a04fc3e980b51fba337c676827d1b7e0b7c3508bdb17f6247c49989310aea024205ac09d00c602ec2a384cd016a09fc0ba81890c020a2c1438f730106018410a84c2816b02743e98063017615142a38549004e14c413e8dbf05be09245ed8925123a08b40c88ec91235027601380bb013a018c7ee85450a92058405a40b98f1a1b7c3c482210f2102d666f80a304ea04d41b78349014e2f6c5fd822709d1029e51089fc814708cc063409d804e149c21c802700c602ec0518129014e15142a4809d04ea02e415280b50f3a1e343df87bb0d0203c205ac0270176073c152806309ba13342a3811d0a8a15242c284b7001e14c46df849508fa0b7c6de81170cd219842b88ea3082a10741d583b3016a0acc05f810d132e0b9c4c3410d85ea0c044be40b597e22fd408681a30bb238542f4875d0e561c9421982651699027603180bb0a8e073c01385450a92044c014809d1b7e3a8c31980b48227137403184cd0176151c0e7811d0a8a1524293811304920a0416f89d310d21e72089c063017601142a2854917f6044c0158cef0316045676487ba8227009c03180bb008a15142a385490a6236fc0898025031620b476482df19ee045a089c0630176151c6df80270a8a1524266853105be044c40b845b01f9044e08b857102a5028e03180bb0a8a028c307861104722c3a051c063017615142a38549039e009c29880a3005202746df8ea30c6e18cc05a82a5022d02d61198ec90169028e26e8063099a02ec2a381cf023a15142a48027018e0a9408982e902361dc411c80a2822715145fd884d0a8a2fec11c8275039e12546de83550681031e02280c708de391c56d8745031600946a640df8a7a307a05ec45301c502ee06f81610232037c2938e4d00c61334267802709ba14c405d8e8d04fa04fc6c984f7017a044c15d817f028a045415982b502e603c40c3867f0d0a265a0c3c99313060bac4e04173885e10c20a2c02700c6044c05d827d092a0184266827f050e13742938e4d1d1a037c09f8d93028a049a0accc1f0d8e14f2093c157024d044e05e8063004e02ec13e84dd0a4e393474684cd01be04fc6c984f70232092408981150eda06ac0a2c77107c902f626e8063099a149c726802701763a3406f813f04fa364c27b8119037902ee08c80df0a4e393403184cd004e13740228fed02b209d405c81730176154408e81db017a1e643ce82e70f1902f601381191fda149c72684dd00c613340a240bb817a02e405d82750a4e39340318e0d07ce12546de8831074e0ea42ef417382fe149c72684cf17b60aa418a84951b7a20c41d3895d128e08bc4cf41598232009c0228fed0a4e393403184cd09ba05642a8811d03b60bec03181590aa2046401380df17b6061c27b8487070a05ca0c3c79d0f1a08c43da4173808a04a40138d730345056608c80df0a4e0564124813703b5056608c8027037a018a08cc0df02c2149c26e8063099a393429889e10aaa04740ed8553030a0a1429384dd00c61334726853113c2155408e80df027e154c0c3818502f604a40138bf117b60c546df81a3084a35ac1c2863317f616b44c9856f1381037e2938063099a009c06f81591d1a0464676825b0dba037c0ac8063099a04646768527004e3a3412d82331c9a13740b9823f847e09ac4bd830b12ad08fe490891d060e24ca0b9cbdb02e61f4c0ad815c8467006c7ac4173923a24bc117891a8233056413e8e8d0a4e393403184cd09ba04640a2c55109ee047419a411982b2018c1198601031205fc013827d1d1a037c02f823f02e6046c0b287d3028a0464137423f80c608cc0bf802701be0bb2119c02702b209f474680df0a4e393403184cd09ba08fc119855109ee047416f423f804e) (q (ReplayFast.packedGroup 6 0x5f40f787c3050a2fba0bcccfd029200640aa811d030e3a842e0817903de337c41584e7133608d4278899c82f3149c0bc4187854a00640aa85310067268c4bb89a51312188433b803282fb0a9405e818d0b7e20b46544179854a02f40c6861d023105561d98cfd16f505260078019096e133c0bc814916f60f440aa854702fa1e8406a887d08d5035606a89a282fb052400c84cf16f60f44298817d017f211405f417d801e006425b84cf02f2052411c4179991e2e1c64082651929055600c800f023a133c1e88b7b029205520afc32b04922fba0aac9a31342267c33f8c8f0b562faa0a4c1490a92133440b82a11d420a9400c84cf16f60f44007853102aa268c4c4897705c60cac2f58845067626920a4c4cd1d420a9400c84cf16f60f44007814903de05564d189890c562fba0a4c4cd1d420a9400c800f0a4e1c04422811502a9047629385af1c9a03b4246801903d616bc293855b0e020dc4266800f16f60f444228149023a0dac0af817f044613e40d6825282bf1a645f7411d96f60f4408e825902fe05561958bee82933a847648258823b0924539817f147209440d68222822b0a947508248821b1e743df82fd0f2903fe2b883ae818b24f44bd8919106626a205fc97f1312268c15789a0805f01040f78f43010a04e4017827b02da364c0f882d3029a048a017c139008207bc7a1819306620ca4017865305a605740a48f628033344c00c40a38082359a04ec05b08f20f3404e40a184622faa048c1c504e20da407f82c6804f055401386830d0a2712013c9950cfe265a00cc02703de149c00c80a102b60d8c1b4876d1d1a036422f8a23038e024418e8cb3031a15141f240918142006401381ef01220da41b18e8d01b2117c51181c70d2e03140ad816102c6047429385611c1a12dc2c28fdd0146056405f824d153e3b6c06d881313f1036e01d803d168d036656d8ee1013903161d98ee10dd902fe014802104d2054c6b48ca681630af408c40a384f2028a050c01906d6009a00cc02703de024429380a1023a1a5c05f855d0ac216140bc863b0ca2006423e8493083a288c0628fcb0162288c0628fcb0c7616141388325038e316c0a983ad0ae60ecc23a81650282036476d89f908261c6c37e80db16922d540968b4681b71c8c7458ba7085a2e6206cc91f01b102c67128329075a04a41d980d901b602c45ff803b0a7d036e209871b0e66126c06d8c01007a2ef206dcba707b62d5206ccbe108261c6c399849b17c5031618b8313031a20b415587451ee5006629381ef0ac2274c1368018817f1a5c25b8159099a009c05081ef01223a3434b811d09ba149c05f8651006e15141368e4d1b7e176c23e8e630842107420c80c500c23a7c12f84951a410316136810d01b211cc23a83a7021e112c24a8661108a15e4194811b025203140af40d9875a267c4c480250d0a036406d89a1054a0ca2086c3b3075a009406c80db065205fc152810f0af2046c08640db862621140c58889021d02fe266802703de024434b80a1023a14c47068179022a36fc23e80bf0926107406d817f054a05cc11c86610aea15c442283ab065a0ecc094816704f2057c0bac22d044225aa0b3c2b5129d057e0af8c6918be1764635415f97c638c45d940db8656211406d8238822b09a467781148033149c0f7856113a600640158d99032602d4192877e82af133c06fc0c1096e037a08ec02703de137429380851b7e10e424784911d1a364c751863c81b70a9440b832b050e18dc17040bf8c6618dc11c82a5065502860138091043e12346bd8a55052612dc050826d02b1028626e85270b5e39346bd84cd023a143c7518a5503de36fc7318421083202841d3844b04b1028629385af1c9a3a8c227803703de0eb401280d9014215fc10580bf05c209c419440d9864a057c0c5888908f502860f78cb3108a1a4c34a4091804e07bc04886530aa202f42a580a11966197c05b40b196fa2e2c5c484b516cd028629380910a96393401385510ca2194c1f181ef09ba37bc0508e8d0bb6113c05882ab105a280471283ad08ce083c21140b187c6365c62d80b0817b0a9430f818c8143149c048854b0afe37bc72680270aa2194432983e309ba087c795820b052636f414f85db08a60284058c3ad08ce108a048c0270a4e02c40e785af01b209c40488439017a15c41a48dbd02a502f629380b10b5e009c06c8091061a10e4138827b0a8e073c1f181ef09ba046431c8d9718b6176c0b1836302b6054c05e8ebc812302c406c802704e209ec2a385af039e02440f784dd02ae18442ba8571108a0cb40b3817d105a071c7ed819f0272036a0b9c42f12c5059e3088c5b19d20ec4228844f053e19a42ed415781620364152802704e2151c2d781cf01220f8c0f785270232365c62d847902a608e4270857302ae39fc05a8ef11ddd055e188815f02ae35a41ab829e8277052c09040d98162151c2d7802703de063406c82bd07ae071a06cc0b10a8e009c0f7818d06620cac164884501b1046641682ab038e329c0d0858281b3009c09c80b10b5e06c42c2809107ea08e460f86c708261c6c35d8c2717b2312c5e240b181220fd41f183e7004e07bc2938e4d0ab612dc26680b104c209c40bf817503120364186831b107a36f4376803502320dac750815b02a6048c2bc809b17d604ec0a2c1451db5) (ReplayFast.packedGroup 6 0xf44079854b098621f4058854d031a0c7416b40f384b628da076c5450aa205d2017c531001e0064402802900560914017811d0082059c0a181b3037e03b42a680f3017230545f7896312be2f7c2828327181503ce298800f00322014014802b005e04740208167028606fc076854d0ca20c7466c80f281db0af40b481ef1aa23fcc1a480ed0b0105a62938179063a20f41b7414382ce003c00c8531100a00a4015802f023a01040a1854d18b6057e0b1807682870104122817b03de20ac52183a509ce173c5af411d848a14c4402815507a2268408e899b0a0e08d415e82ab105a329c734411d87a215140b982ef051d00be0a181eb0b5e00ac298800f00322014014852707a20474017883d04823e7a08ec5af005614c40078019100a00a408e8cb302be0bbc120858082bf00642d78531001e2014014802b07a207ac1228223040e094a08cc1ef088103b63ff80bf8b82173c32c404b851a0a740e3402f9b6a0632015c6970a62003c00c8805005203b401581ef0a9a30545f78bdf0b520d744c9402b81da14c40078019100a00a4025802b182a00bc05c80bf0a62003c00c8805012902fe444815507a220b45308a5d196619ec531402f805600bc298800f003220140148095812a152c03540958a62003c00c88050a4e393404a402f8a62003c00c88050052194432980ed0056012c44481670a4e0f44155882d196604640c8828d05823894017854b0986335c670890f035500be00c83d10a62003c40280290ca62224293857b0ffe0c842ea8186805703b40078019005602e460a8bef17be0d744ad402b8a62003c00c8805005200ac293804b02da0c94076815f0a96067c0df81c500823054136810107e6059435a8cb509de160c65387ff029a3f82015c527001e006429888050052012c076815f0a96067c080816701a201040c9816900561944329888911220fcc2ed802f0832107423d83b3017d067e44481b302aa0f444168cb3134226244d2867b191e32045c38c4117d600ec16e415f81da012c0b38531001e006440280290a4e057c02081bf02f2067c2fe86590b9e18a4273857a833f012c00780190a622014014816702be2224328844d182a04040878cb502c905e6293819309660d820afc88902aa0f4413140ed8032012c0e183d102aa059c298800f100a00a444485af04c5012e34b80190a62003c4028029009615340b380e302aa0f440af8946809703b4025411780820a944548e7b058a01da076c1671b0a33f4236823a8097059c298800f0032201429381790096393404a83d1146d012e0bc80ed02ce0064007811702f607bc60a8bef17be16a41ae804b14ed05ee02085270aba365c62d83e7142606a41b0417982ce14c40078019100a00a415288a90be206342408557182a09b4243865881db059c29385af091a07ac0c68e4d054a006412880ed040e0f441114167801e006429888050052151429383710a8a149c0b3407b80f63a8a05fc149017d05d629384c3068e1c020b9c99f134213cc4ce416799661c020afc99b031a0a9428389a0823b0a541a4834509a5045e0aa83d113363f3c4a3407b808207140b7848b1ec50076020807b003a330205fcc0f18162e8c1d08bcc805300a40f7811d0032003c046cc1517de2f7c1ae8c0d0c92265c0b0815b1266023409782a7179902365f78c0d02622ee203cc2a508ee11cc5884029817e0064007802915d60252014c0290a4e15841fa855b017e047400c800f011a15c4422807919b216fc05e83490c22156c78d80e3104e3d8c06886ff022e0c6c0a48ca280f301e41528c1502e602e4068832d02522ff46078f49181a12d45dc40e3808217da046c00f0032149c5098a190082023407180f302da22441528a19182a076c05c836301a20c6c0f88a9f029330345dc812d1799023600780191426010460a808d047103ce293819310920faa071c5271b2e316c0d488370b0502e60d88bee811b003c00c8527054a064c259858304260d2c03cc2490da22fba014c11d0032003c266802903de15240bd8c1517be2fbc2d4835d13262534750882b103e0772014c0bf008201e40418055011e335c58e808d00521844079835f00ed01e605f811d003200a4308884500f221f41a480e30346084c706846b017205fc08b882681c7010414481bf0123058c6a04079801e0064266884502be14c403c8e0d182a2f7c2ba817303622fbc368817f02ea059a03cc019098e01040d681a3037e2172014c00f0032047426684cf098e02fc2938149182a073c11c81db012205fc01481b1022e2fba014cc15012206fc0e28239068601e457580d5053e33040b1815b08be038c014819f07e501e602083b302f233040b180788123076c11c804103622fbc0b1836301222bac6a041db92c625943398966839f01047648817020b158c0828da48347207c0d141b183c22f7a0d6c0591a4e068a0d5c5db083a106423d41a38a4e151c1b0415f854a3a840af41a1906e16020cfc6370842176a0bccb371655052629385470e0102fe00c80bf0d2e0f4205fc1790292047400c80bf033e0d2466c85cf034207bc7f9882b1481068600c81550ab615c44ee40bf82f200640aa8531017e067e0bc801902aa003c06a8c1483230adc08c418788aa3e120bcc01902f20f440bec46d1b0905e61528149003204740078179108a)))) (q (q (ReplayFast.packedGroup 6 0x74335807d01520dac12280911bf6023404c4091803a01f4122836b015207ac007866b1a0a18b4048809982c2056c091809f012b24c44978679126902461b580a90cd602360b0815b0246169c4b089c3125e24e44c182f3144e04243318c6280fb07ac007801d0cd600a4087405f84f23f2c72380c31f7a0b8420d82991d4500ce07c876e805322247e088a8804f30cc01381fb12e1009e2cc8c32803b007401480270066017c046800f1f02000405d8bf102c22a7c0ad809f0286032a02fc00f057e0a941b78343011a017c0008be100fa164c2d48c9a80fb260c4e082f112f100ce00780271f0200a40f5855b099a3a84019405b83860242019c0bb001e07ac2ad86bf099e00cc0e18098806705541e880d4804f00a400e805b006607ac0468027014100ce0f5807d006501e62c785a918e901960208e7b10b900ce063808d054a003c10b853100ca19b404a807908e6333c019896d076e091a04acb7b07a200ca03ec2a50aaa15042668817050e0254032c28500bf2fc40008bee80b700a406b855b099a003c764881705120a1c081805b0ab63b24152805f0082062c012847300f9016e10e82508053344c007801d0052016c03281eb19be08ec00e8029001e3e0402d806503d6337c4158d8302ae02660ee84e880cb003c00e802900b6156c25b84cf00ca171c7708479004602640d9817f1d06026c58a8b431666049c55f409b9f0205840ad816308ce047c06187d3153d0266146829906de0a74007821d04a501962ad84c700520074007806519be1fec1b280e080cb003c00e802900ca20ac784809b17b605840538135047d0196014836d06ca36f42ad84c7001e094c713815280b70a9475085c1099a156c0f580651056337c2728e7b00b500a6014860f0c220272014cd130051025630d8ce5010a0fca032c0a30c3e0f342e088990d9900a604a81eb003a00a40bb806502e2009c60f806d01322702032c1eb10ca06940328152805300a411d82a51cf60312063c17d19f903162308473075900a604a81eb001e085c00e85550a82131c0c2802902e2009c086828517d608ac062829509ca0772062c61b07e500a604a8185099a133c25b81eb003a003c2988817058a0a2c1438671018a12f40148158818b0a1c672828508e60aa40194029805203141218fc702d611cc03680331382026415440c588d211cc0628033055202642d4806d01e102664c982fd12f1025604a855b099a00740de80990c3e05fc01382da8133156c00e8095037a1334263800f018e009c08a866d0131031e04a800f17d6085c04d4099902e05a41448ae8812b156c26684c7099e003c3fd8ea504b2070430f80e1052e02540ce86b704a9025606f855a80b70ec423283ae803b007402d8aeb00022bba02dc01d03de016c02f809506c6058c0638f630132044c05d409981320652089c09506c607bc00e805b00be031c7b180410ab605bc27e84cd1d42003c7c08161153e052400089f8818f02541b481ef003a016c02f836302c601046a0409583de00742ad84cd001e025430f817f065619b4063409583de00742ad84cd012a0a1c40b80d7804e02ea04ac01d001e19c404a80c7833a02ee60a80a18002307a04ac1ef00b6017c020855b099a205c761802510b9017e2ad800f0d7e13342678b7b07a202544d1899f00be2624750817280bf1a0c050405b83de156c00786bf099a133c25b836b1d4a2dec1e880c70ce2016c30f80d680b713e41b58dc71f1e205a00ec01d03de156c23c805b0c220a7414c84cd098e003c05d804b0436017c0b440bb8c22183c1b5809d833a2c3a00ec1ef0ab61334263800f013a0fc46d680bb042e044c1b483631b7a048402f83cd0039044e05d81128243226459d844a8177027429581ef0ab613346d683f1098e133c007836b1d4a031c07080bb1b8e06241388e27043a36f41d8841f0dd102760b6836306d236f40f78121079a02741d781a50039048600781ef0ab6059c0b68363042e0da46de84c700be22640a9405f801e3e040f7855b099a3a8426784b700be026c5f5815b02c2058c54f876f169605d40a28121024604d41194175878e03c20b6c167022707bc2ad84cd098e133c0078113052a0a1c2728817042e05b426b882c82db12dc0b4866d065606246b3802702b1044e0f7855b099a131c26784b7001e19c410b81691132187c26b811282d3026c5f5819d102e0a2423084731b99059e0f7855b099a133c1b58ea502ce031e1b5855b096e0a1c40b816904a205fc063811282d30a1c14b836b0d6e044a0b3c1ef0abe0f9c2ad84cd098e133c25b800f01c2059c6e340e182de070444c8fc3030203847ed41678ce20874713828900ca0ebc40b83b301ad042e6ba810a828704dc153412787862be208ec3f711a103ce263852881db0214257407f855a01fa058c1e3159901ae4688c89080e30f2017c4691ced00ae15d85370052049c09240298fa604fc7e3401997de04bc5e6400f805614c40078019100a00a401783f5091a02c40418487077e153403580ec8163003c00c802f091a133c0158531100a00a4058854d0cea03b626780491fae21d40c68193057a012c155882d11bd02c624683bf03ae173c314882b09ce068204ac155049500be298800f00322014014802f012a0064298800f100a00a401780ed00560cfc04182450a4e) (q (ReplayFast.packedGroup 6 0x16940058090813312dc556400b9852002c03ec07d1831002e60c8c290086169404c80811ace06cc54e851d03f208dc0058eba8133393c5d4409580e200ec1ed8c428017002c0ec86d280fb300c1dc807c812300046078b57011b0f2477440818002303a03ecc0300e22ea203dc74f0e2101e634b801a80972f0c612812d17ad00ce01d83c31e19009e030866307f21c6402f8e8f0e2607cc26a87d909560ec200dc027183200cc03c8027001e300c6108c2b00362fd40258be500f637fc74c871b177e1b2c0e682c90ded01ee0a583c311722d5a025c00f185616547e883731aea3a1405685211d3237cc0ea8bbe8037003c615859518423f4409c804b08fa364409d8bbf00363a641d983c311662d5a03cc0271832009c0078c2117a63f446018c2b090a1654025c3730a420f046f9402780f2009c0258c1717fe11fc1b98597080a0c1203cc02717c201ec03c80270096198c019800f1aea01f41b9808117e20f445bd8a950cda3e043358a72810310143188c1703e6148423f830280fb35d463e870b16f901ee03c80270096198c019806100fa01ec639407d80c2198c0078f390ce2270a03dc47f0a421d6203cc58f0095017e0308595080a198c39087191d1e1d6c38984d51a1e0ec41ee85cc804f01e402f804b0066003c01386711da601a40a887d900f600044fd80b3170501ee3ec8405000239f438c8fef181901e6019800f004e19c476981510fb201960008bfc804f009c025405f80be012c2ca86630066003c03c8d75169e14841b983c11dbe2d5202fc05f009616540328bdd0786236438d86fd1d1610945f1859511b21c6c3998bdb1d323efc5d98d9b148d01960f5803300ce012c2ca8663001e019401d83c311b21c6c39086fd0e2a0e2c25b855b0c7619ac05f8689152a0d641e882551c4e0202032c40517da30041e3870b09062ff47428bca80bf012c019800f00ca165429880730cc6017c03ccb4b00aa270c58e867080cb019c02585950a6201cc0328bdd00760f0c46c871b0dfa0e2c25b8be31d3210045d940658066003c1b5863100ca3b4c3078f3d02aa0f4401b40698ce23b4c0a88aa080bf35d431880651da6184c79e8f151575012e034804b0066003c03c8c070b5a2fe4612864900be2d6c03d8bc3195606fc085407b87f210b424f83b31f05017e1fc803b078618247148131025e109402f4079801e00cc02585ad180e309403c8b5b1f0604041d988d90e361bf46c381fd178501e61fc803b07860994036ce29096e10b42008bc28097012c034c00f183901963188209040a0d9c06e404b8066012c0078c0717d2021c33783c300760fe46128bf90c9224fc212842d0906017e5e18d9b17ad012e019800f00962fa4043800f07823bac38d86fd0cde309401d8d8707162f0c25b840080970a4c0078c6f1aea0d9c0a783d102aa189a019c02f15da0072017c53100e60072015c0b31d3900a62428d78804f1654788401d803a009c0208ce301750076013805f003a00cc014800f008219ac02580a900d203440158b5f0c5a338c032802f02ee02644b08001017100ae068826d005501a602f8027003a01a40bf827916be324c316802109ed01a60078029005e00742a9805f004e01a407d86dc805700ac07a80411f7a01b42a18557066a0fca036c0f513a2389418f405f804e007402f8065008200a40078ce3005e333c013801d006626fc4dd84ed1365019613680e30232019202fc029001e00bc02f8069809605fc00e8551004e00cc007866b04da0404015848705c60c8c1b1807b0c2a26fc4bc8917135a025406785e480bf00742a980270082012c43a818b004a057a025c01d004e00cc007866b021d00ce0198889022d00ce02085531d920414454402f80da01e2015c551090e3412013c029003a00ac01981ef0aa6003c335802700fa043c44488a9054a040c0174033805600a40078217003a19ac0138033048a012c20080688097003c3358033015209140b0816300be012c682862d0131012e26684c70ca209e43b781950186012c20d85da80bf01b40484033821e222445482a502360a1c0198bdb0e7a0bea015c029001e007402f81ef0aa619ac013802b00fb0914034ccdf047500ae08785f111121964317862d0055017e34b8029001e0074335805f096e01a4013810f10ea063471280b705560af4653821109e9009e10b8beb004e307a034c5f10179017e034805f048a21d4054806d02c2056c0b181af137e25e44978939122e03342f24069842e307c03c89710572307202fc21700be009c5f5405f842e19ac087806d111222a44b8894d0236040c1238fd1122e036c78680690c15016e09c8122806f29d4548867b152900a634b802900fa007402f8037183e017c122836d015207ac007808d00b63544048c97112c2072c4c1405b831a290c2fe8fc4806f00dc68285c701be0d941b6805a80bf07ac0078ea50182307c6198c090cae30b2014c07d03d60dac75280c1003a003c0148c1f00be023404d81b318663a4c38c871d01221fac03780e503da302406d8e4b175d026e6fd86510ba606346cb8313089a049405a869a811b1644619405f8ca200dc25b81eb06d63a9461985911d261c6438e87eb0122026c09e82791f96017c796808c8137302406d8f0681232e445bf8fef172d0236128818b0696359203ec1eb001e) (ReplayFast.packedGroup 6 0x15940a78e851e7238741b68ce503e60f2436a80470fa604fc00f8bfb17ea017c38740478792011c21e8cd50731007e492892305160ba417282eb124224cc13b801f03d6127432e40a98e421ec204fcd931a79023e047807d0792162c2988077078e2ebc2b28dff0b621c644558dc91751023e03e83c90b2233f45d583fb1d563d7203ec07d1c060f1c2c88c0f11b21c6438987210eb611fc1fd8521182a198c687896f095101f60008077174500a66d6818e800f004400382930052023c054814f18560fe43b681411c3a0814742806101062f5c03e80b117862fe407b8273027a030c22b8a05013e0ec2054cc2b182614741de83750b3a3b7a047c02f18561db40a08e85029e07046178bd71b8601f413a8bc280fb0fe439f84450bf1010e1fc8f0280530a4c7588b650296010c1e38029181e2bec5e983f71bd202c40f48bf4805316745b2814b1d620fe423f88d90e361c643998775005207a403e81111fbe2fba03eca83179100a65b2814b011e3ac46f2802915d62b3c28c8f2e80d31934034404396ca052c758800f18222f5458183f7077a37a40f48bf7090630c2003c011016a001c6158043000201f460940438002304c7858c2e800f003c0038c29001e0004608804d07fa0a4c1e38eeb0e361c6439986a51cae0224735814117aa07cc02d8bf71862192428f8043178101f61e483fd0b3a0f1c05940439a7a11f472e8f9b0735001e14983c707fa167420787190d4a1c6c39980010086303c60a8e6b0a5e356c28e8bcd000e01f467c80af1771010e1e383fd0b3a103c38c86a50e361dd439983c9015202f4322851d008502f66168e6b17b1010e29a84b710da10942508043092d02a61e483fd009a0f1c2ce840f0e321a940448141001e016c32d859d078e0ff428e80a917ea2fec76f86451169016e1e48ee10272016c26484d11b2605741bf8d3080b70f240248f2b072e03641f1805a816b004405a8bad001e2eaa05ac00117460f241e3859d00aa2ea4059c40f08fe1c6c3d18d4880fb000457583fd030602a45f740299bd2083472d401180fa0a4c0148b4f00222e8402680b3016a301a059c3fd01662fb2008c00117fa02f460383fb17da053c742876d06da09d45e582d905460bec00881eb180902f60008eb117f901a61e3859d00d101760f58061029e017470e836d038203dc13a8cd5058e192c36a402980fa2d3c5f6802917420ff405980bb80ee301a05ac3fd016902ce0078c0501530f1c18c402997da2edc098800117fa3ac47428c07027e2f2c7e88781005101f603e800103d22d3c5fe8f3f06d604f47e5862f145a02cc5e58ba1090a0ff402680a9001e301c05ac2031c1e1ec2054c3c707fa30140cc859d0366103c05483d881673a143648e1c80fb0a4c5a7807d180e02cc03b8ba0816700045fe814f00c238741b38f2b1c02054a03ec00117fa2edc7588ba100fa041c0008bfd1d622e841fe804d001e301401c8ae115ca0f1c724859d081e0f6467c81ff04021c6c38c81b901ce1ccc352828301121b1460481471ab602bc297407d87fa003c602851d176e00e45708ae517963b6c24283c71c92167420783d919f207fc38d871903721dd46a48d2b1a5a1b9c002837906ee0b3c2dd407791da1abc3d84043890a2f4a00ec01d006316e400785b6803b00c421f803100360072018c0311abe01dc02180b280ef306c021c0770062010c03e8ce3012101f65f08077806201dc00e804319c6078c00083cf1c9e168c08e82d10822378461f40778062010c7278ce3174a302c03e8c1880d30ce43a683dd1d66102a02ac3fd07f22ea2018c03100aa01a4020800119c631c2034c05517ba00c467d8055173a0ff40008f6f09be2f7a02ac04100aa00c40008ce31821015605a8031003a01040808ae70b5a2b745d08c0300aa0f547a38077180e333c0348bfd09b22a8a05acd1319f600c47a4800115562e8a018cbe1016a00c45d240b5803a306c2d1808718362ffc05a8c1881730eb475683e0816f11fc1da8e30805f0004609401d81760f3404e801d1f0600ba00ec3cd1f062d0400e40b183ca0042056c59d1dd1028e09e8d2e813b002c5f5409180022f7a03fc03b1ebd002e0058c3080cf293c39a8d86801702dc03380a300ca02dc005806700e20dcc0564067812201c404e80b700ce2e9c02085a51ace06cc25f80b080cf027404880b70016078c2d28e9d0e421a3c36b871b0eea010403383f9079a04046b381b3047a169425f83c1073e079c4ea807f0a2d024604e80b70b4a002c0518c011d3a1c6405c8091174102e62d28c011d3a1c64389871b07f21b2c23f8d49002637440f983cd0141027605b800b013a0fe47bd8b5c813b02dc00580a31802169474e871b08fe0fe404e40b78146002c5ff80710b3e02d625f8373182e11fc5d284071a8502ce0008c108147028c61840ad8002169428e8add0c4630fa003c0070c4502a638d80071a91029e0008c0c8147002c60f80a3014e393c0008add1745029e1fc8e3f0ebe37845d740a3983e002c2d28001182a309c23f83c916ba0fe41e388ab0c0502865028f710fb1027e1c684b106f6389a04ec7b71a91026e30b88d8812b19340988608812311fc28e8d03001a1b8a02dc14d05a6016a03ec053182e340c5d2400b97ca3064005809100fa321c04a8b9280fb01f4048cc291832))) (q (q (ReplayFast.packedGroup 6 0xaa004c01700122d62015c009002e007c10f80711689005e01d801707b6005c015803b0786325a021c21f0b0a16b4005402b8012005c10f86248013003c0048b5b003e16640048b5500562d5a019c07f181d002600b8001001230341e1800f182639e402e87188013005c00480670012005c1668ba70786005c1fd803b0b3238a421684251cf21c6c166803300120dcc5cc8f1f0b662e6a019c0090096022c00b82cd067900260078033184a00ec03b80330012012c0ef83c3001e010c78e8bc2806701b41e180171cf21c6c37e803b0012012c0ef80a3177a0f0c2cc803b07f638a45788af51cf21c743f587210eb600cc38c8373184212ec67f88c701ce03a4027819701921a44332851280db0f0c00b8599007639e438d86fd0012012c0ef80a3078600ec1fd8e29085a1c647f78bbe801301b4004408b802e003c0f08bf880db01b400b804b03c22fca036c01700960f0c73c871903c23fbc5fa40678076003c1ed8bac8097019c0258017001e30942d58fd1001e00ec1e1806d006501de2d5801680cf012c004c01700ce16ac0078bf91fa2003c01d83c3081e38a438d871d084a10b435d87eb178603e4022877917ae3ad400488c680cf003c612404b802e0f0c1fd85991cf200cc39086d70eb607ec7a98f4a8087003c09e80f904f23e8420080c31dee116200fc01f002e00d200fc017000e007c021800f1d0a2d145aa83fd014e2d5a021c3c116aa02345ad401f803e005c00380431d622d541e0800f06e62d245a28b59090a0ff46a4871b012a103a021c043003e005c003829300962d245aa83d300ee2d6a025c14f00ce0f0406d804b01b60fec206871b0dfa3ed41c5404b971e012c0494067829e04cc71a80a48087022c00b800716aa010c0338b5700aa029e23f83c11d122d62033c007002e007c5a683831d0a2d645ab821900ce347c5a34043802e022c5aa8b5707f2010a045c017000e0f040458b5481272e547c58e32811b03bc5ab408b96ae003c0778b5a80ef121403b40898a3a2ca200fcb4b002f007c00383c317c62f9404480711caa02345ce800109421c8c5ef842d002d022600f8beb000e0e0c00785b70035005e0a08017176501fe5e685211fe101de1b98a671e09018e0a085d8803f001c00f806300ee3ac4000800f0786303c1fc847f1dd61c6c2e48c1080ef003c01d8c231e6a3082031c01f001e001c01d83c300ee01fc5d58c2900c63bac5ea8d090e36039437e83891b0e10947cb8bc080ff01547bd407780aa007c007800700763a44611405d9fde303a00fc293000e01dc00f8001078601746098e85029e1db47e88c2b17ae050423f8eeb0d721c643898c331d6e04cc2418bf880bb01dc14980070112007c03f800107860dcc02e853b181d01760f583fb010600ec1e18f3d00c2053c02e8f3906da070412c85911e0e19c471484b7085a3cac0c682d7178a0a9411c407f878630bc0778c28803f30940008c0d06e6148400f87191e0901de03b8007184a0f4c5d68b0500fe169c619407f809a2c241e1840f00fe04ac38d81bb056206d437e8ca11cae2764066837c80ef001c04583c306e601dc29d8ba881172e9c02683fb0406022a044c0071fa23dea00fce85184237645e84011803e02e2003c011000e2f8a02dc5211f650046008800716a9004600880071802016c0078c231d622d94606814b18420dd41fb83bd17a216742448a9680b70a4c0538ba7009a0ff400783c71846167420787190d4a02240a0851d0e361dd46108e6b17a2016c5f981e50a72191c6134011800e0044600404781762e82008c007002230347018c248023011c008409187f63272023c06101063a1470e80490792011c05c4011800e029c0038011174e3094610804d0a36162c6138663125100467858c22800f001c5a58007012200440038bdc802f04dc07c830902ca04d47de80c3002e034a047c9030cd623fa008c007002102365ce8bc717ce39ac0468092802300445f2847f07f2003c5f3808d1d3a1c6c6a480310f6d02362c285a10139004678586070b6a0232003c007002200d2021cb4d169202c45ac403580022d42014c591160e0eec6f640118022001c0148eb1052600440038029029e3a1470e876d0516050404780b5006a11140218b6d172a138c5b940439d0a1db40a0814f011e02d470e828b006a11141fd805f015207cc1e486d509aa3ccc3ab873b00862d5a054cb9316e21cfc5b5405f80be175a047cb5b1d0a2dbc04787d301522d642c58b4d0c9a126c057c7370e9e2a0a054ce1d051600d470e83c90daa115c057408f9c3a011e1e480470da901f632a82d5065100a6014807d012a00a4047807d16b62d145ac8b5705260ff423f8e9d0e321a94669800d1b1602245a4814100b5023e047807d012b16745ac408f80fa2d340478f6116b22d5c5a4864d025e1822047cb4d16b22d5c04a8b4680fb003c5ad4029968a16445ab83fb1d3a1c6435282031d96372200fcee10051001e0088007011e01f4149801f016a0f2450284450daa13542b28e1d03e6017c054876d02823a141fd80b280bf387474280831c4e15dc02f40b5887a02960a781030ad500d60308083140a0ec47138aa70aee17547f083f3014a0e3c01a40b398522f5439f8bc0815f0fd41c940a99e661d6c054405f9fc2367a014c3f5099600a200fc0610106) (ReplayFast.packedGroup 6 0x5c000801f0b62198c322808f004e191400b801d0cc6161c28d847f08121b9401e875b0e2a159c2768686803b00a4000c00f0002009a002c1d30055000601b80010032008400b8407003a00dc0028d5f004a005c0008021002600b403a4005800a00dc01f80010032008400ec1d3005d001600080190026008400b8cad0021000600780270002007400b8019001234940124001806e0f2c00280350022007c2cd8017003219141e4851d0076000409481390a5e02bc01540019ec2003c011865b00021ff2011c3c906d600cc02180d91de20b4c1058fab004603fa021c1e906d63cac13884d100fa0a6a01dc64508fe101c01e80991bed00ce02483c900760f8c1cd8033072d00ee0f4836b1d5200ea01ac00f004e006401a8053002e340c00440358032005c01b8f6100263fdc012803908fe100c1ba801f0c8a00d42cd851d1bf900d600f864508fe014c20183750a3a352466987171bee1a9c3988cb70a5e072405580148067021421a843b08ae14b41f98907006600d201fc087080601aa01bc00b06e6010c0228037004a0134010800f004e17cc00b4037802e00842448407001e00fc6718011006e014c3538d8a808b005c0218019001e009c516802b0c9a0dcc23f8407001e009c07c80450ef2109428e8df6808f327c013403d9a7600f2021c00f0016009c00b8043080e0dcc64f86fb003211fc669403d8e8e00f2021c00b0086009c00980190a3a005c0088ee70df63d246c340438086007401240439f5a0092020c07b0e6d00f6322859b0a6900ee12a825904163f0a01ac701195200d414a881e806f1724013403587da398a019cee101d900be058802a800300040b5402d800227e2015c00117e100a60008c1c804f000460d402580022d4a010c001179d007e0008c1e8033000460b401780023062009c001177500460008c0a801700045ff400980022f82002c00115dd000e5d28001800a005c002800d00062e74001800500023eb45d14003800a005c0058013001e2fa4004800b0026003c60383c103d600140e18b0b16122c1402083fd0a6201cc6a28ce3020221746198c13184a008c02c80571a1a169c2b68bc301f600445fc8333000630aa005c00b0026001402083fd0a6201cc00781c303d63eb442e8fd9192204040128c5b01e60ecc0c584cd0b22007c1b9801904ea00846868d41049e0d4404f8029006500861fe802915d500660028fad19220ecc00c801f0b220ff42b680291771007e0048a5317f900660028fad14a63032009c00b003e07a400281c30082006400980731606066c07d8bc11f5a304442e8c230856008c010802500ae2f547788ec3034d007e0098bf7000a002c0e18041003233ec0398afd16022c0c5d583fd1f5a040464883c118222174011805900ae3434611801f178200441998c29005230bc12b8c310b0a000e324837311b23b7c38d87210e32148c29286fd0e2a1c1c0018e371c76111c22484db0e721a4430c835b0d150046020829f01fa09d42368010803f004c6118bf7003204c405b8c288033001400b8013001200140008c7f1f5a31b2009c005003a167400f8005020234540118c910766010467181c3002633ec02a8373001212fc0158019032a0e8c0168425004e0e1a016c0090746001477c8c99025200b4757809a805b1d2c5e8402b897e001464883b3007a3c3200cc0191779009e381874f0059007e002804119c6020200cc47f0111004e0028013002f087c00e4013800a00245ee8041038600046b38bfc80230b1c6a0400d9aea0072005c01d0009002600280079fee0072002c005001a00d2002c00d000a2d14004800715ba002a002c00d16aa00442b2800d16ae0fe45578ab30016002400385a51d3a1c6c39087190eea1b5c38981e3197e001428483b3002d00160058009000e169474e871b0d961dd423f83f903c6147465f87110c06353c00284b90c82004c1bb8dd10e7207cc0fb87770fb2199c0314011801a2d5c0048007043e002c29885b500222d6a006c009000200345fe800d0012001c00580191e9e2e8200cc00d00120f1c00381b715c22b9400585a5043e14c46008c0307f23a7423f871b0e421c6438e86bb0dae1c4c3f5806f109e3db411e81f3066e0ab43ec85dd02822f2c2538d5d019e03ac35981f510b500360048007078e002c2d28001003e303c1fc840f0e3a1fac606847f03c600645dc8c59118e00343014019981a074c7b08bef003201a200fc009000e087c00583c9006202b2008c09d07f616940138e3e80170004008800b18210046007800b005e003c00586ef002233f41d98d85084a133c1fa8009000e000403985991fae30345758c0f177235bc250849f0c763b3c5f7401180160024032400b8022002c5ac401180163c2c0048b4e80170024003800b00222eac1fe85ab1d561d8a008cf0b003d002e00f80610016004400480070086087c1e486d515b600ac0e38865057a163404e83c7006e15e466b402b803e002c0088009000e0f2402183c7036e172a005c0110012001c048804300161042008c01f001e01cc02483c9140a113c1ca83f500c2020c0088396803f00246028009003e003c023401f80123014004800f180e007c1e3800918063a4c0138c08803f00242d58006802f08dc0f980a0801730a42d5821f0b6a30bc013800a801300241e0801f1556)) (q (ReplayFast.packedGroup 4 0x12000c02300f2006401386450012168c00b80150a3a1c440008747003a3b9c0178010802b002401380170b460104705400380060092000c0010059004e12e8008800b004c000c01b0002009c00c800b1ec20084004859f002a001200dcfd70046006c00f400d8046003404e400180020034038402f8eda0002011c00d006100760a58000801300340044015825e0794019400d800200d40108023002e007400980971aea009401c801107fe12240288375001a009c28e8019005a379c1ef87171ae21d4c35e80150282312c5b281d10ad200a200ec011006a008424483ff003a003401381d3005e006200ec0011aea0094005800d004e0dd4669801c8047000401a8021001a3ac400b8489004e00a428d8061003e198c2c48758801b007c000800d001e005c0148d75004a006c011805f0001003600080350042005c244800f0052161400f86630a4200dc0068010806f000400b800f005235d4012870b003d00d60008d75004a052c7428017003e00445b2870b005100ce165851d15061214360400d80c21d62001c00d00030004001401d8df6011a000c0010031001e1e28fef0bdd00060008017003a001c00b847f003a002c1b9801f0b1e10242908e6100b500ae7858010800f001c67e80250792007c011c70b0021000600e80270b0e) (ReplayFast.packedGroup 1 0xc00380050001001e000800f0052004c015400180020032002c00b001e00a400c8017000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25400 : (runProg 6 (evenMask 217) (s25400,get4 s25400 0) p25400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h52 h70 h72 h80 h82 h85 h103 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4204,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1162 21),Z5136,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1970 37),(R (R (R Z6995 u6 6) u70 70) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z193 u72 72),Z4518,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1372 27),Z5751,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2281 37),(R Z7740 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3277⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4716,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1515,(R (R Z6091 u6 6) u70 70),Z1515,Z1515⟩,(R u52 Z2659 52),Z3637⟩,⟨⟨(R u82 Z925 82),(R (R Z4843 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6848 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2857 u103 103),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1202,Z5188,Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7022 u6 6) u70 70) u110 110) u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z4558,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5863,Z1394,Z1394⟩,Z2395,Z3357⟩,⟨⟨Z666,(R (R Z4755 u8 8) u72 72),Z666,Z666⟩,⟨Z1541,Z6454,Z1541,Z1541⟩,(R u37 (R u21 Z2716 21) 37),Z3694⟩,⟨⟨(R u91 Z967 91),(R (R Z4865 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,(R (R Z6891 u6 6) u70 70),Z1786,Z1786⟩,Z2873,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4380,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1232,Z5403,Z1232,Z1232⟩,⟨Z2163,(R Z7144 u128 128),Z2163,Z2163⟩,Z3166⟩,⟨⟨Z507,Z4600,Z507,Z507⟩,⟨(R u91 Z1428 91),(R (R Z6030 u6 6) u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2555 52),Z3449⟩,⟨⟨Z724,(R (R Z4785 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1572 27),(R (R Z6626 u104 104) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2786,Z3763⟩,⟨⟨(R u82 Z1026 82),(R (R Z4899 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u52 Z1830 52),(R (R Z6914 u6 6) u70 70),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2932 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5470,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 (R u108 Z2255 108) 112),Z7343,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,Z3211⟩,⟨⟨(R u91 Z558 91),Z4676,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R (R Z6061 u6 6) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2639,Z3572⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R Z4809 u8 8) u72 72),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R Z1629 u16 16),Z6748,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2804,Z3841⟩,⟨⟨(R u21 Z1097 21),Z5085,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1890 101),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2948 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4220,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z5144,Z1182,Z1182⟩,⟨(R u37 Z1974 37),(R (R (R Z7000 u6 6) u70 70) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4534,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z5776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R (R Z7771 u104 104) u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3288 u48 48)⟩,⟨⟨Z621,Z4724,Z621,Z621⟩,⟨Z1519,(R (R Z6095 u6 6) u70 70),Z1519,Z1519⟩,(R u52 Z2663 52),Z3645⟩,⟨⟨(R u82 Z929 82),(R (R Z4849 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1734 u38 38),(R (R Z6857 u104 104) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2861,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1208,Z5204,Z1208,Z1208⟩,⟨Z2126,(R (R (R Z7028 u6 6) u70 70) u111 111),Z2126,Z2126⟩,(R u121 Z3132 121)⟩,⟨⟨Z463,Z4574,Z463,Z463⟩,⟨(R u27 Z1398 27),Z5871,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2406 u48 48),Z3385⟩,⟨⟨Z671,(R (R Z4759 u8 8) u72 72),Z671,Z671⟩,⟨Z1547,(R Z6474 u111 111),Z1547,Z1547⟩,(R u101 Z2732 101),Z3716⟩,⟨⟨(R u91 Z977 91),(R (R Z4874 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,(R (R (R Z6896 u6 6) u70 70) u111 111),Z1811,Z1811⟩,(R u52 Z2877 52),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4406,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1240,Z5409,Z1240,Z1240⟩,⟨Z2188,(R Z7182 u110 110),Z2188,Z2188⟩,Z3174⟩,⟨⟨Z511,Z4608,Z511,Z511⟩,⟨Z1447,(R (R Z6035 u6 6) u70 70),Z1447,Z1447⟩,(R u82 Z2577 82),Z3517⟩,⟨⟨(R u80 Z751 80),(R (R Z4793 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1586 91),(R (R Z6715 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2792,Z3811⟩,⟨⟨(R u21 Z1043 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u108 Z1846 108),(R (R Z6921 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2936 121),Z4070⟩⟩,⟨⟨⟨Z161,Z4462,Z161,Z161⟩,⟨Z1307,Z5599,Z1307,Z1307⟩,⟨(R u112 (R u108 Z2261 108) 112),(R Z7644 u104 104),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,Z3252⟩,⟨⟨Z579,Z4684,Z579,Z579⟩,⟨Z1503,(R (R Z6066 u6 6) u70 70),Z1503,Z1503⟩,(R Z2645 u116 116),Z3589⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4814 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u80 Z1644 80),(R Z6759 u111 111),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2829,Z3861⟩,⟨⟨(R u82 Z1132 82),Z5093,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1898 101),(R (R Z6980 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2952 57),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1194,Z5161,Z1194,Z1194⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R Z7006 u6 6) u70 70),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4542,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1384 91),Z5783,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R Z7788 u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3327⟩,⟨⟨(R Z644 u5 5),Z4732,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1532,Z6122,Z1532,Z1532⟩,(R u52 Z2667 52),Z3665⟩,⟨⟨(R u82 Z933 82),(R (R Z4854 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1752,(R (R Z6873 u110 110) u128 128),Z1752,Z1752⟩,(R u52 Z2865 52),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,Z5348,Z1216,Z1216⟩,⟨(R Z2140 u44 44),(R (R (R Z7035 u6 6) u70 70) u128 128),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z475,Z4580,Z475,Z475⟩,⟨(R u27 Z1402 27),(R (R Z5954 u6 6) u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2525 121),Z3417⟩,⟨⟨Z690,(R (R Z4765 u8 8) u72 72),Z690,Z690⟩,⟨Z1552,Z6564,Z1552,Z1552⟩,Z2753,Z3742⟩,⟨⟨Z985,(R (R Z4889 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1817 u103 103),(R (R Z6901 u6 6) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4416,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1249,Z5432,Z1249,Z1249⟩,⟨(R u108 Z2205 108),(R Z7251 u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3193⟩,⟨⟨(R u27 Z531 27),Z4618,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R (R Z6053 u6 6) u70 70),Z1470,Z1470⟩,(R u82 Z2587 82),Z3545⟩,⟨⟨(R u80 Z758 80),(R (R Z4797 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),(R (R Z6722 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2796,Z3817⟩,⟨⟨(R u21 Z1053 21),Z4980,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z6926 u6 6) u70 70) u110 110),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2940 121),Z4088⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4472,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z1344 82),Z5667,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2265 108),Z7657,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u80 Z592 80),Z4696,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1507,(R (R (R Z6077 u6 6) u70 70) u110 110),Z1507,Z1507⟩,(R u52 Z2651 52),Z3614⟩,⟨⟨(R u82 Z914 82),(R (R Z4822 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1659,Z6776,Z1659,Z1659⟩,Z2837,Z3875⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5115,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1903 101),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2973 121),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4272,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1198 u85 85),Z5180,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7011 u6 6) u70 70) u104 104) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u52 Z3070 52)⟩,⟨⟨(R u65 Z434 65),Z4550,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1389 91),Z5829,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z7810 u104 104) u111 111),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3341⟩,⟨⟨Z656,(R (R Z4749 u8 8) u72 72),Z656,Z656⟩,⟨Z1537,(R Z6209 u110 110),Z1537,Z1537⟩,Z2700,Z3689⟩,⟨⟨(R u27 Z941 27),(R (R Z4858 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1762,(R (R Z6884 u6 6) u70 70),Z1762,Z1762⟩,Z2869,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4354,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1225 u8 8),Z5377,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2152,(R Z7110 u104 104),Z2152,Z2152⟩,Z3155⟩,⟨⟨Z491,Z4586,Z491,Z491⟩,⟨(R u91 Z1423 91),Z5990,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2542 52),Z3441⟩,⟨⟨(R u80 Z700 80),(R (R Z4780 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1559 27),(R (R Z6606 u104 104) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2777 u38 38),Z3750⟩,⟨⟨(R u52 Z1009 52),(R (R Z4893 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1822,(R (R Z6908 u6 6) u70 70),Z1822,Z1822⟩,(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1253 u72 72),Z5445,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2251 108),(R (R Z7267 u104 104) u111 111),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u91 Z550 91),Z4638,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),(R (R Z6057 u6 6) u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u52 Z2600 52),Z3563⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R (R Z4801 u8 8) u72 72),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1606,(R (R Z6728 u6 6) u70 70),Z1606,Z1606⟩,Z2800,Z3823⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5078,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1882 37),(R (R (R Z6931 u6 6) u70 70) u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2944 121),Z4110⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4502,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u82 Z1350 82),Z5747,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2269 108),Z7688,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3269⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4708,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1511,(R (R (R Z6082 u6 6) u70 70) u111 111),Z1511,Z1511⟩,(R u52 Z2655 52),Z3620⟩,⟨⟨(R u82 Z921 82),(R (R Z4834 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6829,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2850,Z3891⟩,⟨⟨(R u21 Z1151 21),Z5125,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),(R (R Z6990 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121),Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4212,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1164 21),Z5138,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1971 37),(R (R (R Z6996 u6 6) u70 70) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4520,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),Z5752,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),(R Z7745 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3279⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4719,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1516,(R (R Z6092 u6 6) u70 70),Z1516,Z1516⟩,(R u52 Z2660 52),Z3639⟩,⟨⟨(R u82 Z926 82),(R (R Z4845 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1712,(R Z6850 u110 110),Z1712,Z1712⟩,(R Z2858 u103 103),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z5189,Z1203,Z1203⟩,⟨Z2112,(R (R (R Z7024 u6 6) u70 70) u110 110),Z2112,Z2112⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z450 65),Z4560,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5865,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2401,Z3359⟩,⟨⟨Z668,(R (R Z4756 u8 8) u72 72),Z668,Z668⟩,⟨Z1542,Z6456,Z1542,Z1542⟩,(R u37 (R u21 Z2719 21) 37),Z3696⟩,⟨⟨(R u91 Z970 91),(R (R Z4866 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,(R (R Z6892 u6 6) u70 70),Z1787,Z1787⟩,Z2874,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1234,Z5404,Z1234,Z1234⟩,⟨(R Z2168 u110 110),(R Z7164 u111 111),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3171⟩,⟨⟨Z508,Z4602,Z508,Z508⟩,⟨(R u91 Z1429 91),(R (R Z6032 u6 6) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2566 u18 18),Z3456⟩,⟨⟨Z735,(R (R Z4787 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1580 91),(R (R Z6628 u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2788,Z3783⟩,⟨⟨(R u82 Z1027 82),(R (R Z4900 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1831,(R (R Z6915 u6 6) u70 70),Z1831,Z1831⟩,(R u121 Z2933 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4456,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5472,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u108 Z2256 108) 112),Z7351,(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,Z3219⟩,⟨⟨Z560,Z4678,Z560,Z560⟩,⟨Z1500,(R (R Z6062 u6 6) u70 70),Z1500,Z1500⟩,(R Z2641 u116 116),Z3574⟩,⟨⟨(R u112 (R u80 Z822 80) 112),(R (R Z4810 u8 8) u72 72),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u80 Z1635 80),Z6754,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2805,Z3854⟩,⟨⟨(R u21 Z1099 21),Z5089,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1891 101),(R (R (R Z6976 u6 6) u70 70) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2949 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4232,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1183,Z5151,Z1183,Z1183⟩,⟨(R (R Z2032 u38 38) u48 48),(R (R (R Z7001 u6 6) u70 70) u104 104),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4536,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),Z5778,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2294 37),(R Z7773 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3290 u48 48)⟩,⟨⟨(R Z640 u5 5),Z4726,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1520,(R (R Z6096 u6 6) u70 70),Z1520,Z1520⟩,(R u52 Z2664 52),Z3649⟩,⟨⟨(R u82 Z930 82),(R (R Z4850 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1735 u38 38),(R (R Z6858 u104 104) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2862,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4304,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,Z5303,Z1210,Z1210⟩,⟨Z2134,(R (R (R Z7029 u6 6) u70 70) u111 111),Z2134,Z2134⟩,(R u121 Z3136 121)⟩,⟨⟨Z466,Z4575,Z466,Z466⟩,⟨(R u27 Z1399 27),Z5872,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2407 u48 48),Z3386⟩,⟨⟨Z677,(R (R Z4762 u8 8) u72 72),Z677,Z677⟩,⟨Z1548,Z6536,Z1548,Z1548⟩,(R u101 Z2734 101),Z3718⟩,⟨⟨(R u91 Z979 91),(R (R Z4877 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1812 u103 103),(R (R Z6898 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u52 Z2878 52),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4408,Z88,Z88⟩,⟨Z1242,Z5412,Z1242,Z1242⟩,⟨(R Z2193 u44 44),Z7186,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3175⟩,⟨⟨Z512,Z4610,Z512,Z512⟩,⟨(R u21 Z1455 21),(R (R Z6036 u6 6) u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2584,Z3519⟩,⟨⟨(R u80 Z752 80),(R (R Z4794 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1590 91),(R (R Z6719 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2793,Z3813⟩,⟨⟨(R u21 Z1044 21),Z4906,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1848,(R (R Z6922 u6 6) u70 70),Z1848,Z1848⟩,(R u121 Z2937 121),Z4072⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4464,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1329 u18 18),Z5606,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R Z7647 u111 111),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4688,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1504,(R (R Z6068 u6 6) u70 70),Z1504,Z1504⟩,(R u52 Z2648 52),Z3593⟩,⟨⟨(R u82 Z910 82),(R (R Z4815 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u80 Z1646 80),Z6761,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2830,Z3863⟩,⟨⟨(R u82 Z1134 82),Z5098,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1899 101),(R (R (R Z6981 u6 6) u70 70) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2953 57),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4250,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1195 u85 85),Z5163,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R Z7007 u6 6) u70 70),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z352 u103 103),Z4544,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1385 91),Z5784,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z7789 u111 111),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3331⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨Z1533,(R Z6138 u104 104),Z1533,Z1533⟩,(R u52 Z2670 52),Z3666⟩,⟨⟨(R u82 Z934 82),(R (R Z4855 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1759,(R Z6875 u111 111),Z1759,Z1759⟩,(R u52 Z2866 52),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4312,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1219,Z5359,Z1219,Z1219⟩,⟨(R Z2141 u44 44),(R (R (R Z7036 u6 6) u70 70) u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z478,Z4582,Z478,Z478⟩,⟨(R u27 Z1404 27),(R (R Z5955 u6 6) u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2529 121),Z3432⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R Z4766 u8 8) u72 72),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1553,(R Z6568 u128 128),Z1553,Z1553⟩,Z2771,Z3743⟩,⟨⟨Z989,(R (R Z4890 u8 8) u72 72),Z989,Z989⟩,⟨Z1818,(R (R Z6905 u6 6) u70 70),Z1818,Z1818⟩,(R (R Z2907 u116 116) u128 128),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4428,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1250 u72 72),Z5441,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2211,(R Z7256 u128 128),Z2211,Z2211⟩,Z3202⟩,⟨⟨(R u91 Z541 91),Z4620,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R (R Z6054 u6 6) u70 70),Z1476,Z1476⟩,(R Z2588 u116 116),Z3546⟩,⟨⟨(R Z776 u111 111),(R (R Z4798 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1597 91),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3820⟩,⟨⟨(R u21 Z1055 21),Z5003,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1878 37),(R (R (R Z6927 u6 6) u70 70) u111 111),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2941 121),Z4090⟩⟩,⟨⟨⟨Z177,Z4478,Z177,Z177⟩,⟨Z1345,Z5668,Z1345,Z1345⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R Z7661 u104 104) u110 110),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3265⟩,⟨⟨(R u80 Z596 80),Z4698,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1508,(R (R (R Z6078 u6 6) u70 70) u110 110),Z1508,Z1508⟩,(R u52 Z2652 52),Z3615⟩,⟨⟨(R u82 Z916 82),(R (R Z4826 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6777,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2839,Z3879⟩,⟨⟨Z1148,Z5116,Z1148,Z1148⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R (R Z6986 u6 6) u70 70) u110 110),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2974 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4276,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1199,Z5183,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u65 Z437 65),Z4552,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z5853,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z7817 u104 104) u128 128),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3351⟩,⟨⟨Z657,(R (R Z4752 u8 8) u72 72),Z657,Z657⟩,⟨Z1538,(R Z6211 u110 110),Z1538,Z1538⟩,(R u37 Z2703 37),Z3690⟩,⟨⟨(R u27 Z945 27),(R (R Z4862 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1763,(R (R Z6885 u6 6) u70 70),Z1763,Z1763⟩,(R u52 Z2870 52),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1226 u8 8),Z5378,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2157 108),Z7135,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158⟩,⟨⟨Z497,Z4588,Z497,Z497⟩,⟨(R u91 Z1424 91),Z5996,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2544 52),Z3443⟩,⟨⟨Z703,(R (R Z4781 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1560 27),(R (R Z6610 u104 104) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2779 u38 38),Z3754⟩,⟨⟨(R Z1010 u18 18),(R (R Z4894 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u52 Z1824 52),(R (R (R Z6909 u6 6) u70 70) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2929 57),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4438,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨(R u108 Z2252 108),(R (R Z7278 u110 110) u111 111),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u91 Z554 91),Z4640,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),(R (R Z6058 u6 6) u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u52 Z2604 52),Z3564⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z4802 u8 8) u72 72),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1619,(R (R Z6729 u6 6) u70 70),Z1619,Z1619⟩,Z2801,Z3824⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5082,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1883 37),(R (R Z6971 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2945 121),Z4112⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4504,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u82 Z1351 82),Z5748,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2273 108),Z7695,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3271⟩,⟨⟨(R u108 Z606 108),Z4712,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1512,(R (R (R Z6084 u6 6) u70 70) u111 111),Z1512,Z1512⟩,(R u52 Z2656 52),Z3632⟩,⟨⟨(R u82 Z922 82),(R (R Z4836 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6839,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2853 u103 103),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u21 Z1152 21),Z5127,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),(R (R (R Z6991 u6 6) u70 70) u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121),Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4214,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1180,Z5139,Z1180,Z1180⟩,⟨(R u37 Z1972 37),(R (R Z6998 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2998⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4530,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),Z5774,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R (R Z7747 u104 104) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3282⟩,⟨⟨(R u108 Z611 108),Z4720,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1517,(R (R Z6093 u6 6) u70 70),Z1517,Z1517⟩,(R u52 Z2661 52),Z3641⟩,⟨⟨(R u82 Z927 82),(R (R Z4846 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1726,(R Z6851 u111 111),Z1726,Z1726⟩,Z2859,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1205,Z5190,Z1205,Z1205⟩,⟨Z2117,(R (R (R Z7025 u6 6) u70 70) u110 110),Z2117,Z2117⟩,(R u57 Z3112 57)⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨(R u27 Z1396 27),Z5869,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2403 u48 48),Z3382⟩,⟨⟨Z669,(R (R Z4757 u8 8) u72 72),Z669,Z669⟩,⟨Z1545,Z6458,Z1545,Z1545⟩,(R u37 (R u21 Z2720 21) 37),Z3708⟩,⟨⟨(R u91 Z971 91),(R (R Z4867 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R (R (R Z6893 u6 6) u70 70) u104 104),Z1788,Z1788⟩,Z2875,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4386,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1236,Z5405,Z1236,Z1236⟩,⟨Z2170,Z7177,Z2170,Z2170⟩,Z3172⟩,⟨⟨Z509,Z4604,Z509,Z509⟩,⟨(R u91 Z1430 91),(R (R Z6033 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2573,Z3463⟩,⟨⟨Z739,(R (R Z4788 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1584 91),(R (R Z6713 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2790,Z3799⟩,⟨⟨(R u82 Z1029 82),(R (R Z4901 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u52 Z1834 52),(R (R (R Z6916 u6 6) u70 70) u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2934 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4458,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5587,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z7376 u104 104) u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3231⟩,⟨⟨Z565,Z4680,Z565,Z565⟩,⟨Z1501,(R (R Z6063 u6 6) u70 70),Z1501,Z1501⟩,(R Z2642 u116 116),Z3575⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4811 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z6755,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2806,Z3859⟩,⟨⟨(R u21 Z1104 21),Z5090,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1892 101),(R (R (R Z6977 u6 6) u70 70) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2950 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4240,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1184,Z5153,Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z7003 u6 6) u70 70) u110 110),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4538,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1382 91),Z5779,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2296 37),(R Z7774 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3317⟩,⟨⟨(R Z642 u5 5),Z4728,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R (R (R Z6098 u6 6) u70 70) u128 128),Z1527,Z1527⟩,(R u52 Z2665 52),Z3661⟩,⟨⟨(R u82 Z931 82),(R (R Z4851 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1749,(R (R Z6862 u104 104) u128 128),Z1749,Z1749⟩,Z2863,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,Z5323,Z1212,Z1212⟩,⟨Z2135,(R (R (R (R Z7030 u6 6) u70 70) u111 111) u128 128),Z2135,Z2135⟩,(R u121 Z3137 121)⟩,⟨⟨Z471,Z4576,Z471,Z471⟩,⟨(R u27 Z1400 27),Z5907,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2490 57),Z3388⟩,⟨⟨Z678,(R (R Z4763 u8 8) u72 72),Z678,Z678⟩,⟨Z1550,(R Z6538 u104 104),Z1550,Z1550⟩,(R u101 Z2738 101),Z3719⟩,⟨⟨(R u91 Z980 91),(R (R Z4879 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1813 u103 103),(R (R Z6899 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2879,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4410,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1245,Z5414,Z1245,Z1245⟩,⟨(R Z2194 u44 44),Z7228,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3178⟩,⟨⟨(R u27 Z518 27),Z4612,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1461 21),(R (R Z6038 u6 6) u70 70),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u82 Z2585 82),Z3524⟩,⟨⟨(R u80 Z753 80),(R (R Z4795 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),(R (R Z6720 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2794,Z3814⟩,⟨⟨(R u21 Z1046 21),Z4910,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z1853 108),(R (R Z6923 u6 6) u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2938 121),Z4080⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4466,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1330,Z5613,Z1330,Z1330⟩,⟨(R u108 Z2263 108),Z7649,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z589 u44 44),Z4690,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1505,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1505,Z1505⟩,(R u52 Z2649 52),Z3595⟩,⟨⟨(R u82 Z911 82),(R (R Z4816 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u80 Z1649 80),Z6762,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2831,Z3866⟩,⟨⟨Z1136,Z5100,Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R (R Z6982 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4256,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1196 u85 85),Z5178,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2064,(R (R (R Z7008 u6 6) u70 70) u128 128),Z2064,Z2064⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨(R u91 Z1387 91),Z5785,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R Z7790 u111 111) u128 128),Z2348,Z2348⟩,Z3337⟩,⟨⟨Z650,(R (R Z4740 u8 8) u72 72),Z650,Z650⟩,⟨Z1535,(R Z6168 u128 128),Z1535,Z1535⟩,(R u52 Z2672 52),Z3668⟩,⟨⟨(R u82 Z935 82),(R (R Z4856 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1760,(R Z6876 u111 111),Z1760,Z1760⟩,Z2867,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4348,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1222 u8 8),Z5369,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2145 108),(R Z7047 u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z484,Z4583,Z484,Z484⟩,⟨(R u91 Z1421 91),(R (R Z5956 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2537,Z3433⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R Z4767 u8 8) u72 72),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u27 Z1554 27),(R Z6570 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2774 u38 38),Z3746⟩,⟨⟨(R u52 Z999 52),(R (R Z4891 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1819,(R (R Z6906 u6 6) u70 70),Z1819,Z1819⟩,(R (R Z2908 u104 104) u116 116),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1251 u72 72),Z5443,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2222 u111 111),(R Z7259 u110 110),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u91 Z544 91),Z4628,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R (R Z6055 u6 6) u70 70),Z1483,Z1483⟩,Z2594,Z3547⟩,⟨⟨(R u80 Z806 80),(R (R Z4799 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1598 91),(R (R (R Z6725 u6 6) u70 70) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2798,Z3821⟩,⟨⟨(R u21 Z1057 21),Z5017,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1879 37),(R (R Z6929 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2942 121),Z4100⟩⟩,⟨⟨⟨Z187,Z4498,Z187,Z187⟩,⟨(R u82 Z1347 82),Z5713,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u112 (R u108 Z2267 108) 112),(R Z7665 u104 104),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,Z3266⟩,⟨⟨(R u80 Z602 80),Z4700,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1509,(R (R (R Z6079 u6 6) u70 70) u110 110),Z1509,Z1509⟩,(R u52 Z2653 52),Z3616⟩,⟨⟨(R u82 Z918 82),(R (R Z4827 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6819,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2841,Z3881⟩,⟨⟨(R u21 Z1149 21),Z5123,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1937 101),(R (R (R Z6987 u6 6) u70 70) u111 111),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1200 u85 85),Z5184,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u65 Z441 65),Z4554,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),Z5854,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),(R Z7846 u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3352⟩,⟨⟨Z660,(R (R Z4753 u8 8) u72 72),Z660,Z660⟩,⟨Z1539,Z6246,Z1539,Z1539⟩,(R u37 (R u21 Z2710 21) 37),Z3691⟩,⟨⟨(R u27 Z954 27),(R (R Z4863 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,(R (R Z6889 u6 6) u70 70),Z1765,Z1765⟩,(R u52 Z2871 52),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4360,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1227 u8 8),Z5379,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2158 108),(R Z7137 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3160⟩,⟨⟨Z504,Z4590,Z504,Z504⟩,⟨(R u91 Z1425 91),(R Z5998 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2552 52),Z3446⟩,⟨⟨(R u80 Z709 80),(R (R Z4782 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1565 27),(R Z6618 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2780,Z3756⟩,⟨⟨(R u82 Z1016 82),(R (R Z4895 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1825,(R (R (R Z6911 u6 6) u70 70) u110 110),Z1825,Z1825⟩,(R u121 Z2930 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4446,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5454,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R Z7285 u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u91 Z555 91),Z4644,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,(R (R Z6059 u6 6) u70 70),Z1496,Z1496⟩,Z2632,Z3569⟩,⟨⟨(R u80 Z815 80),(R (R Z4803 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1621,(R (R (R Z6730 u6 6) u70 70) u128 128),Z1621,Z1621⟩,Z2802,Z3835⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5083,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6972 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2946,Z4114⟩⟩,⟨⟨⟨Z191,Z4514,Z191,Z191⟩,⟨(R u82 Z1353 82),Z5749,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2276,(R Z7733 u104 104),Z2276,Z2276⟩,Z3273⟩,⟨⟨(R u108 Z607 108),Z4714,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1513,(R (R Z6089 u6 6) u70 70),Z1513,Z1513⟩,(R u52 Z2657 52),Z3633⟩,⟨⟨(R u82 Z923 82),(R (R Z4838 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6840 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2855 u103 103),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1158,Z5129,Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R (R Z6992 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121),Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4216,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R u37 Z1973 37),(R (R Z6999 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R u91 Z1379 91),Z5775,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),(R Z7760 u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3285 u48 48)⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨Z1518,(R (R Z6094 u6 6) u70 70),Z1518,Z1518⟩,(R u52 Z2662 52),Z3642⟩,⟨⟨(R u82 Z928 82),(R (R Z4847 u8 8) u72 72),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R Z1733 u38 38),(R Z6855 u128 128),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u52 Z2860 52),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4298,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,Z5192,Z1206,Z1206⟩,⟨Z2122,(R (R (R (R Z7026 u6 6) u70 70) u110 110) u128 128),Z2122,Z2122⟩,(R u57 Z3118 57)⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨(R u27 Z1397 27),Z5870,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2404 u48 48),Z3384⟩,⟨⟨Z670,(R (R Z4758 u8 8) u72 72),Z670,Z670⟩,⟨Z1546,(R Z6462 u104 104),Z1546,Z1546⟩,(R u101 Z2729 101),Z3713⟩,⟨⟨(R u91 Z973 91),(R (R Z4872 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1801,(R (R (R Z6895 u6 6) u70 70) u110 110),Z1801,Z1801⟩,(R u52 Z2876 52),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1238,Z5408,Z1238,Z1238⟩,⟨Z2181,(R Z7180 u104 104),Z2181,Z2181⟩,Z3173⟩,⟨⟨Z510,Z4606,Z510,Z510⟩,⟨Z1446,(R (R Z6034 u6 6) u70 70),Z1446,Z1446⟩,(R u82 Z2574 82),Z3514⟩,⟨⟨(R Z747 u16 16),(R (R Z4789 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1585 91),(R (R Z6714 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2791,Z3810⟩,⟨⟨(R Z1040 u116 116),(R (R Z4902 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),(R (R Z6920 u6 6) u70 70),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2935 121),Z4052⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5596,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R u108 Z2260 108) 112),Z7643,(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,Z3233⟩,⟨⟨Z567,Z4682,Z567,Z567⟩,⟨Z1502,(R (R Z6064 u6 6) u70 70),Z1502,Z1502⟩,(R Z2644 u116 116),Z3579⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4812 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1643,(R Z6756 u104 104),Z1643,Z1643⟩,Z2827,Z3860⟩,⟨⟨Z1110,Z5091,Z1110,Z1110⟩,⟨(R u101 Z1893 101),(R (R Z6979 u6 6) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2951 57),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4242,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,Z5154,Z1193,Z1193⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z7004 u6 6) u70 70) u111 111),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4540,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R (R Z7775 u104 104) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3326⟩,⟨⟨(R Z643 u5 5),Z4730,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1530,(R (R (R Z6100 u6 6) u70 70) u128 128),Z1530,Z1530⟩,(R u52 Z2666 52),Z3663⟩,⟨⟨(R u82 Z932 82),(R (R Z4853 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1751,(R Z6872 u110 110),Z1751,Z1751⟩,(R u52 Z2864 52),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1214,Z5336,Z1214,Z1214⟩,⟨Z2137,(R (R Z7034 u6 6) u70 70),Z2137,Z2137⟩,(R u121 Z3138 121)⟩,⟨⟨Z472,Z4578,Z472,Z472⟩,⟨(R u27 Z1401 27),(R (R Z5953 u6 6) u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2516 121),Z3390⟩,⟨⟨Z681,(R (R Z4764 u8 8) u72 72),Z681,Z681⟩,⟨Z1551,Z6558,Z1551,Z1551⟩,(R u101 Z2740 101),Z3724⟩,⟨⟨(R u91 Z982 91),(R (R Z4880 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1814 u103 103),(R (R (R Z6900 u6 6) u70 70) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2889,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4412,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1248 u72 72),Z5431,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2198 108),(R Z7230 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3180⟩,⟨⟨(R u27 Z522 27),Z4616,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1467 21),(R (R Z6040 u6 6) u70 70),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u82 Z2586 82),Z3525⟩,⟨⟨(R u80 Z755 80),(R (R Z4796 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),(R (R Z6721 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2795,Z3816⟩,⟨⟨(R u21 Z1051 21),Z4917,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1859 108),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2939 121),Z4084⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4468,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1331 u18 18),Z5661,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2264 108),Z7650,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4692,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1506,(R (R (R Z6072 u6 6) u70 70) u104 104),Z1506,Z1506⟩,(R u52 Z2650 52),Z3613⟩,⟨⟨(R u82 Z913 82),(R (R Z4821 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1654 u128 128),(R Z6774 u111 111),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2834,Z3868⟩,⟨⟨(R u82 Z1139 82),Z5111,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1902 101),(R (R Z6983 u6 6) u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2956 57),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1197 u85 85),Z5179,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7010 u6 6) u70 70) u104 104) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3052⟩,⟨⟨(R u1 Z411 1),Z4548,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1388 91),Z5803,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7809 u104 104) u111 111),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3339⟩,⟨⟨Z654,(R (R Z4747 u8 8) u72 72),Z654,Z654⟩,⟨Z1536,(R Z6202 u104 104),Z1536,Z1536⟩,(R u52 Z2673 52),Z3670⟩,⟨⟨Z936,(R (R Z4857 u8 8) u72 72),Z936,Z936⟩,⟨Z1761,(R (R Z6877 u111 111) u128 128),Z1761,Z1761⟩,Z2868,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z4352,Z35,Z35⟩,⟨(R Z1224 u8 8),Z5376,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2147 108),Z7108,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z488,Z4584,Z488,Z488⟩,⟨(R u91 Z1422 91),Z5962,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2541,Z3437⟩,⟨⟨(R u80 Z698 80),(R (R Z4778 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1558 27),(R Z6572 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2776 u38 38),Z3747⟩,⟨⟨(R u52 Z1008 52),(R (R Z4892 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1821 52),(R (R Z6907 u6 6) u70 70),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4432,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1252 u72 72),Z5444,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R Z7266 u104 104) u110 110),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u91 Z546 91),Z4636,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1489,(R (R Z6056 u6 6) u70 70),Z1489,Z1489⟩,(R u52 Z2597 52),Z3550⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R (R Z4800 u8 8) u72 72),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1603,(R (R (R Z6726 u6 6) u70 70) u111 111),Z1603,Z1603⟩,Z2799,Z3822⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5073,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R Z6930 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2943 121),Z4108⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4500,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1348 82),Z5739,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 (R u108 Z2268 108) 112),Z7685,(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,Z3268⟩,⟨⟨(R u80 Z603 80),Z4704,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1510,(R (R (R Z6080 u6 6) u70 70) u110 110),Z1510,Z1510⟩,(R u52 Z2654 52),Z3619⟩,⟨⟨(R u82 Z920 82),(R (R Z4828 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2845,Z3882⟩,⟨⟨(R u21 Z1150 21),Z5124,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1959 37),(R (R Z6989 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2976 121),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z5187,Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4556,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z5857,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2394,Z3353⟩,⟨⟨Z665,(R (R Z4754 u8 8) u72 72),Z665,Z665⟩,⟨Z1540,(R Z6262 u104 104),Z1540,Z1540⟩,(R u37 Z2714 37),Z3692⟩,⟨⟨(R u91 Z964 91),(R (R Z4864 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,(R (R Z6890 u6 6) u70 70),Z1773,Z1773⟩,(R u52 Z2872 52),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4368,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1228,Z5386,Z1228,Z1228⟩,⟨(R u108 Z2159 108),(R Z7139 u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3162⟩,⟨⟨Z506,Z4592,Z506,Z506⟩,⟨(R u91 Z1427 91),(R Z6028 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2553 52),Z3447⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4784 u8 8) u72 72),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u27 Z1570 27),(R Z6622 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2784,Z3757⟩,⟨⟨(R u82 Z1018 82),(R (R Z4898 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u52 Z1828 52),(R (R (R Z6912 u6 6) u70 70) u111 111),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2931 121),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4448,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5462,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 (R u108 Z2254 108) 112),Z7333,(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4674,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),(R (R Z6060 u6 6) u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2633,Z3570⟩,⟨⟨(R u112 (R u80 Z816 80) 112),(R (R Z4807 u8 8) u72 72),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R Z1627 u16 16),Z6731,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2803,Z3840⟩,⟨⟨Z1095,Z5084,Z1095,Z1095⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6973 u6 6) u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2947 57),Z4116⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4516,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1356,Z5750,Z1356,Z1356⟩,⟨(R u37 Z2278 37),Z7738,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3275⟩,⟨⟨(R u80 Z608 80),Z4715,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1514,(R (R Z6090 u6 6) u70 70),Z1514,Z1514⟩,(R u52 Z2658 52),Z3635⟩,⟨⟨(R u82 Z924 82),(R (R Z4839 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6847 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2856 u103 103),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u21 Z1160 21),Z5134,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2980 121),Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25400 ok25400)
