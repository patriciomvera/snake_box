import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s36693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 1044933530847346724) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835915977) (lf 1044949469739221006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 7084360466799689891884) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035941177416278150) (lf 630578715562180616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17248952553) (lf 8707601881097975398432) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 963862688898400296) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688749) (lf 1080989268317175908) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151175) (lf 9445624753240890982408) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 8707755012281399296048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638235) (lf 900806797093486616) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 16577036300) (lf 4362543157) (lf 4362543157)) (node (lf 140752589652128) (lf 108861046964236) (lf 140752589652128) (lf 140752589652128)) (lf 70926889525345))) (node (node (node (lf 89070240841860) (lf 3506479) (lf 89070240841860) (lf 89070240841860)) (node (lf 95119098552453) (lf 9150666010240467468316) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 1044931877552939056) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 8707583863400931000346) (lf 8255283307) (lf 8255283307))) (node (node (lf 774704907479523460) (lf 3285391) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12483674274) (lf 8855446056262632734764) (lf 12483674274) (lf 12483674274)) (node (lf 647179) (lf 792708304429236232) (lf 647179) (lf 647179)) (node (lf 111830139851395718072385586) (lf 8560181050895361425440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 204809) (lf 1135001673762045996) (lf 204809) (lf 204809)) (node (lf 106114751766673) (lf 8855464099248444571744) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956256280) (lf 738667307118739468) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 8707800054874742849596) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 954873082366558232) (lf 18144022421519) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 135805256138766) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604255219359170596) (lf 8707908114877520871436) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358772929))) (node (node (node (lf 1543577607) (lf 3244349) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 900818892795314216) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 990900781685899334) (lf 106115557105825) (lf 106115557105825)) (node (lf 131957302001836) (lf 7305757414586021543962) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 114910844559501) (lf 3441023) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992677) (lf 9150593965840568942644) (lf 12684992677) (lf 12684992677)) (node (lf 184725470322766) (lf 8707556831907562078216) (lf 184725470322766) (lf 184725470322766)) (node (lf 9224480056518695862450) (lf 7305703376888051138596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 1135012668878323776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 693629117391912968) (lf 1466531) (lf 1466531)) (node (lf 123709890978005) (lf 8559982881516640485388) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653533) (lf 127556637229126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10625612834976808796184) (lf 9298185917435860516888) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860085) (lf 16577151002) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 990879885126008846) (lf 16443547813) (lf 16443547813)) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 3211601) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112224777) (lf 7896161319033439420456) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369576581) (lf 1062963873282097232) (lf 15369576581) (lf 15369576581)) (node (lf 1974385) (lf 120956614574106) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 810733704497758236) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 9150593972437638709312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 90169080578056) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 8117504231320823922724) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4093878299) (lf 1135032460087623780) (lf 4093878299) (lf 4093878299)) (node (lf 93696104730989123072213014) (lf 98415686041612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510321745) (lf 90169349013516) (lf 6510321745) (lf 6510321745)) (node (lf 17249067199) (lf 129757136912476) (lf 17249067199) (lf 17249067199))) (node (node (lf 123705863905425) (lf 7084324429206577840156) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557187741) (lf 1062937480237834272) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 11811553294) (lf 66527500755045) (lf 66527500755045)) (lf 3260687)))) (node (node (node (node (lf 286727) (lf 3522851) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 9298023790048298139676) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 1112492473865175088) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 1044956066809085966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 8855247897879028072492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 6493884492663606050824) (lf 15638012103) (lf 15638012103)) (node (lf 17248952497) (lf 8117360113933724549152) (lf 17248952497) (lf 17248952497))) (node (node (lf 10671546515) (lf 1080956279210246184) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 1117024662405972080) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 8707800026287440527368) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933496) (lf 8707800048277673082928) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730843) (lf 6641602569237720039448) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825541145) (lf 1153019920293822476) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 8117504218126684389388) (lf 6913040483) (lf 6913040483)) (lf 70926621089857))) (node (node (node (lf 2483101701) (lf 3260721) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 7084324430306089467934) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 1112518862144634928) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722712109) (lf 7674584209669826576410) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 94568470126724) (lf 3391859) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416805) (lf 9150666019036560490540) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 990866690986328072) (lf 1794255) (lf 1794255)) (node (lf 2007251) (lf 8707800039481580060704) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929289) (lf 1080962876280012852) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 9298276029010826690656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 936825693675831308) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 127555966140476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357615255) (lf 1080973871933161496) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 806232304564568090) (lf 12685107355) (lf 12685107355)) (node (lf 128108474425509) (lf 846761396367736846) (lf 128108474425509) (lf 128108474425509)) (lf 141303956250817))) (node (node (node (lf 2617368583) (lf 3375425) (lf 2617368583) (lf 2617368583)) (node (lf 15503515811) (lf 7084387486198430908456) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 1112516664597741638) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114734823) (lf 8707709964190497603610) (lf 17114734823) (lf 17114734823))) (node (node (lf 114910844690577) (lf 711652313672171544) (lf 114910844690577) (lf 114910844690577)) (node (lf 15906349229) (lf 9298239976024551850036) (lf 15906349229) (lf 15906349229)) (node (lf 114912858284177) (lf 6936696422425988169736) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121131061) (lf 8560081973902582349860) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868947) (lf 126457260146790) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094107701) (lf 806241099449761800) (lf 4094107701) (lf 4094107701)) (node (lf 121510733455517) (lf 6936696424625011425292) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527037) (lf 9445777909713082318918) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357631633) (lf 8264852999531353325596) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 806234503990509600) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731273252903) (lf 1153009474127265806) (lf 57731273252903) (lf 57731273252903)) (lf 3260681))) (node (node (node (lf 92918464454791) (lf 3342673) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 8265105207707556298792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15302459524) (lf 14764925020) (lf 15302459524) (lf 15302459524)) (node (lf 70926084186193) (lf 127553684439066) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3557007385) (lf 1008892088102420508) (lf 3557007385) (lf 3557007385)) (node (lf 1360121175547961382) (lf 9298239982621621616704) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14698569875) (lf 8117360100739585015816) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 120957285662756) (lf 974935) (lf 974935))) (node (node (lf 51131384569883) (lf 1135039057157390448) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 806234502648332300) (lf 1515671) (lf 1515671)) (node (lf 53332555735073) (lf 7674638245168773726220) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841393) (lf 129757942218856) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8265006124671624773784) (lf 8855211860285916020764) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021037) (lf 1153019921635999776) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 990895278289027086) (lf 66527500754985) (lf 66527500754985)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3260709) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 8412724189696705167388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 1112497971423395888) (lf 12953575583) (lf 12953575583)) (node (lf 132506789159081) (lf 15838576654) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034107016) (lf 9298023798844391161900) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 8117197971152999383048) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057856689) (lf 7305757417884556427296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642887) (lf 837764098355052588) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 8265105231896812109908) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167513) (lf 8707854069482969071624) (lf 5839167513) (lf 5839167513)) (node (lf 8255266875) (lf 127555160834096) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 9150359763266782461976) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622745) (lf 98417296834574) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 9445669791436188024844) (lf 15504023779) (lf 15504023779)) (lf 116061638501487749844697152))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 9150666011339979096094) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 12617932860) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788193594314407980) (lf 9445471640749164757018) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33538124849165) (lf 8855274923874838855732) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 1152996279987585032) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 8707854082677108604960) (lf 2023635) (lf 2023635))) (node (node (lf 101165338640520) (lf 1008908580776837178) (lf 101165338640520) (lf 101165338640520)) (node (lf 8855301943827497287824) (lf 9298276037806919712880) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846119067) (lf 1062926485121253388) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 114362497499206) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 104464343359638) (lf 9150539907251877609496) (lf 104464343359638) (lf 104464343359638)) (node (lf 9224227824150620029082) (lf 1112492472388780058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081112293) (lf 10334978062) (lf 134706081112293) (lf 134706081112293)) (lf 9482770504547611443392))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 8265006128515753967656) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 1153057307581481030) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16174932143) (lf 8560181047596826542106) (lf 16174932143) (lf 16174932143))) (node (node (lf 936845490254913676) (lf 1008889889079164952) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 130304007577765) (lf 9150666026733141884986) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 87970057289736) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114389) (lf 103365099356196) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983818403986) (lf 1117009265485086804) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 936847137911209992) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 8560009903114404757516) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131196) (lf 8707854109065387671632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123705863954577) (lf 900812294920142876) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311917) (lf 1112492472791433248) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 936838887815544846) (lf 128108608643271) (lf 128108608643271)) (lf 3195149))) (node (node (node (lf 110512261111943) (lf 3195229) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289447) (lf 9150593959243499175976) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504854511682) (lf 15570722920) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084153393) (lf 9445777885523826507802) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10182981046451145162756) (lf 1008893187614048286) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1450159) (lf 9372081002112122585152) (lf 1450159) (lf 1450159)) (node (lf 6241820755) (lf 103363220307976) (lf 6241820755) (lf 6241820755)) (node (lf 2023639) (lf 140748495257636) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477261) (lf 1144052853481914492) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 846775145632071692) (lf 1466519) (lf 1466519)) (node (lf 8657838113) (lf 8707655913298387664908) (lf 8657838113) (lf 8657838113)) (lf 70927023808609)) (node (node (lf 1335331) (lf 7084360458003596869660) (lf 1335331) (lf 1335331)) (node (lf 139101174472877) (lf 792723702357032996) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642281) (lf 936857579513495566) (lf 66528037642281) (lf 66528037642281)) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 8855464061865049227292) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 11811577904) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 1153051255569743886) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102266259734690) (lf 1117002670294368300) (lf 102266259734690) (lf 102266259734690)) (node (lf 128107132035209) (lf 9445363544462503018504) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419314353) (lf 8707709967489032486944) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677910025) (lf 1008900884195442732) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783057) (lf 9150666041026793046100) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967253) (lf 140746616209416) (lf 8120967253) (lf 8120967253)) (node (lf 17114816731) (lf 8117459208518689669180) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282651873420) (lf 7822284261949826400280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711688377) (lf 135802974158862) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 9445723834631716569100) (lf 1876069) (lf 1876069)) (lf 141304359002305))) (node (node (node (lf 1155205) (lf 3522871) (lf 1155205) (lf 1155205)) (node (lf 8412526040113757855876) (lf 8264916056523206393896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 1112516663926652988) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057823917) (lf 8117360110635189665818) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 3219847) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686309) (lf 1080973873812209716) (lf 11879686309) (lf 11879686309)) (node (lf 1695943) (lf 7674539163777948139528) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 8707908125872637149216) (lf 2056371) (lf 2056371))) (node (node (lf 17044376608787) (lf 1008911879311720512) (lf 17044376608787) (lf 17044376608787)) (node (lf 417827) (lf 806221308240166920) (lf 417827) (lf 417827)) (node (lf 12839366271999406669852) (lf 7305604284502109274124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180221) (lf 120959567364166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53328528793625) (lf 8412724187497681911832) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 1112503467505221658) (lf 35738222026781) (lf 35738222026781)) (node (lf 134705812644005) (lf 738678302235164686) (lf 134705812644005) (lf 134705812644005)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1035937876733116456) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 13960110160) (lf 581699) (lf 581699)) (node (lf 139654084739246) (lf 114359544709146) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 221203) (lf 1134990678645768216) (lf 221203) (lf 221203)) (node (lf 103915460010125) (lf 1117002671636545600) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670224) (lf 6493992579054663139336) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980549813) (lf 8117459195324550135844) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236557) (lf 1080987065535823968) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675520925874) (lf 1112516660436992008) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135030266232520860) (lf 6936714439023520940044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 140751448047696) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 106113677893777) (lf 8855193845887406506012) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714830349899919687724) (lf 16577200160) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15503777959) (lf 846773490995822606) (lf 15503777959) (lf 15503777959)) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3342685) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 9298185926231953539112) (lf 128104984289445) (lf 128104984289445)) (node (lf 118210990497927) (lf 1062977067421630568) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177961) (lf 7305649331493499338784) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981059645553180676) (lf 810740301567524904) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564847) (lf 1117010368754810966) (lf 1564847) (lf 1564847)) (node (lf 14832804051) (lf 8117459179931387346952) (lf 14832804051) (lf 14832804051)) (node (lf 8121032761) (lf 7674737344151785357360) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241361933) (lf 7822122132363240767512) (lf 6241361933) (lf 6241361933)) (node (lf 1368215) (lf 1112503466565697548) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 8560136003903971360780) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 1351843) (lf 9150395794262824747036) (lf 1351843) (lf 1351843)) (node (lf 139100905906333) (lf 936847139790258212) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282196226605860028456) (lf 1062958370958917646) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 7822284264148849655836) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592315) (lf 1062947929356861476) (lf 4362592315) (lf 4362592315)) (node (lf 136905372803301) (lf 1062963868517138446) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 900818893063749676) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575462789254) (lf 5682227753418909384712) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145169) (lf 9445471644047699640352) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671562903) (lf 1008898685172187176) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 1117018065336205412) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 8117504215927661133832) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 8117504237917893689392) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682651) (lf 900812294651707416) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 1044933529236733964) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214430625952) (lf 8560181039900245147660) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889525313))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 9298239962830412316700) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260913) (lf 1044933531652653104) (lf 35738356260913) (lf 35738356260913)) (node (lf 1630370142566047842) (lf 6493992588950267789338) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 85771571798148) (lf 3375473) (lf 85771571798148) (lf 85771571798148)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 846751500762988552) (lf 876611) (lf 876611)) (node (lf 2023669) (lf 8707755003485306273824) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 864790094165835828) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833297) (lf 9150666047623862812768) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 792710503452491788) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 120958896275516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636831121423) (lf 963880281621315608) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 129754385448974) (lf 1531963) (lf 1531963)) (node (lf 13134604257418583777316) (lf 9445777877827245113356) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304224751841))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 8264952085320225423400) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 13289021510) (lf 141300197728433) (lf 141300197728433)) (node (lf 138554573168812) (lf 8117414153830718210074) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 97317584773257) (lf 3277185) (lf 97317584773257) (lf 97317584773257)) (node (lf 11611185293) (lf 9298167918430513791028) (lf 11611185293) (lf 11611185293)) (node (lf 1513271053890756686) (lf 9445426594857286320136) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 7674638258362913259556) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 1144019868133081152) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 1112473779482869768) (lf 1466515) (lf 1466515)) (node (lf 139103322218715) (lf 8707556834106585333772) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 129755660517446) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625756950164884652056) (lf 9150666008041444212760) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 1112516661644951578) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 10737680398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178761))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 8265096200508301541416) (lf 31339370061833) (lf 31339370061833)) (node (lf 15369674885) (lf 1153035865829670992) (lf 15369674885) (lf 15369674885)) (node (lf 70926084186217) (lf 8560280126788628873242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 945853788618670227) (lf 837755302262030364) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1433647) (lf 9298167925027583557696) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8707601867903835865096) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 114360215797796) (lf 991351) (lf 991351))) (node (node (lf 6241361947) (lf 1080990364070707302) (lf 6241361947) (lf 6241361947)) (node (lf 1515699) (lf 1112473779751305228) (lf 1515699) (lf 1515699)) (node (lf 8657838173) (lf 8560027917512914272268) (lf 8657838173) (lf 8657838173)) (node (lf 1153061709118619838) (lf 140752253354076) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 123708011454609) (lf 7822194192156302082076) (lf 123708011454609) (lf 123708011454609)) (node (lf 103916399665309) (lf 1062947929088426016) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731273498665) (lf 1044931877552914446) (lf 57731273498665) (lf 57731273498665)) (lf 3293455)))) (node (node (node (node (lf 548871) (lf 3178789) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1035937875927810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 891809487940640816) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899561) (lf 1062970465587003406) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 106507) (lf 3211625) (lf 106507) (lf 106507)) (node (lf 8560081976655523119240) (lf 9150395803058917769260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490512009) (lf 6936606350433440595976) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 96767761055776) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642899) (lf 1116985076229275688) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 1135039060915486832) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254360244374) (lf 9445669789237164769288) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315186360) (lf 120958090969136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914654638221) (lf 7822194189957278826520) (lf 103914654638221) (lf 103914654638221)) (node (lf 94300641436780481642561560) (lf 98416625664014) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7181475939) (lf 114358605185036) (lf 7181475939) (lf 7181475939)) (lf 70926620958785))) (node (node (node (lf 106501) (lf 3309873) (lf 106501) (lf 106501)) (node (lf 125905692565637) (lf 8855211861385427648542) (lf 125905692565637) (lf 125905692565637)) (node (lf 70922862567457) (lf 891816092325429308) (lf 70922862567457) (lf 70922862567457)) (node (lf 68726792478765) (lf 8117306067439661121562) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25840603750407) (lf 3424627) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538393350157) (lf 9298239971626505338924) (lf 33538393350157) (lf 33538393350157)) (node (lf 1786062) (lf 9126920200) (lf 1786062) (lf 1786062)) (node (lf 2007219) (lf 9445669802431304302624) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 1116991673299042356) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 9372063005305799114848) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 990868890009583628) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 129754989428796) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014166282395) (lf 1117002668952191000) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845873339) (lf 1112479278249050138) (lf 16845873339) (lf 16845873339)) (node (lf 15906676963) (lf 891797393312530446) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700960))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 900822191330246696) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 1062958375723958342) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175128751) (lf 7674737332057157451802) (lf 16175128751) (lf 16175128751))) (node (node (lf 792721505079361672) (lf 756688309945958424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15906218125) (lf 1080973874214862906) (lf 15906218125) (lf 15906218125)) (node (lf 132506252353737) (lf 7305631303900850290696) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 8707655926492527198244) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402579759250) (lf 131954818285680) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639461) (lf 846775145363636232) (lf 3825639461) (lf 3825639461)) (node (lf 139103053766813) (lf 7305631306099873546252) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 9445795924111591833670) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521357598865) (lf 8855148809891132719132) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221977629) (lf 1112479278651703328) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208400238713586335782) (lf 792723697592205326) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3293449))) (node (node (node (lf 110510650499207) (lf 3195219) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 8412679160297501147176) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554284164) (lf 1044956071842349148) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084186161) (lf 129752707727386) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5704491033) (lf 1080949682140479516) (lf 5704491033) (lf 5704491033)) (node (lf 1360121175480778766) (lf 9372026958916594040896) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 981902380739747986) (lf 96766150443016) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2040055) (lf 8707854084876131860516) (lf 2040055) (lf 2040055))) (node (node (lf 2214830093) (lf 1144046256412147824) (lf 2214830093) (lf 2214830093)) (node (lf 2023609) (lf 792710503654096908) (lf 2023609) (lf 2023609)) (node (lf 70925010313249) (lf 8117360102938608271372) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 140753058660456) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8265006124671624773776) (lf 9150359765465805717532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100906021021) (lf 1153057305031344160) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 12616957966) (lf 66528037642341) (lf 66528037642341)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 8855446047466539712540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 936847140595564592) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 17180917774) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1206980094170578948) (lf 3539307) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745468579) (lf 1008916279237279788) (lf 11745468579) (lf 11745468579)) (node (lf 15638077641) (lf 76974940848136) (lf 15638077641) (lf 15638077641)) (node (lf 141303419347121) (lf 8117414157129253093408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7895918115861830975622) (lf 864785696119324716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678124) (lf 9150548947436481200212) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120967255) (lf 9445723832432693313544) (lf 8120967255) (lf 8120967255)) (node (lf 17114833147) (lf 129754184122416) (lf 17114833147) (lf 17114833147))) (node (node (lf 846764701413228684) (lf 8264925054926368129048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622837) (lf 98418102239246) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 120955675049996) (lf 15369789603) (lf 15369789603)) (lf 141304359002361))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 6641602578033813061672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 12617441340) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788191944845590572) (lf 6936768489915630878746) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59927477723173) (lf 8265006135112823734324) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302181903) (lf 6051225685288554807304) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 127554087092256) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 1080966174814896186) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827363070096) (lf 9372063014101892137072) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1126020867820241050) (lf 1152998479010840588) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224768237) (lf 8560226107782356140102) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 104464276209814) (lf 9298113859841822457880) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548349) (lf 891811142845382682) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1044919782924828686) (lf 15906709733) (lf 15906709733)) (lf 9482761497348356702400))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 8855301938875533361192) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545760) (lf 990906279244038224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114652847) (lf 8707755000186771390490) (lf 17114652847) (lf 17114652847))) (node (node (lf 936845490254913672) (lf 1026904287588679704) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 103915728511117) (lf 954873085050912832) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 8560009900915381501960) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712114357) (lf 8560136017098110894116) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952621714) (lf 1135023663994601556) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702859460773) (lf 12013600776) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053717661) (lf 8707583855704349605900) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 9445723872015111913552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223381137) (lf 8264898035527627112476) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311901) (lf 1112497970349654048) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 990882084149297166) (lf 15638257863) (lf 15638257863)) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3244381) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 9298167911833444024360) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664488512300269574) (lf 16577790056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454063665) (lf 9445795899922336022554) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645553180690) (lf 1080950781652107294) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 1080980472224153684) (lf 11879702695) (lf 11879702695)) (node (lf 7852499029) (lf 8560136001704948105224) (lf 7852499029) (lf 7852499029)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 5829873772398985314328) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 1112492471449255948) (lf 1564839) (lf 1564839)) (node (lf 70925010214945) (lf 7305757406889440149516) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 2617548835) (lf 900818891990007836) (lf 2617548835) (lf 2617548835)) (node (lf 103915996946589) (lf 846775147242684452) (lf 103915996946589) (lf 103915996946589)) (node (lf 13282160193960349040680) (lf 990900775847247886) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 9150611967044938924060) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 12013928496) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052579047833768) (lf 7305631313796454940698) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 86321394720901) (lf 3260781) (lf 86321394720901) (lf 86321394720901)) (node (lf 11678351522) (lf 8265096202707324796972) (lf 11678351522) (lf 11678351522)) (node (lf 1044949476249747592) (lf 693629111150690312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789224625) (lf 7674737335355692335136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797321) (lf 1035922481959714860) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849681) (lf 9298239993616737894484) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510256153) (lf 8707908112678497615880) (lf 6510256153) (lf 6510256153)) (node (lf 17114816699) (lf 108864268189756) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282853224588) (lf 8265006119719660945432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416524441) (lf 114361222430734) (lf 12416524441) (lf 12416524441)) (node (lf 57731139264549) (lf 127552744914956) (lf 57731139264549) (lf 57731139264549)) (lf 141304358969569))) (node (node (node (lf 1351813) (lf 3309881) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 8412490009113151242280) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 1062952878165819452) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091565) (lf 96767358402586) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685025453) (lf 8265096207105371308084) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 8117261021547782684680) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 9445777888822361391136) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 1026926277821235264) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 1112466082901360648) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 7674539165976971395084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067049149) (lf 8560280150977884684358) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53330676293663) (lf 8855446045267516456984) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 990890334647713818) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 792721498568917006) (lf 15638241445) (lf 15638241445)) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 3162443) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 1080973873006903336) (lf 57727649128485) (lf 57727649128485)) (node (lf 680003) (lf 13959618640) (lf 680003) (lf 680003)) (node (lf 131956832059566) (lf 8560226083593100328986) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 679955) (lf 711654512695427100) (lf 679955) (lf 679955)) (node (lf 130304812884133) (lf 8265096213702441074752) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069898621072) (lf 7305649318299359805448) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443547861) (lf 108862657576996) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477275) (lf 1117015862554853472) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098979476296319140) (lf 1062947927477813256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 7305649320498383061004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089087) (lf 8707908152260916215888) (lf 2089087) (lf 2089087))) (node (node (lf 123705863938193) (lf 9150341751067296202780) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919622172) (lf 1044923081459916832) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076843046387410583718) (lf 891809487940616206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162383))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 9150666016837537234984) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007083520135) (lf 1112518865902731368) (lf 127007083520135) (lf 127007083520135)) (node (lf 17248952557) (lf 7674584212968361459744) (lf 17248952557) (lf 17248952557))) (node (node (lf 2080579607) (lf 837761899331797032) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 1080987069293920352) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 108860778528776) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950943288) (lf 8117459201921619902512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6241624093) (lf 8264843990133075312664) (lf 6241624093) (lf 6241624093)) (node (lf 2023591) (lf 9395658764) (lf 2023591) (lf 2023591)) (node (lf 141302345375905) (lf 8707709956493916209164) (lf 141302345375905) (lf 141302345375905)) (lf 70926889590897)) (node (node (lf 15235063971) (lf 9297969746852769595420) (lf 15235063971) (lf 15235063971)) (node (lf 7084401006900703232156) (lf 11006271524) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835916005) (lf 1153030364848504846) (lf 136904835916005) (lf 136904835916005)) (lf 3490079))))) (node (node (node (node (node (lf 286725) (lf 3326241) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1112518861339328548) (lf 4362592303) (lf 4362592303)) (node (lf 132506789388489) (lf 1153035862406725646) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7822230229749414133804) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575865442438) (lf 5903588682303826657288) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175145137) (lf 7305703374689027883040) (lf 16175145137) (lf 16175145137))) (node (node (lf 10268893319) (lf 1026913083681701928) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688745) (lf 1080990367828803686) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254360342726) (lf 114358336749576) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445854497302812360888) (lf 114361021104176) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 8264898033328603856920) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543129) (lf 1112516660705427468) (lf 4362543129) (lf 4362543129)) (node (lf 140752589553824) (lf 8707754992490189996044) (lf 140752589553824) (lf 140752589553824)) (lf 70926889394241))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 9298275991627431346204) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222010417) (lf 1044931878560006192) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941613) (lf 6936714446720102334490) (lf 1941613) (lf 1941613))) (node (node (lf 94567664820356) (lf 3482023) (lf 94567664820356) (lf 94567664820356)) (node (lf 33538393350181) (lf 9298167914032467279916) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 891787497707782152) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 9445624766435030515744) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 109963243552820) (lf 3825475609) (lf 3825475609)) (node (lf 106114751733905) (lf 9298240000213807661152) (lf 106114751733905) (lf 106114751733905)) (node (lf 8255152219) (lf 846753699786244108) (lf 8255152219) (lf 8255152219)) (node (lf 68727732019261) (lf 8560280145480326545468) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044242358287) (lf 1008916277895102488) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751533025091634) (lf 135805524606990) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307766132963) (lf 738675003700232206) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751809))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 8412526037910170271784) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728417) (lf 16577511494) (lf 141300197728417) (lf 141300197728417)) (node (lf 138554371768492) (lf 103364428267546) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 114909770817673) (lf 3309953) (lf 114909770817673) (lf 114909770817673)) (node (lf 15906218149) (lf 8855464075059188760628) (lf 15906218149) (lf 15906218149)) (node (lf 1513271053890756686) (lf 6051252706886319079432) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 8117360116132747804708) (lf 8389599349) (lf 8389599349))) (node (node (lf 102814874558611) (lf 117661167124566) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 806234502379896840) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 6051252709085342334988) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224522429) (lf 140750776959046) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625756967207516225564) (lf 9298239960631389061144) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 1062947928685772826) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 1044923081459761166) (lf 1892455) (lf 1892455)) (lf 3211529))) (node (node (node (lf 1188972293469052932) (lf 3260753) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 57727649128457) (lf 9150539916047970631720) (lf 57727649128457) (lf 57727649128457)) (node (lf 15302557896) (lf 14764703795) (lf 15302557896) (lf 15302557896)) (node (lf 62129722695761) (lf 8707854079378573721626) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946361875) (lf 864776900026302492) (lf 1946361875) (lf 1946361875)) (node (lf 26941189316623) (lf 9371954901322555981888) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 7305703361494888349704) (lf 14698602707) (lf 14698602707)) (node (lf 1040503) (lf 8707800041680603316260) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 1117019161089736806) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 720652909616037900) (lf 1564857) (lf 1564857)) (node (lf 6510321697) (lf 8707601870102859120652) (lf 6510321697) (lf 6510321697)) (node (lf 2105473) (lf 8707908158857985982556) (lf 2105473) (lf 2105473))) (node (node (lf 7084274890716363292816) (lf 8264916049926136627228) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021045) (lf 1062937480976498720) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 1062946276330831886) (lf 66528037642343) (lf 66528037642343)) (lf 3326223)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1080973872201596956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 891811144321777712) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803273) (lf 1153042459476590606) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 122891) (lf 3228009) (lf 122891) (lf 122891)) (node (lf 8560118005452542083208) (lf 7084387488397454164012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 7305541231908302716936) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419347177) (lf 8560081971703559094304) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546503) (lf 1134999474738790440) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 1144046260170244208) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272597) (lf 120955406614536) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 8560280138883256778800) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 8264916047727113371672) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 135800021008398) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 8560226075896518934540) (lf 7181492323) (lf 7181492323)) (lf 70926084087873))) (node (node (node (lf 2483134469) (lf 3326257) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1080973872335814686) (lf 125906229436549) (lf 125906229436549)) (node (lf 35737953509409) (lf 990895284127760444) (lf 35737953509409) (lf 35737953509409)) (node (lf 13429788193594314408036) (lf 90170288537626) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 43433863667727) (lf 3473779) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477755949) (lf 1008916279371497518) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 1044909887320080392) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 120957017227296) (lf 2056439) (lf 2056439))) (node (node (lf 87971199107208) (lf 1135006071808557108) (lf 87971199107208) (lf 87971199107208)) (node (lf 8855234388183685070992) (lf 9150666049822886068324) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 9395355660) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366077) (lf 140750105870396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971601793174) (lf 7896161310237346398232) (lf 87971601793174) (lf 87971601793174)) (node (lf 138001394393243) (lf 806241100657721370) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 936833390257324046) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171569856))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 8412553059507934543912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 1112518863621029958) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114734799) (lf 8117459189826991996954) (lf 17114734799) (lf 17114734799))) (node (node (lf 936836693155217544) (lf 774702708455473176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103915728511141) (lf 8855446063959214129210) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085524113) (lf 7674566185375712411656) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980582645) (lf 7305757420083579682852) (lf 16980582645) (lf 16980582645))) (node (node (lf 981871590655615122) (lf 136352864796792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074917) (lf 891811141637423112) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218709) (lf 8117288045344570212364) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104127525053) (lf 120960238452816) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677910169) (lf 6641584557038233780252) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311925) (lf 1112485875721568288) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238163494748198) (lf 846766893925957646) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326217))) (node (node (node (lf 92919001325703) (lf 3227993) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 9150548923247225389096) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302557828) (lf 1062970470351863900) (lf 15302557828) (lf 15302557828)) (node (lf 62129722499121) (lf 140747824168986) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704687641) (lf 1134992877669023772) (lf 5704687641) (lf 5704687641)) (node (lf 11879702695) (lf 9298276011418640646208) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 8707655911099364409352) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 127554355527716) (lf 2089207) (lf 2089207))) (node (node (lf 4093911069) (lf 1135043455203901560) (lf 4093911069) (lf 4093911069)) (node (lf 1564851) (lf 806241099718197260) (lf 1564851) (lf 1564851)) (node (lf 8657838161) (lf 96766418878476) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 140753327095916) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8265006124671624741008) (lf 9297933718055750565916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472885) (lf 792723697793630244) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129454227497) (lf 1044938474622779406) (lf 62129454227497) (lf 62129454227497)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 9150593952646429409308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1112503468981616688) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 1062977062656868366) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1206988890263601156) (lf 3178861) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550791341) (lf 1026930677746794540) (lf 12550791341) (lf 12550791341)) (node (lf 14027399305) (lf 8559919828922833928200) (lf 14027399305) (lf 14027399305)) (node (lf 132507057660081) (lf 103364830920736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 109962706681900) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 8855446078252865290324) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272537) (lf 127552476479496) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 140749300564016) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 8264952076524132401176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526441) (lf 103366105989134) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 8560280119092047478796) (lf 15504007331) (lf 15504007331)) (lf 141304359002353))) (node (node (node (lf 1122437) (lf 3424567) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 7084324435803647606824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241696) (lf 16577429564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314358828) (lf 7305703371390492999706) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926403915789) (lf 9150449850652492824628) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 6493947543058389352456) (lf 14027448519) (lf 14027448519)) (node (lf 2056419) (lf 129753110380576) (lf 2056419) (lf 2056419))) (node (node (lf 101165808427144) (lf 1135009370343440442) (lf 101165808427144) (lf 101165808427144)) (node (lf 434227) (lf 9372081028500401651824) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 5903651734897633214476) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 8707800060372300988486) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 1112497969947000858) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132901) (lf 1062934181702746126) (lf 130307766132901) (lf 130307766132901)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 1008916278968844328) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595480224) (lf 1112510068198965328) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114456239) (lf 9445624763136495632410) (lf 17114456239) (lf 17114456239))) (node (node (lf 7674638256168252833928) (lf 1080947483117223960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812916909) (lf 1008916280579457088) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322158224) (lf 8707583853505326350344) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549861) (lf 8707709969688055742500) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1008923973939626070) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 16577003528) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1135030266232520916) (lf 9445453618654073847820) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513899808129212) (lf 127557308317776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 106113677893785) (lf 8412471988117571960860) (lf 106113677893785) (lf 106113677893785)) (node (lf 33538661785629) (lf 936847139521822752) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 11006148622) (lf 15638257831) (lf 15638257831)) (lf 3260685))) (node (node (node (lf 110511187370117) (lf 3277149) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222821) (lf 8855464068462118993960) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736546106338197510) (lf 15839158380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926083956785) (lf 6493992592248802672672) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10182981059645284696068) (lf 774711504548495400) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12819243183) (lf 1008923977697722454) (lf 12819243183) (lf 12819243183)) (node (lf 761941) (lf 8707709954294892953608) (lf 761941) (lf 761941)) (node (lf 8121131113) (lf 103365904662576) (lf 8121131113) (lf 8121131113))) (node (node (lf 51131384602653) (lf 6641530511643681980440) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 891811141905858572) (lf 1564823) (lf 1564823)) (node (lf 141302345474257) (lf 8117414146134136815628) (lf 141302345474257) (lf 141302345474257)) (lf 70927023743073)) (node (node (lf 6644080675) (lf 8264952078723155656732) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971885) (lf 891811143516471332) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282196222757368004648) (lf 13288128526) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 8855473069064303984668) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325167) (lf 11812134960) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052578913616040) (lf 8117288053041151606810) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (node (lf 12483674284) (lf 8855392013067104190508) (lf 12483674284) (lf 12483674284)) (node (lf 745551) (lf 720650709317566472) (lf 745551) (lf 745551)) (node (lf 141303419117745) (lf 8117459193125526880288) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825475609) (lf 1080958478233501740) (lf 3825475609) (lf 3825475609)) (node (lf 106114751766697) (lf 9150593984532266614870) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 9445777875628221857800) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 8560181066288524214332) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 8855301930079440338968) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 1466382) (lf 16711622825) (lf 16711622825)) (node (lf 64328745951333) (lf 129751768203276) (lf 64328745951333) (lf 64328745951333)) (lf 141304358969537))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 8855211866882985787432) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744801) (lf 936857586157355078) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127590573) (lf 8560081968405024210970) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773261) (lf 3416479) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879686285) (lf 8265105214304626065460) (lf 11879686285) (lf 11879686285)) (node (lf 1513271053890756686) (lf 84671522357256) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859763) (lf 9445795903220870905888) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 1080969473349779520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482931) (lf 98415417606152) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 8117261023746805940236) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 8707854103567829532742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342732825) (lf 9150593950447406153752) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 1112510064575086618) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 846764694902669326) (lf 16443613413) (lf 16443613413)) (lf 3326211))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 1117002670025932840) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674953) (lf 16577593424) (lf 15369674953) (lf 15369674953)) (node (lf 139654084542638) (lf 8707800036183045177370) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10403111059) (lf 756690508969213980) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 9150539929242110165056) (lf 130303739076749) (lf 130303739076749)) (node (lf 102157552558725185994768402) (lf 7674584199774221926408) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443547829) (lf 8707755005684329529380) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 1135030261064368224) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675319574692) (lf 1112518859460280328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232471708) (lf 7674584201973245181964) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1720444884832141374) (lf 9445795929609149972560) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 123708011454621) (lf 6641602571436743295004) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 1044933530578911264) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1908841) (lf 936845484885409806) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 9298239969427482083368) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575865450695) (lf 1153049059969204328) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175177937) (lf 8117306070738196004896) (lf 16175177937) (lf 16175177937))) (node (node (lf 5838675991) (lf 864783497096069160) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 1117015866312949856) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283858) (lf 8560181037701221892104) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303956283625) (lf 108863462883376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 8855139800492854706200) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023575) (lf 12013633548) (lf 2023575) (lf 2023575)) (node (lf 140752589652176) (lf 7674737324360576057356) (lf 140752589652176) (lf 140752589652176)) (lf 70926889590881)) (node (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697948) (lf 11006828580) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608659657) (lf 990906273405468686) (lf 128108608659657) (lf 128108608659657)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 9150449837458353291292) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 846775148047990832) (lf 4228341807) (lf 4228341807)) (node (lf 132506789388457) (lf 14764703758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399558) (lf 3539303) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 8264952087519248678956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 6051162634893771505672) (lf 14027399367) (lf 14027399367)) (node (lf 17248952529) (lf 7674638256163890004000) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429659287) (lf 1035920282936459304) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446959) (lf 1117019164847833190) (lf 62126769446959) (lf 62126769446959)) (node (lf 135254360342678) (lf 8560226073697495678984) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315284664) (lf 8560226095687728234544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 8855193843688383250456) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 1062947927746248716) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214430625952) (lf 9445624755439914237964) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926621089889))) (node (node (node (lf 73733) (lf 3244337) (lf 73733) (lf 73733)) (node (lf 125905424130181) (lf 900812295054360606) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 1062947930162167856) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930667) (lf 7305649328194964455450) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 94568470151309) (lf 3359091) (lf 94568470151309) (lf 94568470151309)) (node (lf 26941055082509) (lf 8855464070661142249516) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519692063621130) (lf 936823494652575752) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 3825410057) (lf 1008905282241953844) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607889) (lf 9372026976508780085344) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869851) (lf 891789696731037708) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 8707854098070271393852) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551816850933027127318) (lf 1026930676404617240) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819341499) (lf 140749501890574) (lf 12819341499) (lf 12819341499)) (node (lf 15638241507) (lf 792718200033984526) (lf 15638241507) (lf 15638241507)) (lf 141304224686273))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 8855247895680004816936) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 1044943977214443590) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399366828) (lf 8560136011600552755226) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 114910844559497) (lf 702645114417414168) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992653) (lf 9150666023434607001652) (lf 12684992653) (lf 12684992653)) (node (lf 184725470445649) (lf 6493974564656153624584) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073885339) (lf 123158725263456) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 1112479277041090568) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053766869) (lf 6493974566855176880140) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 8707908146763358076998) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625756967207516209176) (lf 900806797361922076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860061) (lf 1112518860668239898) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273482311) (lf 1062937480237678606) (lf 57731273482311) (lf 57731273482311)) (lf 3227913))) (node (node (node (lf 84122371432583) (lf 3293521) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582308) (lf 9298113868637915480104) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14228717700) (lf 14765416540) (lf 14228717700) (lf 14228717700)) (node (lf 62129722695729) (lf 9445723842328297963546) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3556974611) (lf 109961632940060) (lf 3556974611) (lf 3556974611)) (node (lf 34637904994319) (lf 9150666030031676768320) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 9445669804630327558180) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 1117024658647875696) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 806232303625043980) (lf 1515687) (lf 1515687)) (node (lf 70925010313297) (lf 7305703363693911605260) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 9445777921807710224476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8264866511433774596240) (lf 8486276978811053899804) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399599773) (lf 1112518861070893088) (lf 103916399599773) (lf 103916399599773)) (node (lf 62129454243881) (lf 891816085010481166) (lf 62129454243881) (lf 62129454243881)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608610) (lf 1117002669220626460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 891809491229130800) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803241) (lf 15570108430) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 8560118009301034123400) (lf 8265006130714777223212) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 7674476113383164837896) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057856721) (lf 8707655924293503942688) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429708439) (lf 810742500590780460) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 1135043458961997944) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120885333) (lf 8560280116893024223240) (lf 8120885333) (lf 8120885333)) (node (lf 8389615723) (lf 8707854091473201627184) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 8855211858086892765208) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622761) (lf 98417028366350) (lf 12416622761) (lf 12416622761)) (node (lf 6913024035) (lf 8707800028486463782924) (lf 6913024035) (lf 6913024035)) (lf 116061638510497148659695712))) (node (node (node (lf 303109) (lf 3391797) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 1117002669354844190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862534705) (lf 12616958003) (lf 70922862534705) (lf 70922862534705)) (node (lf 13429734148749317144620) (lf 8707601877799440515098) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 3539315) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926672416781) (lf 7084387492795500675124) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 1062924286097997832) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8560280130087163756576) (lf 2023651) (lf 2023651))) (node (node (lf 101165808427158) (lf 864793392700719162) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855301943827497320592) (lf 9298240002412830916708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569883) (lf 1044912086343335948) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 8117504250012521594950) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 104464343359642) (lf 8265096191712208519192) (lf 104464343359642) (lf 104464343359642)) (node (lf 16845856923) (lf 1112485875318915098) (lf 16845856923) (lf 16845856923)) (node (lf 15369789605) (lf 990876586591076366) (lf 15369789605) (lf 15369789605)) (lf 9482770506746634698944))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 8855274917277769089064) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 1153030368271532102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114734767) (lf 108861986488346) (lf 17114734767) (lf 17114734767))) (node (node (lf 936845489248239752) (lf 109961364504600) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318390243469) (lf 8855464078357723643962) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178546321) (lf 8117288043145546956808) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712114405) (lf 8117414159328276348964) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952629915) (lf 1080980468466057300) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337380) (lf 891787500996575240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890928797) (lf 87970325725196) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8560280156475442823248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863954585) (lf 7084306414808068325404) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221912093) (lf 846775146974248992) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257891) (lf 891802890870751246) (lf 15638257891) (lf 15638257891)) (lf 3178765))) (node (node (node (lf 110511187370119) (lf 3178845) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824393) (lf 8855446054063609479208) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 1153042462899437660) (lf 1630279) (lf 1630279)) (node (lf 70926084153425) (lf 8707908122574102265882) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10182836931263069306884) (lf 109961767157790) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819243183) (lf 9372062987713613070400) (lf 12819243183) (lf 12819243183)) (node (lf 696403) (lf 8117414143935113560072) (lf 696403) (lf 696403)) (node (lf 2023655) (lf 129753378816036) (lf 2023655) (lf 2023655))) (node (node (lf 6241394717) (lf 1144050654458658936) (lf 6241394717) (lf 6241394717)) (node (lf 1466535) (lf 1112485874379390988) (lf 1466535) (lf 1466535)) (node (lf 6510223393) (lf 8560081960708442816524) (lf 6510223393) (lf 6510223393)) (lf 70927023808625)) (node (node (lf 8265006124671490523280) (lf 6862999529118679597084) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557073053) (lf 806241101328810020) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500738601) (lf 1062952873400696846) (lf 66527500738601) (lf 66527500738601)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 9298167905236374257692) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 990890336124108848) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 1153049056546455566) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1206988891270258698) (lf 3195245) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550774947) (lf 1080973873275338796) (lf 12550774947) (lf 12550774947)) (node (lf 15638012041) (lf 8707493781512778776584) (lf 15638012041) (lf 15638012041)) (node (lf 141303419314385) (lf 8560136014899087638560) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910025) (lf 954857688666898476) (lf 1677910025) (lf 1677910025)) (node (lf 97318524493969) (lf 9150593983432754987092) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885273) (lf 129751499767816) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 8707908134668730171440) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 8855247886883911794712) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526425) (lf 108863664209934) (lf 12953526425) (lf 12953526425)) (node (lf 126459139874978) (lf 8707854071681992327180) (lf 126459139874978) (lf 126459139874978)) (lf 141304359002337))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 900814494748737576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 1044938479656304700) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104396091621) (lf 7674638252865355120666) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 59927477723149) (lf 1008916279774150708) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712335) (lf 6936669400828223897608) (lf 1712335) (lf 1712335)) (node (lf 2056403) (lf 140748226822176) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 109964048859200) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 9372081032898448162936) (lf 483379) (lf 483379)) (node (lf 12839492374438441861204) (lf 6936669403027247153164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 9445669823322025230406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749213) (lf 9150548914451132366872) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 936847139119169562) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443580645) (lf 1153006175592333326) (lf 16443580645) (lf 16443580645)) (lf 3195139))) (node (node (node (lf 891803995751907463) (lf 3211591) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 31339370061861) (lf 1026930677478359080) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602263833815416992) (lf 13959299123) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139654084739278) (lf 8117504225823265783834) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1204243) (lf 1116976280136253464) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 1080973874617516096) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 9445453616455050592264) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980549845) (lf 7674737337554715590692) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830107) (lf 1026943870007279712) (lf 2214830107) (lf 2214830107)) (node (lf 9002857885867424759972) (lf 1044933528968298504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008927827197329564) (lf 6493992581253686394892) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9335178535360133824700) (lf 129756331606096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123705863938201) (lf 8486258964412544385052) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570810925) (lf 990890335050367008) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007367) (lf 1062939679260966926) (lf 15504007367) (lf 15504007367)) (lf 3293453))) (node (node (node (lf 92919001391241) (lf 3293533) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 9150611973642008690728) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 16577822828) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132188991536) (lf 6936714450018637217824) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10182981059645553131524) (lf 783718703803252776) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1433767) (lf 1080981571735781462) (lf 1433767) (lf 1433767)) (node (lf 7852499029) (lf 7674737322161552801800) (lf 7852499029) (lf 7852499029)) (node (lf 8658034793) (lf 8707709976285125509168) (lf 8658034793) (lf 8658034793))) (node (node (lf 4093878285) (lf 900805697581842456) (lf 4093878285) (lf 4093878285)) (node (lf 2023615) (lf 936847138179645452) (lf 2023615) (lf 2023615)) (node (lf 123709890896033) (lf 103363488743436) (lf 123709890896033) (lf 123709890896033)) (lf 70927023743041)) (node (node (lf 10699552943005363372067) (lf 8855247889082935050268) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905971869) (lf 1112497970618089508) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044840) (lf 1044943972181000206) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 9150620974244193681436) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 16577331248) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 87971265249306) (lf 7315742819) (lf 7315742819))) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (node (lf 12483657890) (lf 9150539918246993887276) (lf 12483657890) (lf 12483657890)) (node (lf 876623) (lf 738665108095483912) (lf 876623) (lf 876623)) (node (lf 9445818463007429755056) (lf 108862389141536) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 270361) (lf 1116987275252531244) (lf 270361) (lf 270361)) (node (lf 97318390276241) (lf 9150666042126304673878) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120967193) (lf 9445795890026731372552) (lf 8120967193) (lf 8120967193)) (node (lf 1144052860663316666) (lf 114361826410556) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 18144022454287) (lf 9150449835259330035736) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 127555362160654) (lf 16711622809) (lf 16711622809)) (node (lf 59930430971941) (lf 140746884644876) (lf 59930430971941) (lf 59930430971941)) (lf 141304358904001))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 6912532515) (lf 7084360464600666636328) (lf 6912532515) (lf 6912532515)) (node (lf 106115557171361) (lf 1112503470458011718) (lf 106115557171361) (lf 106115557171361)) (node (lf 138554573168868) (lf 8707655920994969059354) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817677) (lf 3383707) (lf 114909770817677) (lf 114909770817677)) (node (lf 15906250925) (lf 8855446060660679245876) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 8559982879317617229832) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 1116998270368809024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532083) (lf 693629112828510216) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441811996) (lf 84671790792716) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 9445723866517553774662) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53330676293661) (lf 8855464059666025971736) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 12013748250) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676901) (lf 891800691847462926) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 1188963496369373188) (lf 3178833) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 57728185999397) (lf 1135017068535447592) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295834757) (lf 1044949474772582480) (lf 14295834757) (lf 14295834757)) (node (lf 139653413453998) (lf 9445669799132769419290) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14161207443) (lf 774704907478728732) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884109) (lf 8855446067257749012544) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 8117306057544056471560) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 9445624768634053771300) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378253) (lf 1144037460319125600) (lf 1946378253) (lf 1946378253)) (node (lf 417831) (lf 1153019920025387016) (lf 417831) (lf 417831)) (node (lf 1843297) (lf 8117306059743079727116) (lf 1843297) (lf 1843297)) (node (lf 17249067259) (lf 127558113624156) (lf 17249067259) (lf 17249067259))) (node (node (lf 106113677861009) (lf 6862963500321660567580) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899516968988) (lf 1044923082466983968) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 62129454243941) (lf 990888681219162126) (lf 62129454243941) (lf 62129454243941)) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 6862999537914772619308) (lf 101716705222793) (lf 101716705222793)) (node (lf 963883583378350214) (lf 1153057310131617900) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177905) (lf 90170691190816) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838725143) (lf 109962438246440) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 1035953272043389028) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 8707754990291166740488) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 8560181059691454447664) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521223397517) (lf 6346391613663047041048) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 9396215820) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709823778976) (lf 8117459182130410602508) (lf 123709823778976) (lf 123709823778976)) (lf 70926889590849)) (node (node (lf 1859747) (lf 8855274910680699322396) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401632412) (lf 16577232932) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608659625) (lf 13959299086) (lf 128108608659625) (lf 128108608659625)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p36693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc541ed83df022a093c1d18345211e0a8412c801d003201fc67b5065893e37e484986311b9e226c4508843069a0f7a67fc427093e0c4c41288b9112e20fc31883df21264232652ce9120ee3a7c2139065017641ec1718ca5015a33fc45c889720bd33fe213849f0ffe20940e0831519fe18c444d88a110860f6c1ef83a3053a0b0c08d909899ff33fc12c8edd20ff0b0c51f4ca5893e37e46528631112e226c45c88a1104a210c18a83db04b20e8c83f8dcea0f7109c24f8313104a22e444b86311e854196213849f1e6a18c444b889b117222844128843062a0f7c1278345069a423a748d08b210e0bec24f8e91084e427445c882506260b8c832863111362284421907aa0cb361483287d710f6211483dd07b07b54276250849f112e1f4431880971b09426e45c883ea1330d3466d48759136228443a9098a01f15ec807509989ea14f284bc02700bd42567a18d81208633ea81fc4a1093e3cd481f8d7ca1270b0c7e7509185863b62847ced720e300dc0fc9070a11b0d3476e508b82ee05b46a550899142210a843c2ad0556361281ec5bb04693a462508e91207a352a842c8470fb1419625090649ff7128424e8ffaa1070b0c05450819142200a83fc2c3053941f64128312a0f70e8c828c2a120a20a7283cc8b910e141de2588df4a0eb15bc263507391363ee429d5071858608ba837c573098d41b60ba853aa0d700e42dd8468a0870094821506987460a82833c56d098d41960b88096a0c71f644238869098d417e24f8f4320be3c6a830c18d01453a4624f8ea31d22417e1568630a0bb009404a505b9056219a821c49f208541660fc8020a0af063c0f75055804a0182829c3a9029d3fe60ac902501b23fe23fbc8a10fed41460fc82e0a09f1a2432e504d83f20a82825c03501094126028848b09013f1612d8fc4a08f0b04822c1f90465410e81a8094a0831cbc15b817d207f18c481ecf79012d40ee44e8876a07310f4225837ea06f0d0c1a08020a06b3de4318503384ca296a818c5610ade3ab27e1c02504ca3f0a817c5d309121202816c7b30c9e1eb2415c87b105540ae4348879097e127429c5029a05240ac2b08f62a0573d64814c56d0ac63d32813c01701514096045802b02d6024a811c08301020e6c0975021806a11a280fc23d1edd40762b484c6a03700ac04c8f790c5d227643d889ca03300ec2354133873604ca326c64d0955405e08585069fcf1bb420c8fe68ec71bb43b1501587d21c5c3a85013873a0a3a808c33d07220d62807c68709b1403602f87db8fb622dc3e1500b86d20d940d95009812a401e25f90058fb2211c4344a658dd62992801c8b10f8d1c2e375870aa00322e444b4fa38dd63e8a7ffc39f1f4520be41784329ffb076422a4ffb81b204fa7fcc13f1efa1f3a532c61314c93fde26f85089feb216445887de9fe709142ed4fe58b4a1b027e4c6eb073a3f9231bc6d50c6e1d3a20ec41d0cb53e5613383611f2a205a769c6d906b53b260d383611f921fe2459c17b1a790fb619e83ed071a1b641ac484d909a22d44594d639d923b4c1558d629fe31b543a9435d867a0d727f7c4cf0d3d3fb619e838d06b106be31c8234835b06b41ba81ae9a6b058c69a4feb8fa23fa645c87fe90a31b643a947bf8f7e2142442c8a51109229e37586d307261c123e0c7c1114e1a82425c5910bb520be42588bd105d3f9e38d876290631f0441883609fcb1b343824fe38dba0d6a524c33f0dda1c6c3604357867a0d5a1adc33d06b50e9619b83a4947f07e414d4991820204c24c5c9910a32262a3f6c8a10fd91d66296814c86ab0cf41aa47558eb21a943aa49cf939e28fc1df8a48933b1bc408384df0a0d265e4ce8997079625f27f0c6eb0d9e26c27efc6d50eae3f7635a85c29fb71bac7ed4a618dae1d5a424c3611f2a212222bc6eb14c104d635286b709f904b609a83690259115622b836508a93f6e1ce86d10e113f665728b270f122caa7ebcae716621db45994fd5831a3f4e01c80a28f431e842098762911f0e6c14747bb8f76223a7e8c2dd1f9f00dc0524fcd87321c2a7e5c03908d13f2645a883494db1bac5324a6980720292532c39d0e1526de44b88b91115207e16780a48523229440f428b85160d9c14849b1873a1c224d7c9af136226dc28689bc94c70e7c3854a61873e1c224dac9b514da29c42868a64936b26d4534850f14c526d6289851914c126be4d689b50a1e26ba4d6c5130a3226b27e3c6cf0e053f1601682a71f8702547e0c3111f7f1f4445c88249f7b0bc432d4fbb8faa3ee645088749f6f00a413080609f6b12dc2554fb3859619027d8c69509b1204e43d88129f5f19f43204fad8596190a7bbc02d1eee02527d5c4b70d06135a04ac08b01293ea600c80c11f3d3e9e12c8fa5808a01827d1c6cd0e0d3e8604680b29f3f0af40524f9d8506020a7cdc8bd1151215645b88549f3320347cbc8b90f893e5645f88309f2709dc0414f91803a3e3e2e984809f1b00642344f8b809602ca7c4c27d01053e1e33e8f85896e135a7c1c7cf1f0322dc3ed4f7f82520dfa7bec8b70fe13dee3f988b90fb93de644e887b0fad3dde1088f758fa6203e458880e9ee7167c3174add88321c6c1d842278436089c010499f820e141a140c99f15ba146c5704271850209c41bf4f7180a612127b7c5890b95086610c82210041) (ReplayFast.packedGroup 6 0x3e8245fc6f715511756245847e849b175412648bda1ea22e60158094916f02540008fa084ff001c058426f84de09fc1bf48b5809611ca458c03f0f9e3e047d0483780a241620fbc1f7106d22be0128f94915b023c7fc48ab82ae427a454c08b203522962579108914312bc2604893855e410a448c4b7201d2236373901e90a7147c4d6475d8dce3dba2e6c6e70b99172e37385ca8df71b8c37d46e58dca1d7209ec08f02790506047814088e31164238447588b211d209fc08f027d02d604680b4869f0cd41a740af811a02ba058c08d016111ce22c84728127022c04940978116025a04cc08b0131211e25c902e8f6f214c3db483d90a620f241dc8b51075201e45a88068f7b211c3de4815908e20523f7c8470fdd1f9642387e489bb22e426e44a79172129a009c8b90025203645c880c83ef22940fb487f917a22a243dc8bd10fd206e45f881a871721ec1c5486d90f62312422c87b108921ae45088c28f7322c43dc485d9162223242dc8b110d921664588858901322dc40447b5916e1ed2350c8af0d4120ee45586a0906f22b435046239126188a41ac8910c45137643584dc894f2174253480990b6129a1c5c83b07150d8641b8360900f20d41b041f7900e07da3dbc80903ed004e3db80128f7b1ef400947b98f72004a3dac7b500253e2e259808d1f153ffe3758ffe9fe71bbc7f9501789ce405a425c6ef10951e8637687a094c71bac5314fc78dd63f1a7e6c6eb1f9926c637589b08e131bac38447058dd61c12381c6eb0e05038e1a180e28e0f1bac3834359867a0d622edc6ef0bb53e4625c8f90933f1bc44cf45058de21412283c6f10a0d142e378850a9fc30b1451f460b8c163f8289ac01f052e0542899c2f122630ae451f512f84f208ca870c0950fa31f4445c90e0a25b0b8c51f512b807613ec894c5c108d9449e25c84aa9fd314ac7f451258dee259a82cc03320b106ae13f826f035606a41bf51238952155a890c5a70b6e1b0288fc49b08d144762cf8634888f111c88a40b38096023422c87c50fba215c02f8061016202cc23980fd081608ec7ca511b8e2e0a7a88cc08d0f8a1f7402f80b1022a06740f35115809a445288bc43905ea0cc2884c08b2211443605b910ca22b013c1bf5113817a41827cad05500be0e247ca5111817a3f52887c361106a22d440e82e8a207009c881510d831a442e01880a2a213009488447cd908e1f32884c0930fb31f6442388690981441e0c18758a20b1f4445c87c52207048402f40898506021e043801501114406178829aa1ff15d426c50fd8e5e14ea87dc04520a93e6e0918565038d20ce02290d284730d843508f9b106508c611c80190461430e27085329fd314a43604285850a0dfa548c34d01ed20e61b08853107127b64f681d915211fce45c87f29007430c40148719fd221c287cc6fd0f6543de3e290f591721f42879c223051543c60138fa4a1df0114876c02721a543ae01d8468a1d300948624add867e2b72873c7190ec543963978630a1c7009413280951f7e0c52870c7c500bd437e37b8d9a87630cfc20b83b0a0e7127c24e872f20e54376849828aa1b70cfc1d850d98e521cbc70645098de2142286bc427062543563e888b90f8a434e091805ea1a310a41ed50cf858643360fc829e910722d444150cb82ee05ec6c4482d908e20b2864c4df0d81431e2cc85f8a0e741cc31850c584ca3e92454c8a90d41019603284b3095e37fa83ec259062921f600e82328ff721f43fd4897912e22e483e50c391421f22860c4f50a7101960328f1aa17f048c85350bd823e071a85dc539217341e443050b7832e028a85ac599213b13b42365063912e22e443040ada0c60252032c0ad00ca4272850c0f1212b1f143f4c8b90fd11f1e45887c7214d423e24990a0894312548104065a11e02b42508f430e52425439482ad095a42d405f80bb1e8a1a1c269849300c942d625684d51faa124c24a80659d3e3d0467d8427024209940138065215f0c543e388b1104d128684780ad210e3d0c39484a1212b15d47a244a19b021ca40bb8d8105f612b42508df51e8a1a1c04b84d909a642bc3e880c5092622e467d8f410f8a009401f9094a167064c2ae503f817640fa858c11f01e142be26c84d3092a032a856c68309a51fae45887eaa1570994854c121214f009c03250a583f208d2851c1ff0041428634b84d2a13f046c7fd81c10fe31fc445b87fca13b3ce43978f42a0bf14b42554ff790d220164238804994b1bc47fb48758e563cf2056cf1b20ee02b465288749f9f15dc26a4ca585460a9415690871e6a3b7405f8fce90eb02b424e8ca5211e426482f8f3902f621d27cbcf97112d426605f8fd4a12b0994030508fa0ee3cc2846c3a3053d3a460ff82a099ff0e8c14e4ca5815a41dc250849f194a33fc84a8e91095a4192845c40d05f20a82841c033025609ec044507b8d4e1ad43ab50658aee40fe24a84d49d2336047a190411e7133fe83b80ad194a031484a4ca59afa05dc81f40ad815a05b474f4843806e420a41fc0310176028a056c0ad055a3d0a056ce91093e329474f8427212602b445c8897107e18c484683de815b41dc7488ca51d3e33fc171842720ca02b442184ad0ffe07142af84d905f61a1c22a88e5128212ac2a587549087109c24f8f350c62225c44d88b911421ffc41288430382)) (q (ReplayFast.packedGroup 6 0x3f6c23552d38f621ebc36689b0a50700b42cf9282a5a315dc26c440d881a436a967c6d90e2e436c1b284151fc20d5a1d8c14307614b369668a5d14b2178452b52cda59a17bc2f48afea59b2c1c2f18b02a59719b445052c9896213043f28fa0a58f1c4c3b152c58d1e134a897c03b03f216ec897511f8076447a961c02d056a0252960c49f0c5d4afe45087e51f154af68c482a0a5774a4445052b9857207e4296852b147e0a7c17790daa56f14f495ac7210c854ace2968e48903f00dc40f484d830614b42ab481990f6206237dc6fb109a10ca323c69100720b5c2d98646a5634ab48029296a55f421481552ad804a4aae0b98092a553400c41952a7a52612fa323c0a908da154c32352a58a5a05428c1d1830f854a8e3758616a54300ac0af80d901261f3c3e988550fd64a7e239924d0a2a03c294dd0f52536218425f529d89f21b0294dc0450f9e1f4c42a900308e6145402f47e58fca21a294cc19f01614a5e2b484be902b205444f52958cca00a47d288a125271f34434528b895e4a2c45251cb804a472a88fc5bf223d4a262ef8474a4f312c493c52818fae1f3c409885508ea179c2ef8210a40312bc012928124024a22948c85910c54a3e8028092a51301143e2885725114a3685c853ea517011404987cf0fa62154801928988ea179c87d5287a00218ba942c86709814a0e3178f7901294a06012927f914249f68028094a4f7149c2535279895e379a93bcf81104549d62c985910042405c24152739f02499a938c4f90a0d49be0aa8842a4db0024030526b89363f2a7cccf99042149a6127832ca4cf012c25980b0a40b125c902526580360542931c52d224d49860c380a2a4bf0b2c14d525d8e4e15ac29f525b81e2001c02f525981720b5c0525257875e1c7a92ac4df09f9494e298852f24a316ac2de86c0a49f1f9443c4ffb804e00fc86987c50f861fcc7c08ffaa49b1434239524b833e403a924c039248f0af40544f9f807202e47cf52458b323dda087c10f0a150a161398284a4871b542e152418fde21e28f6c1f923d948fe87a923d8056024a91dc83324731f1487a901aa46f009490f8832a46b184432051cb82d6472c8695181807614c4297913d08d91fc6293819f027e1fc40e150d5807e4352418c527033e460409f4817803a08d2134c831102e09a2858c4f5216148ce0e19231a1021f82917c0330102021413b80d0a45b01541bf4ffb833e3fec058522b81b203c2914c0511f1d489e02584b3033e05647c1c0b11f06024a912c5bf05a1488e00f829a9f4b09847d252218246231290fc7c5243b43d48124f8f89723e3a90dc03924330b2c0545217807202a290ac031016e028a909c2dd006e02a2908c0bd05ae029a907c093241b1fb43ea520b854e0252904c52702ce0502903c1ff0b2d47ce36991f2a40b16cc810408981860222901c5790ab1480687a8094a3ff1b741ae51fd8d261d0432151fb88ea47e617185c50cb547de27d91aca3eb0afc32049ad897219e44d651f387261c1a8f8c5bf21d547261538259239243ea8f7cf8123363e2a7fac4751fea3e2a8eec2a704b247728f6c2c5046547ae295852d21b547a6153825923cf417487b9054a20b441482e51e585c6478e15f829aa3c300247bb51df8e6e1b028eed05d23b71f4c80190a8a3b300fc3e851d78a5e1b028ead0f70129474e3a391aca3a3472487451cf808a1f428e6c68d0ea51f46012817902421f4404951cba1ee024a168c2d12351472687b905ca38f0afc8c851c58062470e05b91c185960292387c70f107620d28d1c2c5234546fe7c18f8aa31b00d48c651bd8e8218fa8ddc4b90186014401a848b231a119c4ce847ea3730b2c53451b7817a46d616b8a68a36700ec2df846c9fcb16c47f251b1910a0d828d7c5b3234d46b67f484aaa357137c28351a98cfe19028d3c6790c81469615191a3807616fc0fc9197046e08cc1c78358a343149c0a04f7f82563dfa8cfd085012546763e990031f49466e1718fe0a333105486d51978b7a191436b846ca32b215c87a8092a3271b5c3a951918d2216cc320518f8b7e19142a9846ca31b122c0288080a31703640b1813ea3131c741d8518786fe4616084810d0041460e7c080b0a3031fdc3f080b0a2ff1c9c3358634a2fb02f415e917b003202828bdc2bd220145e62e9847ca2ef09648bac02922db00fc8b6517383e20a828b8c59f0be545be38c86c0a2db048402e516b8f6a1f0c030516988ce459e36d85c2a2cb00bc10b90b501ed458e27a80f6a2c30144010515f81c600828aec7270cd618c28adc0b7229d423606c8527011a45641718fa10fba1fcc009904303e242328acc29b053a07c41d187b90fea05027bdd0cf147e0b8c1d18fa11ef605028abc1f120d14556014825900c1454e05e914ea2a313b4233514f857a29a28a6c167012d16a60fd85a8a2970bc432e5149889a030c0f651478b760b828a2c0c305060cc28a1c44d0d120cc28a0c5d70b2d44fe31884a50a7544f62d785c10d8144ee36785fb0b22170a3dfc7bf0d4144e63b09137825209ba884c03500a2122c041509f82f2025a821c527205f03640a0501f849e018241ec6a1074b20f41d244478872111a80dc0250125403e01f80b09ff30abc82e4f95855e22e27b7c4b908fd16a62d485cf0b2d26b62e9865a918b00fc02f48c3807e) (q (ReplayFast.packedGroup 6 0x106c20b82a093571a24343867b0032079c296918917620a840f782f90c961e9c0d992070aba0dc41be84fb1fd1268e4d18af5134a144c4d54af58a2e145457e49a395ea268c28f8af8976302741708033019d2d761bb9302962712c405a4b07908602741ad829f08024622581c67b0c7e10f43d99251159f0d8c3844a918bae3dc2525c8ff13fe252a0f3cb130aba13ec0f34a2d84ca096c6714a27855e0aa41568d588f3f19ec31f41e7962607a4296852b088a1034226844b03ce19ec32182c5087a4c1417b879e943b17a450e479f8cf610f431f855d0a5a14ac20685290f3e16cc22e9251117a0a243848b1d177e27fc4e88a270276292a4ffc5f10bce2c1a3cfc67b087a1e7a45ec5290a5616cc63892508f3f18fc2ae85290a5614b422e9251145a2efa21ec4a9048f1bbc376865683cf2c4c0f48445089a10f422584a92626091c33086870d021e7c32f82e305ee157427681e90a5a14ac206842103ce27fc5678b03117a033c4218b4305462d745d88313104a20ac80087e910ce2f0c54884c1093e18bc2cf8dd495233c7c6538dd102c200a406c8a90978703645d68f1f1a0a4c6c7714bb1983e12a47f4837f240e11745c58de116c64b247824b63809600fc6724b5d9e2612a41898823104e3e048018b5d1fd20dfc903845d17163d0c7c58e1096bb2d746028ba504ca45d25a1c0a900320a7a45ed2151686367445e82a3053e07e40ff8fe9180a0a9c61448bd9e2622f41894b438a5214ac5b18b731fd207fc9038b43053d2dce60f8313104a43d445c8b8096c70a8c14f81f903fe3fa45b182ad056e0acc6ab4b6398120abc5b94b039ed23d54581921516c60a8c14f81f903fe358c7f482b318712d8e5b183131e212d8e412882b21ea219c5b18bad896213025b1c8b91a5d2c0e06788431606481c6398fe896073d5425485c30d5e00e4054845d06fe0a8c5c592851e212b3e294852b0a5a2b3c7378bc31c7a396c7238db31fd20ab425881ff240e0c4c14f882316863e048868fa1007e32fa567c3590a5214ac29684a916063fa41bf81ff240e0a7c1518b4310864434144845d16c62e2c98c8ace9717014c2404b639e3e32e471b8e2904ca29061a68a40968744f41704b03975e2ec45e38b03055a48541898b63117b22f44124b0396862e345dc8ac5807e4b224ffc1e90a5a14ac206842103ce0d0435e8c7518e20a7c4ff8843013a170c1449037007a2b145db92c917152b1656292c918b12b165c98b91172a096c2cf816113a927fe151834305c2033c0198837206e00f45d68c1a848f07a498987a9162614b42958445081a113421e844b03ce12a43d5865b0dda0b8c17b9317048e0a7c56290cf13fe165c7f490390c2a185c03d8b03044212349905039867a00ec11a846900f60a3a4ffc1e90f5212a432d82e3089610f43d586ed048e2b14151855d0a5a14ac222840d089a10842948229044644f4254865b05c6117497f847d0c3627fa5d6d31d00ca0c4c412882321ea3e0445c8fa116c127fe63a89ff263e4c545d64ac585461eac376855d03d214b42958445081a113422581e709520b841ab910d017e0274143930f1ee211f42429039007a31d422e8617158a27fe78f8c5f13fe2eda562cac5173e308c991c66d25912b1633292c917222e542cf8ac4a61f4c847f4930f0b2d4c861b88057206d4c3e2ae81e90a5a14ac20684211fd2169c987531f8cda4a1298dc161004e2a42987c45d261e4c6c516931da61a3d543368f10a6374c44516530f8a5a4c3c9888acea61f4c6c9878e511cb64afc6d9531b9cb24c6633292851c6a388c94a8cb4a50b0c4c032882b25094c5e3d487ab0dda14b42958445081a113429493190a120dc4088810b1fd207fc14f8597004208ac98b53198f521eac376855d0a5212a4283837102223fa424081ff08ba165a98bc09d05c11ea6254879d0f52195a989c1e908962c4c296852b088a10343779305163a180497f864b089a4c4c7f48bbf18b24c565168c1b0cda31d2300c6010e114c4e3779305163a173c3844acf9c7e36d45678e52a6233da478986731ead4c3e71e866d1cb52b3e18992771f152b2e7c08f8a945b2b2c506813b14592b165978acf07822b124ffc161261a288c4fb83c113fd4c3633286671e094c161508e9106823fa258ec6530c961eaa589c1e90952151c39f87a50f321e9c32b9305135f26bc4298b11962214542888b1696232c4c28d8b1c90a71474429851716214c2e2fe884a98972e8c7c58c4a848f007c00e80190226091a984c5cf1fd12c0e170827d019d2c069848b03160217bc5844b038bda17c4581530994b629742f58a56a60f19cc45053058dde14a428383711fd2175c282530386da106c7488fe8a603031444852ff896e1a1c26952fd89ea4be297dc66d09854be60bc92db25ef3eec29c52f5a00e4092979c05108fd4bc6258900ea5df012c23a48af915e4172976c561097d3fee0ab8ffaa5cb43d47c092e5012549660189258a5d70e6c1465035a06a02628c5c52723154ba6165829ea5cf401426148af804a00fc46180b120aa017c20580fb05fa08ec45752e5800202c2971c3a925c3054496fc01f053d4b7643090f525b700ac0bc8092a5b3011423952d787520542914c6131361091e0109037048e0dfa38ac715095512462489228a5ab06342ab4fdb8c16) (ReplayFast.packedGroup 6 0x16cc8a346fd86b2329c2ea8fe906860cfc1b88c09053e04c417881e705c21b863a0879e8bab173c903407580160e7c39f86d10d9e15743cf818f031a01d21d8c2af135508ae17b82f91efd079e82c806d187101d6295852d22561194236801900ea04c41ba90db0542043614f82f105c1002e29681e70a92063c2a5818d021a002c3438891019207643d987af0d9e2b743cf912b05c21b8414f400b821a1a9c254852d0a56079c0c7818d0a9614a4581800b05f608ac1d845b980ca1302115c1e7031e14b429582f921b60b8c0aa822b001616e415780970fae20ac17d8b03021a06342a5854922560b8414f801908da1b74367902d0842076418989111242243c33683c11e3d16e6115800b05f62c0c086852d0a56079c0c7818d0a9615242dc82f921b644ac17089ab053e006423686dd0d9e40b40ec8917119a03b448745b980160bec581810d0d4e12a4296852b03ce063c0c6854b0a520ec2115cb0303ce06341158d9c8763414456e90db076230a432f837506e6033c37e85db0a0e01442ea422b80160bec581810d0a5a14ac0f3818f031a152c2a4822b22560b8451385b920a20a6c61480190d9e11b22dcc2f705f2366c86d829f003211b4367902d163a0764225891b123e0a242f488f484571a0437e87b303b2362c336894e80172c0c086852d03ce063c0c6854b0a920554005822b0dfa1bfc36985b9089a0bc434487af15ba0a84370c01908d918a633284c08b733c146f08d6d0b720a8c3148b07135518a60fc8a3f046e08c417b8033051d16e6258809721ea21847888f13261a1302115c00b16060434296852b03ce063c0c6854b0a921b846028c2920a240b4225912b06a9002e08681e70a961b3c6028f050a5a14ac0f3818f031a152c08686cf180a2c0c614905105c635b4045902d03b215240aa85230056024c3e78f811ab2193c4a785b909623e840058f13101218a411545b98d9e30146b68dd91bca0adc115d31d0b720b841154d598056024c87a88610f5619845d68de098532b7420687ac980b113434487b29607043435586a30a56079c2a5852924a21e7a542c25b069a085a4a7c8d5129e14744b34989869a24a24a4c67b0c850ec61d8840d03d908ae36e86cf04562a1c2d2ca850a362622115c22b01da2a7c28f8a9a8457262c4c6410d83ce15246028c0905e208ac653810d053e0b14151854b0f3e15240c7818d02aa14a429585a525fe22440ec902d0c122c0a2d2c79f0cf608ac61489491b1635b45be8d771ac23fa41a685a51b3619cc12d8a4712522ae403d828a92931e7c4a485290a56306c92849498f3e0b8c4a485b30b3214a42958d59012e49443eb8b9118e220ac12d86730621356678f8dd11c022a46016825b069a02647ba8216936316947f4494980561e7c2cc80990fae1f3c87a88131f0221844a48f1f1dc631641a68fe9042e169412d8f5492930b8c7c584b111863e8400489490ce613024a4c949042a0d346788f2909223c6a4a4cce11dda124476d422b8de21bac4d74221807e012c646410d980a302417881e7031a063c653829f05c20884295854b0a5204340ec902d0b762b3c89e410d83ce063c0c68c05194e0a7c60482f105c20884115810d04460bdc2a481ed12921a042d48fe9206e26c499085d30f52358c30d49b18b523fa41b885291522021c2848609135d252629581e7031e06346028ca7053e302417882e1044208ac08681ed08960bdc2a48529227a0dc44d88a910a1225224d8d03708ce4c8423c89498e1226ba30ac10b0041184e4a488ff0bd22532110cc0518120bc40f3818d031e329c14f82e10a9630a42a489b1044200ec11a422185e20bdc29484a9044235647f4837106c64c8481b828f0ba61a0430a86130a0e11f230ac6151ac711e44d74d5985e20bdc2d4920720262c724d8cc0518120bc40f3818d031e329c14f82e10a9630a454889b11871329e1a081ff1fd130e60fc8033046930a67f68359072640b2548c0330a5214b42548051106e40dc071810b15223fa24d8c27d03ce00cc60281f9053e04342a48c090a9630a490389b1163930a62948fe91fe60dc481b850900d207b43d489ae98132efc9824c058a5a14ac0f3818f0a962b7486d840d0f5e1eb41b286810e112f0e02291028fef1fdc3ea8098977f12a45d8c6ef0dda197a5aec6df06b5180630089ab144e2c1e15b82b51d7d26ae4d58ef705623b2a4d5c2ab054e3b52300cd6d045b289c6bd82a51ac9079e0f3852d045a18044d58417052e46140d949ab8c0208b40f389ab021b14b45ae81b306fa0434084930505260082300c22d03ce14b43009189053e0a741a081ff05f206cc1be8fe913571cfc27d855c8c0314b4222874508020ffc2ae833d0dbe105c0d9837d021a04248518fe8845b14b40f3900b00322bd40d989ab22020a7c8c484450e8a10040f7855d0dbe2c1c1ad8033045a180406749ab8032079c29689ab05760bc495e49ab977e079c296801915ea06cc80589ab088a1d1416482c10aba2ec4300c37d06e24bfc34387b30da218049038fe8935700e45df89ab237a00ec1704bbf83ce14b400c8af503660df41b88af91fd2164425485290a562efc32d82f124a208ac23092ff17612efe115867b0d0e1a245d8cbb1007200d40674bb183de11142268fd505c12be639f86db0ab902be01f80ae95eb)))) (q (q (ReplayFast.packedGroup 6 0x5dc076828106420c64192823104ce15b42b8851908ca0d341588ebf0b49099e4cd8349069a11944c88ebf19c604844de89b91326261437b823b04ce20642d140ed82ee26644cd83c906462c5c57e8a1501da1cfc4de43238f12280c28e8dd906461cfc232432393ca0c8c5094a0395360c8c58a499b957627d455b8ac10a3a1cfc4ca4999885615b43c6878b079e14641a682b115160c8c56345199d02032477242818a320a0439f8a03140e2812140c28113322acc56d80ed13351cfe03c81d3025908ae39f802b04551cfe3a586d50dae1d1c5818d7b0e7e2b4c0b08e490aae14b46a1473f8e961b5436b87471606278436c873f1ffa44ac6bd8e491ae235941708429069a0a945404ad38e961b5436b8747160635ec36c912b1c9235c46b282e113c70d3415289dc84571d2c36a86d70e8e2c0c4f086d90e7e1b344f189910455146656c8ad30a322b52115cd7b02ee024467683cf08520aac67182e104560d347fe8a8093c71d2c36a86d70e8e2c0c6bd817702420f3c23289ab01321f4c80187eb2206429c003804501de0d347658edd04ca1224779422b812226ac170822b13c513162b684c49af73bdc1e7846d13223b54011803919ea09646bd8121214e26ac3e290f5013205540af92b30aad3fce05e80c91b1d3fb609689ae9ee31a6c30e4ebf83be01e40964a078a32281a724c03908d9266628f851913312a8e551851d153537664dd83231319358e85282e09ab34204614c865097d2c0e36b86d51322154436b86d91606157c3a386d50e9630a42bb81d1079e11b400b80230072441c6ac8d7b192e35946a18121069a05844ba4d599ac63c7c7248d5902be4a3a6b1c177012643d44308d591a123b940908c089ab312fc2588e109873401c0494c2988ca11b42668039019930261a68974980b4a4c8534b73897245e2581c6d5160607840964b1d820e1422581c0792041081e103820907bd2abe01f84b115334a9c02f4a95802a205a546c03f020929fe23a92910981292e2578a278ade12fa4ffc81700fd278639f87471ed9277e0cf900f093a04fa4c8c03508d922d625988b4929f12c425f47c78f8e1f4a45ec177113f0ac404c484f908a0f7a416c54d0dae1d3a404c19101511fde03e861109351e5628389ae87ab44f41e7c03b08d90f0e1e783d507862aba1e5c3cb0d6627741da89e08d670f2c1dc83bf150119264ff8a5d0bca2962309c03f230601822eaca97152a17ac54c445f8192224221ec0d900561fdc0a043cb93be29fc1e58a8c87630d345f74291867e0cf42ea422d876208b2115c9e50a3227aa0f3c73f21f106ce0c783fe821b09944da4105804a438203ac291109d01b608181b2801701b403a800b020a151c27d822b08c604341b583971fd21ecc3d68649240d0436082822b08be4bfc231810d00ea151c60284fb0a92079c036800b0a5614b4098837d02063fa49038b1d260a30a4067844503d508ae08284fb0a8e079c03a800b045640b4225813106fa329c080422b80da041427d80750a8e002c4ce81e70a5214ac29684a9177e4c146538fe918520404222813101c61ecc3d6836700421924903845d08fa015a086c10509f6151c2a48075001614ac29680391fa602a40ef82c70f5a40b461486ed26090416082855d031a08aa082c5fb03ce01b403a800b0a5214b439087410a961cfc359810d22fa210c01c8fd3015211b405f82a30b32170c4cf86af03fe16440808105087a4c7498841058a5a12a49828add0cbd04060828101004110f6171828b022a038c010803d087a184c7b48a2d1369184e31a889f105a0c44309825904b632b49648d068c273b8c9648dd4887b3c4c31a843d1132400c84b443d99ce4b24650410d80da1cfc359854b0e8217ec0f385290a5614b4254810d08da184c95c913d06fa0ddc21e86870f4e033c0d981ea8d671a042e7843d1fd1043639f87410a5614b425480190076043437786b3260a0a6c56e904f05c11ace17882f905c2436c14f46138b8607fc2c8810d8c26195c32d8add0219184e344879505c2197c300d199053d079e00585290a5a4434094803501c6079c236846700de125c82c802103fe08ac3a0873f0b8508ae2fd8075001614ac296855d180a30a40ea87b3205a19ec82841e78a5a14a4005812901c600d4095806d00ea14ac2a384fb0d661eb43d58421088a10347f686610cf6002c0368c0904560b8c03a8c050a5a14a409480e3221a184c0f3860116e51ace3768761194e4454010461380ea3014005910d00da14ac2968c2918120b8c115902d0d5e10f421086610d02170c0fc829f05462dca036c075001614b41a1833f06e20d041b686ab18120a7c17881b31012443401a802100ce01bc0368467204215242a381eb163a111435982e10b76184c63846b38d6619ec52588bc923f12c47d0491b8962245e01f900d1f41244601f8045172d202600587a986c60dc409846ff96b64c8c59e46fd85ee0be41bf45fb831e1d142ae45d5831e11143a283fc813b096c53a407580ea002c1cf86eb0a521c24340809d031e11143a287af0b9e3fa4524833d07f9173e2d385d4813b01d4005839f0e121bac653852b0a5a17ec0c6910d026226441b88375020604147f490db0042173c5a187a9013a07aa2fdc39f0e121a043758ca70a5a12a437e85fb0cb6195c1788add053e) (ReplayFast.packedGroup 6 0xf94967504382c6410a446c5e311194fce01c846696bb0e445ae50178de2405a1a9c6c106a608da9f8c74d27df19fc321497192de250c3bf89709f2701442478f929f6303247d853ed896a123c26b53eb8a5a060c2ac53e9818e4ef29f3c43106254f962b7894ea7c71d3432253d9818a4f629f0c27d010d4b7e1d492df02953e4e0198f92a7bf0a8c88053dd88820bc419753db85e22c5a19bc33b066e468220ec41d0cad4d660199358a7b312d42478fcea7af048407753d58fda1f2488153d38ace130a80cc5bb20314f463f58800a79f046c07753cd804a44129e5c48b20414f262959250a41f0cec19a802b241d4f1e25789e4a26f4f1c040913701054f1e027804d1efe09bc04353c5874e0a729e1c2df01494f0625b8fce9f27031c7c953bf801211ca9dec69509ad4eee0198f92a6cf031c9b3439f873e1c1a7cec035092e3e72044c089010604ac88b9114a773012c92653b78ce64afa9dac4b125d9467e2b7919ea76715bc58e53b1896a11fa477c1ad11dd265605d803100a212d42478994a75f0b2c7e0506983e20b8c834511985c6230a45dc67d09b11f0601f91188a87150c25547318f8222ec39851fba3f61f4a856c4b721594eb616e8644a75740ac3e687ef24b54ea608d922b82ae48aa9d3c4b5090e135a4aac8d10a2e25529d2c6d10e054e8e83c90010a72129431753a1a62e3e2a9cfd3510f854e760048210a737124c9ca5399895e009494d8094a4d30b8c93453978d0a3ef29cac5bb21d54e4e23e8b8b23554e463458f84a71f009487490f713c14e362cc8464a71712bc9c4d00310c64bb28dac0c123694b1624992c4a70f4c543e95385892616cc2344c299f7230a29c1d29321514e0678f92af8ac24b6c0bc84f5255d4dfe38a8752a6fb134c9bdc54109554de67f49126a6ef16cc2325375806a122c233537384c24c429b8c03f23954dbe07490a6a6db12c494b5223a446441a813c187204e1d629b5c4df0a094da633288a0a6cf1a2c24a8f84a6cb12c4314519da33a0252300c60105354d8e2bd80bf09b14d860bc817719dd4d7e32a84aaa6bb057c0b18d96a0231b7c80846fb870617c436487890df548a636892288c1f183c5364fa38db20d5a3d2c7a507323e8a9adc15f1b694d6613b8232a6af1b343815355826a20b27bacf7504294d4e3a28558a473009401f923900c14d36171866106550e4e3698392827f4d3409f439387261c229a8c4b315b1422684487d4a69f1a2c968534d893a02c29a5c2e306611a4e34987430c854d26801805ca68f1d3432153458abe130a907d20f01dd4d0e088847919494d060b580989f8302ec7e0533f8dee256a1cbc397025d3efe18a8fbf012d4cf63688456a6770dd42835339929a4cde5318a6d010d4cd693b8312a66705cc04b533180660d4413d822ea65f0b1c404532d832248c2995c18701514ca62b084c2a41700b4905500d896200fc132900ca5af14b496b532785c63afa992c74b0d81414e296818920a54c8e80190aaa63f157c2d1531d896a12aa98dc1770131404e12c802920254c661528ac0a62f0b8c83f5057a0ae0a8298ad003220522ae0b0819f084e046c455531384b24c460149038a61f49dc18852bd858e029a918c037257922ae45581c12462403a986c0bf01454c162b484c2a60700dc16c80a4a5ef109c7cd52bd85b202a20e2c2ff03894ae6121828e87370e6c14352b3a526131a91dc7350d8148b6022902d114148761c88354a3f7400c85f51a7854628fa8cfc11f038546668a384c2a3130e8c86750b9a17214ea8c2d147098d011e02381a10161460e8c1805ea2f3067408a81e8a2eb00fc8765147a43a218287cc56315f921f600a887c9f4b00a47d250e1896a123c0288480a147018c84bd09501dd416614c801f02a1415e7f3865ea09f4b742605039896200fc260902da5260182809c11b00b94036260929320a9402e450929321f5401e4508ff390c6400c8764feb833e036455b4fc1806202927bdc153003e0a62790cfc1012d3bde22090568143062c16980a0835303740d4814c9de70e3c1aa4ed585863dea75fc2c1147d37be94884729bb314ec6bdcfbb012d35c616d8a029acb4b9c96d4d43806a11aa58ec673098d2c5e1d4829c962b15bc0918aae8d1f1a3c26b4b03858a433257ad0e709552b6e2da82dd234d2b660258f8110aa47ec7d04ad385be029a560c42706292af6060881e956f149c0ae813e953705c404c4a8b8ada12fa503c497204128162438464940707e41d4829e93cb011423a49e1855e02524decfe90aa926e601281732475266e2438466933302fc8494995810211fc4c9c107204521e629d919f10f1206606484da8dab038427546c38dae13f22d2c56f0246301426345a3a5ee025a28cc6731f850d2624490ea864b007c06e832395ea06c218cc05324590a060158093200a2282133c26706f2223a133c077026508ae33784c68417071c7f5902481db08ac58189e10db21d1c36b86d50e9603b41e7846d13223b540118cf50242082c2b685711e3e032474c420b99ea082c09680c91bde2abc790420b932a26e41058209131a0c7c4c240ed84562c0c4f086d90e8e1b5c36a86cd0d861aa40768267079e11944c88e491aca325c1a6812115762b044ca850f0dee2af46d084891639099e2b685711fe639246a940ed85f6)) (q (ReplayFast.packedGroup 6 0xac61c55058afe251a8b0c34106864582a81c18727f93fce25780451fe64a5aa80c0271629282650483c113f953fe02894d2a62b00f40104073a62a218a035c06b00e640da472c341067e0a7a471c33f067a238c47083b511c953f616f80a8a9f7036441853fd8a5a4ff2a7cc741033553de09194f584c2429aa6dc17529b553ce2449394a9e3170c2324fbb805a49fa4d8cfbb0a7d16c62d889b0a9df1e444358864a00f011480354ed807a11caa75c5691ac953a6390853ea9cf0094a1c54e582f20a02a21c4432885538e1a68ab8a79314a49e454e1a5360252a6fd2f519a950e62b79438a9af00a4a6b54dd82f6536e397853ea0b314b40c49058a9b31b641ae54d790660ad48ea534180564d02a6ac8150c5d292e81290f510c2292aa69c035206d289e51380948d6f1adc3a854d1805e05b41a680eea99f041c28554cd869a085297ac56f25e93dd60bb834d1eea0262a65c5f310ba218aa4bc033292d53260cd814ca98f1fb4408521da43a021aa62c15f1c85529e0b994a6a98711342bc81ee827b036409e54c18e9a519a992c73b26494fee2b493fa9c3705ac0af8e1aa97f0aec14d54ada5ce0252793d4ad1b8205c46f44b058c922c2458285e914b5347e2b693f4956f19bc68f427f833e09fc55b4e999d3205c40be8eb09d333a640b98f26a97b07c43da53b180a2123c9d854bb89622a2a4f9c34d13e5016e1a68a88800f0834003805b01dd41661d49058a9730ea40a94cf582ee33d2a5bc15f1b6a4b8e296818f25c5446e88d8600a96b203410654b3857e190aa58c2d50c8152be34a91f4a95b05cc0be8dbca53712bc94d54ab83fa0a82a54c72b0a7d529e0ac8e64a94b12cc78d54a38b3247d2710ceb102ce3882a50c5111169289e87a8861144d4bbe17792ee9037206c1745269975a19848b692691185446688c832a8d231a44951549f8d221902a1dc5c52875527628688b48e0f47cc38386cf04690dfe5c88f8b17e90bce179837ea93706740a554998dde1bac30d5497867a0d04117437f85ea0dfaa3fc68528fd4a3e9478baca5af062496b549585e20a82a49d003244106e604a90f510c21f3c7c084b128fa403c0dc894e9da70b34118832b088647ca34cc44d0d324512199c2790d320cca13ac2cd04e92e2e2e98b731716195c20e85070d6e1d8a1ffc3ff1da60feaa48c2f105760caaa47c2bb2201509ea1387d696b33ee429e42ed96b22d5c1bf426b84d60bb4194534f81924d3aa46c95d03ba2502a45c5770ab152260bb8f1ea30700fc8c1534f896e4d3aa43c33d067e0feaa42c4a50a6d4d2e82e90f52695520e3948968a90319a4a3a547f85e20cb2a3ed05d28f743dc462547985c60ca223bc477135d4eee02893baa8ef1bac37687b0a8eb12c493e546fa8de07baa38c2f128e151be08181eaa8db1a74a3a42718d3212e42e9946f171651b413854758192136aa37c69928dd51ce8eb815289b715ec26d547185760cbaa37c4b90ba63e3c30d8b8b00aa1c041bf946d85ea1d8432c53978972174c9cb534b807e1f143ee90551186093c9a5546b8aea4bfaa34c9a9119e13444d254678a5a06242ac54658cd2419aa31c27d208d1f1e12c87c7241551860ac81c2829f060c0a741f7867207da81ac1790e4e40d2a2fc431038d4f9e1d482e0943319ac9f345ef8bde2862a2ec52d02a5516e0038474a8b3063c2ae5457854e3b72a2ac15f1cdd514e0af8a03198151463ec88b8a89f0cfc1a082a09f1300cc7c4544d8242058c0785189a312410a81dd03b0c69512e83184bc911322242f95449855a511e3978634850b0a147bf8086a88b1cbc0b4853a835314b40d454438e8a1ecaa20d0630c69103e207845087b710841ed4eab88523aaaa1fc72f10e1503e08f940ea87b05b44bb543b85c61962a1cd2a7106550de2b08eb0a4db49b41065435869a0832a19c66d055a2b02a18c1fb0b2d50be0de89d8a85b056c0e3542ba62e435a822c0370586411289fc2ad0e5e05d489f542983f20b041a88236a84f227431a40dd81ba0082a12c33d068208d2a11c4af1df90fce2b48f0a86ab087c1c783f306a95086260905b0621507e1a68a8284db09ec136837ea83b10a439483d8a1af0ab486b541b8afe2bea872c2ad21c9506616c8f1ea82b149ca0a4871838e21c429f5417801a03daa0ac15d0a71504e08180dd0eb109360fe824c853307e414c5411830e14b42ad540f82da071a14cc3a905820a62a06c2c716870ea40c28b42a817061c0a7c52d029d38760af816b02f23872a04c52702ce14eaa03c441080150160bc81771d2549f693e84c0a807159c75b54018dde1212951c2d5268d09d613a92a2a7ff149c72c53fd86860cfc0a853fb8ae63d8a9fcc1f90c01475e29891d6a7ef057c04943e5846e0f9432253f58dee14829e2d2e701254a8e1a8823086af1b741ab52758e864b1a89bc6ef254504f60af813c950b030c89b48b7805e2a12357c6af24e920c60ae88308fe305743f846fb861a1bea359c4b1116d0c9619281ac87870f0c3595321895e4a5a21ec15f08794a2e012928aa5070ad4941504181164102806c67320192a6e0128a9a960f0abc5834853822a214a26ec36f2641002e2bc800a88b7116c26e47b786721eda977c2c92789028605e80a0a59f12cc9774a038582280a2fdc5790bf544be15c912e87cb) (q (ReplayFast.packedGroup 6 0x26c2da828e923712c4461409b86820cf47e882dd2426026c11b491184c2096c5a4490186820cf401b82dd045d01be0c58ad280d70d34523400780d654a400381bb120231b44888b5b00de2e1c96d87cf1f024584625406f867e02dc885951900de05540c58c4b178a30ec3ee80d90fd2433c601834d005e458a488c9112a521422480c91100d654a4480850916b524060359529000e06ec8869161170e312c01587dd21ea2f5c04a4509804e048448d406f82fe442a035c911000e01ac03740718ce64dca037c06f007e12c41b7834106e20cfc1a18b032a1e549c472944f00420a8c17180571f42081c3ee87df21ea400c0388c0117de40345b44071807e00a47db8095170501be1b7836d06c60d041b88343139e2d14a879527289e00845a48b3905c6015c1bf820705d901ae488800700d601bc038950f289e45845f782e3276e2fd2037d205067e2c0c600406ba40a01aca938b832a1e48140358c231222001c90587cf1f02244c8b08c4680d724442588007125e543c0358bd7005a49f43398c1a80d70dbc1b1920504020a2449d825b00d6122c35f83710a121aac90283630e120d041a18901121600840378517119524be48880072a1e4084100920506de0d8c144892f1276096c3398a5b0c72239249dd52716d924be5eb802d012a1f3c7c094750ce645846068913aa523e2a488c00712262e8c5c98911167a48145cf86732a4e2d840388b912a523f12038d1f1125e01c4a6949119222549c5b0491197260d041a18bd71222081c5cf8265262a479a488c05912222f5c8f3824f125e4e6449d49cf867e2c0a49dca35181924be1a0833d0b7e08d2489d50f1745081e2d9848908d1001e003820717922e8a103c007007600d40dd833f067a12c41038bc916b6300ca9488c30fba43d490588b92036309c151815508820fea103c00700722f245c340078072008c103800716c20484a94891a800f081c01d800717222fcc25881771226406a003c207004624ec04a87d70fa6204c80187eb125e2e541a6817722060024003492f925e24ee15382b1180e543c61d492f840e00fc011910492271f3c7c095291185081e01d80350072008c00a84bb16722d6c5a28b4b05620d3404a87cf1f02543c5a28b3d06de0db41b1834106e20cfc19e82871692033c47c825b05420bb417188471f162d320dfc34d146506eea948207139e548c47282a3037e2e1c5f18ba3096206ec3398c7912261f7487a934092272e8c62588c309222d6a0dfd52311ca0a8c3368913037e00045c746b390c2217c87a8f810d650006964800128e906fe2b781bf2a46248e33684c6837f451c48941bb896206fc35980b50fae43d44158861062606ec26141bf8fba1f8c7c090f51056217c04b8313037e130a489c9cf16f9081e5e4820691c716cc31f4207939e548c1a0833f16060a84171820716e22fcc90587cf1f020dfc61b88e3172a3e2c4618c2b09222d2a471c4b117290dfe3398fc4840f244c0b695231226109c17d836d06c6113c4e784bb040e0344a954207925e238ca918913084e0d0419f82a105c6239458182fb06da0d8c2278bd70e4218f44e7952305f612ec19e80d1124624ec103809716d22d841048f8b24ee0c3a103c7d70f9e20ac4228f81061e081c1bf492f91c6548c489842706820cfc15082e311ca2c0c17d836d06c6113c5eb89cf09760cf45ba8bf502e2025c3eb882b061e093c068952b2a5e18f449d48e3939e548c17d84bb1226109c19f836d06c6113c19e80d12a56248c49784b9077e12ac471854b03352f5e15188e49227244c5e4c2c911c9244e5e79523122610a45f489cf16ce0aac5d480970cf61f5c40992af17ae1d0431f85990b7e16cc5e488b717b9244e4e7952305f612ec06889cf16ce2f3c5d4952305560bec1b68363089e54ac48988e30c7624f433a94f917d154f6a8692c8aa77048c4655535867e433a4e7d535139d54e60ab919eaa6f19b49165535858e2392a99c0272a6319cc132922caa570cfc19e8923125e0f044a04a35969a09645fa49cfaa4e548ca9582fb06da0d8c2279521007a0d0419f82a105c6273c61d866d25922e524e7c341067e0a84171829f0546433ca90803d05f60dbc1b18427146a0a1c4e79531180619b486b88231f02247c5c8553186820cfc15082e3007a09645ad866d21ae208c7c0891f167928d61718a34aa2f49dc86b4a35aa3228d43368ba32a2e312a51ac42709764a124e7c33f067a28d44e7809f11f954be47e8209124554aea9595232a4200f41a0833f0cda0a8417192c9171d54b60699092aa57549c5f1552985c6513aa93c341067e4ba2a92c4a50a79548ea4a8c1aaa4300e481b52e590c24b9442f551f804a2c520dcc02503714ff616793fcaa3b54347d054cd805e5332a8dc2d3032d544ea89885f26d9546601891608c4f41e4258808d0ad205742939305094e189c29d55179f02217c9f255158962067c8078f8110be1f7483c803f011a15a40ae852710624c1429d800f0c4e129aa4ac341067e5252a89cf811efa09fa939d2730f9d544628a84beaa1f0d0419f82bf053d543617182a0a07b0d0419e903caa17102c11d8389292f03ec8875269804a12c43e787d321ea3e04801886124d14ff613b9496975305540bc815f17ae4ff45d4550984c242a2a83c56f2309539e25794e69873) (ReplayFast.packedGroup 6 0x4bfc86e89b91e52123c13284db1aee24142cf8c3aa5ff26e4794848f19e209944a98f2d233a0bec8798687121130ee8498ed092a7236c791876512a64bfc79587550e4e30ea97fc4db1aee0b2c8cec4db1f8329a46bb495393723ca4247867109b635dc17d88db1e46254c3938f2b1fa23b4412d919d1f820a2c48484cb11fd467646d8f2312a61c9c79584db059635da4a9c9b91e52123c338876509b635dc8ce8fd11da2096c4a986f714d218ec4b38a6d121146763b288db0eaa254e3b289b91e52236c79184f50dee254c9d2896c9877158c4ae49b9987626e285fc657083a439a61dcc3b1f57124c7d54c3b89b635dc05d8cf10052123c12c8deb007e02fc74a84b711b63c8c61a8c310aca048c02e87c520f2124c9f98fcb095613b429184e10a7244840ae85311c8926c601c938489b7136c4d88f1b11b63c8c6f589c719e126e69cd8ed0936326c4794848d891a12d47c785d3002a4e4c23349b189b633c40128091091e236c79189b11e560abc33389e1271e1f5c78d889d090e30ec01d90eb08ce1664276863522fe26e47968e95210715ec97f4c3b891e3cac3338cf104ca177417d88db1e463b4414582e10b3e28f48bf86871e5926c625b84db19e2123c132867d18763b444d8920b0ce21f4c796900321d23c6c24384d30af63e4e85f8e94987719f426d8cf1091e099401291f10b7e121c3208f1b054646724d8c67d09b633c424782650bba0bec768828b24161f4c80190e91e36121c52d469588623cb226dc9b11d2a031434a89b11d2a4c0479680c5263e3ca426d8091091e0bec46d8f2b0eaa0abc49082e1092a420c3858f92936326c47958495187526c646d8f2302e6136c2478565092a00d41de84671da213b44d8920aa63f4c7c9028f2aa63f126461d8e95018a3eaa61dc48f055e136c46d8f2302e64ccc34ec7d70faa22747dc9021006a1664233863309da549226dc8db1e46123c17d8495006a119c276869d1e524e6c90289ab1e561c9c79684db1d2a05cc25b90ad187612aa34ec495006a119c27690210b32236c791848f0d3a3a540b989b91e560ef476882a7096e19f425584d31877148c98f49b991b63c8c0b9848f055e1c9c33393331e5a1f5c44e862f094a30ec2d1469d91b63c8c06286951e561c9c9808f2c8d2b12547c3448f9dea1a540608d7711b63c8c2478e95018e33c495687d3200600949108dea8d2b1a747958695091e3a5446d8f23236a4e9c4dc8d768d3b51b47688abd1aee123c74a88db1e461a744dccf1b272212544dc8cf08d3b12d424393a709aa1a742c0546da29e35dc15a802d11b63c8c2478e9502e602643e9900328da1a749d38f1b2722124c24a8f291f4a33c2a36c625091e3a5446d8f231e5a1d542b587270b022572247c48f1aee3ea615e8fa922014ef635d86a709f93e4e37b896c891f12dc01588db1e4605e46f584f52abe3c6c2478cf1024251ec96d448f91b63c8c064848f1f264ef4a368ed11e563cb415a87270ac626c404c555f91b63c8c6f589c726ce33c24e3c04b0fa1236e46d8e95138e33c49e0c0c52781271e46d8e950aee271c794955d892642b24e3d3db1c8a236c74a89c7017e35dc6f580c91dea0994968c15f2471271e01388db1d2a15dc6f589c71e5212dc9a788bb1dea3cac132916d0f8a43d44f08fd51aed277e25a84871f9d271e46d8e95096e1a0c968499585963caa46dd3db1c8a37ac0cf811f02ae26540e1855f096e236a4cac19f02ae03640da87ff0ffa43d43f98f8113be499c6788f1b204a26546bb48db823e4f6c7228deb033e06d40d6815711b6064c81f8ffb19e1236e0da88db12e604b403c89c6aab7153c9f955599f8e1bdc46b55578a5a4c729edc52d1f694f0624a93c08d2f0aec9ed44db818a126434b84daa8af0abca2b50cd85824332383c7070c3937660bc8dd8aaab2c2428b89a8aaa71bdc58455518dee198c5844b078a3e17e24d5cb071355553e20d806caa9b007400c8082aa9746fc9055549854e0abc7754b37966a3f5c576cb35166d1da63b48fd7166a55223b4c76f0eee1da45764b378f062cda59ac7890ee62cd2aa4c76f0ece2ba259ac77f166910de1b886bf0a0d0ffe1b28437082a0ffaaa3c4b3261f4c3c7d05545858e485aaa1d3cb091601443578b2aaa83057c61c553f830e0b5c90b52038e82480aa97c17f242953e631a92a78b323922869c56f254e434aa69c2df1011517e1718508a777005c90c53ab89ea4eaa13fc7f31f0209fa95ec18b25794ede34593a6a683005423352bb88ae1eb28b1c0a5003218028a3c5690cda4c144309079200244fa882c2df1a6f1d0c4a44c6d858e29a2625c0c1272130ee2af92fe96574f2c8b3937495cb009404c4595830a48c2124c2490b2a176a4fec19f24cd0f2e36892548787180c7e343bd8b7e12821dbc3cb07860ef44f783b713e10ef61e483bd13f91e36572878d15c21ddc595478d8eea1e345774ae58f121e1c3b78ae4980735d40b18d3698031d9c4a04bf386f20d9c0984bc9a4a24f2a40bc033102e02125e2c5bf007608ca5c7c03304660e3c136911501b92dc63a08948969b059c0494ad3895e4ac2273c56b28bd042e273810b01c523de48488fd060e23da51ac02d28e9273e95d93c69277122c9dd492f8a3603ba2dac665005a0ad4941849f24f9026e1b783631202))))) (q (q (q (ReplayFast.packedGroup 6 0x253c430885f21ea3e049338f8b033a0b8c01592f511724fdc74a82a3244639125e4c071186a30c402884b9091612049ba85d709f64de2292c02b28e91126153927c865b05bc858412580e2049474a80b70a4a29a2092cdeb065a3c8c2248ef5024a01c42478f1f07163ca42b78b1d10d22014292921702aa061c722819f233d14961618124865b37ac2478f1f08923bd4038812507163ca4339856909624c14430885f20f23e042928f1b091649bc1964525891e3c7c2248ef50ce60494216d317257d0cb603881250062119c27685390a4641fc89382e306590e2e24b906a84ff218413f885e865b3e2c78d4125891e3c7c768832d1e5601c40188c2f186637ac25881251e5219942cf838b016e02e474a8ef50552096caa186290ade3c6c430886710be012c83c900110561eec7c08855016211cc3178635062a17e428084a50c42187c0db877f0a1e1bd429c8730871701c47cf8ef51e523b4412d8fd302aa3cac7c9859f091e3c7c33284b100e200c46178c332a8618a478d886110ce217c800882b0f7621543178635062a17e445a86210c3e1dfc28786f50a020e2c3984125891e3c7c0388031092e119c2768a070b320cb479581251d2a02dc90a910d1f2605547918f9f1dea19b41c5c5610a4a253a092c07109223c6c025848f1e3e12bc50385990bba0cb47958c2f1866112477a866d05524f94964886110ce217c17382e520023e0442a862f0c6a011c96788b50c42187c28085cb1102221c43f88390d8a1b2c092842d04ae0e2a292d3a310c111267cf8070865b01c492c8ef5240a3ca412d807100620cb48e18e94865b123c78f807124b23bd49028f290ce60cb44c884ed023e41d4431885b1a3e3cb4165867b0c810cb603892051e52123c78f832d1e3637ac25892591dea19cc0188c2f1866166483a886110ce217c83c87bb1f0221542fc85f3008e499c45a850f0df21bd437b85c90b8e068c28088391e5a0b2c90c86a10cf62dc40aa8f230a4a4ada196c071186a30c49ba912727961b6c27085ab17923fa409a407180e237aa103c039040d045e0fd914080e311247958071057e0cb42478f91019a3c7c6bb8cf100e2045c258815503b2406c91c87cf21ea093c7c0886111864d34260411799e201c42478f1f1f2235dc012832d019a12c408b8e4527ee057c3e790f524723e04430824f118613041718661065611347e08f2c822f33c4038832d091e3e4406681b51e3e35dc2588c2f186604dc08b84c1129e19847648f2302f24b6c2b392390f9e3cb41278f81089a4462764c32d091e3e4406684491e5614b47e092031e59045e012803f10be218c7c09003118602c482a805f08160e2411d81171d913f0624794bb1e3d3e460388cf1007e123c78f84b108923cac19682d7017a3a547c8811b21da3fec8c190031c8a06744319297204e3c8a7c8c02719e101c6196848f019e00e40698ef519e21124795803f1e3e12c4165921902aa468c0bf818d1da239147918027211a116478d820700e23ca261dc18d108511262478f1f089235dc1968c3b1d2a02f477a866d19e237ac01f84b1259213041718863200641fc8bb8ed09877123c78f8deb2a0233c24cac4c125262312224c449055e0ad47c88ef4889333c4012848f1e3e30d46188095089219b433486651dea3cb47948c3b04e31224138444999e2123c78f802528ea37aa199d31725910cb66f5848f1e3e3f0415190dd1e520ccc4ca8ef519e219fc9128ed126e619bc178829b1e5a0cbc19681fd08920a3286ec333132a471c77a4fc1866626546788fc11aee123c78f8025012a3bd46f582bf24d126e6012929a8667265477a8cf1091e3c7c79589b90cd23cb46f58333089a3a5486e81b91aee207c7688029162943767c98f90866733c44ca8ef51e56123c78f89b90cd23cb43328f290cc237ac2588fc11aee4d2c15182b506663b427e0c995229e3bd27ccc0291f3245b24dcc9b91e553e4e15182b51f8126e64ca8ef513723e468998ed0937333c44ca8ef5091e3c7c014914f1aee16d415a8f2924fa4e5c93c4995891e3c7c67889951aee26e4794900d1bd526e66bb8f93091e3c7c01282fb137202543e790f51f0221844508f1b09122b644238f91002a00f46f5846909623e842dd82e305c20a6a7c9c48f1e3e0094339866d1e523cac4dc809515b230ee94d8f1a95b3211c00a82069533099454c49b985460a9c1578ed11e5616ec8f881f9246a2f124cac48f1e3e33c44dc8e95132a09641328ed11e5241ac7e884891e563c6c3369006932b26e44ca8cf0953319cc2d249959d2a29a42478f1f0ade048c853900310c6131c336899493733f4c0aa848f1e3e33c47ea84db1e45254e12c953691b712bc54c44db804e158409093aa89931aec2e1448f8992136c6bb8953017e3a5424782fb11b63c8c4dc868709a23cb422a84310ad62b524dccad90f961eec3e184db1aee13247e593f30db616644dc8f29091e254c05d8cf104ca37ac61a8c31096e12ac27093511e364e4c2e285d70be61b0433387151f5a3caa56cc4db1aee254c05d8cf113723ca42478265017e3e4a264c9b91e52123c26d8d7712a602ec67882651bd602fc74a84c9099e121c78d94a50246429c56c87c292a7136c6bb919d132a12dc4a98f2d1876125434384d6987726e4794848f19e2199c26d8d7705f6) (ReplayFast.packedGroup 6 0xdbc34584c5051e19f425d86611726309c6118b6d122600fc82e87d70f9e22747c09335250618bc5f78599284b00eca12533586820cfc24f951ca62b189433f8007182506be312800706820cf4127825b17f200cc0d7822e8bc3242c48385e1120920fe41f903f092a556a835d10d0d7a1aac81695350b8540b635586bf09fa39225adc00716a219f45ad4c6fa0220dbc1b6836306e20bb412d8b4492272d443458b48898b198434286790d06244c34084c5205a31ba831d50d261d40b633086850cf2418c1a0833f205a548401e950d0dfd40b633086850cf21a0c63090630d020dbc1b89315174e548401e8057091241ac5c8946504b200a481653158cc20d0419f803f2a79418e1b7837117262d24a908057091241ac5f780291f2704844ca4c2d9f0230b2637c68318b113166308c59098a2e245b08b39007e31bc7c0885f28c931be1a0833f185913162628b9318c72d2450bc4b1142d30b6a86891e898b0d0419f82a105c630b459e8b5f09621acc2624c2da0ba1f5c3e7882b1f020c44127825912363e4c5c84a17804a49f2489c91304fa3e4a44bc7290852225c31a49138d021a0c33c86850cc2285c2488c2d1e2a2e4c6068c13096206ec8868c170ace130c42f8f81122530b62488c610d721aac1b18341067e0a8447282e3058e103c3a88065185a30f46318b9b1e3e3e2c2149334985b0cfc19e81bb221a02dc8318c2d1e5a31bca95872f126b24b41da8934985b2e746158c2d1f16159c7c0885f25f5418e5d38b95173b10a4a954a25a0c64bea50bc6610d0a1a0c01a849106820cfc15082e3142e28945ba92bf16c1289645c87cf1f020d041a18a25172e4c5448f4a258f9e3e047c58b9c942f304c5bb8c3d17f2552c5cd4a15807e12c43e2885710c22314a88847292c7258c4b349d1941e27442f88a0c93af285c50a89d71425285e50b8a250f02288250bc787142d34f620987629a6b387469a8d3d02ae3532a53c6b109f91f9e7c087e69a6b05bc69a4e21a94e3882601c02b18054d769ae8e64932b12c44ca54bbaa92365c1548d5ea97314b429480e2a94b00c4404549d991235bc1308d56a8bb3ab46c981591cc148362b18d9e980705e496d920d01f117a62f48a0e95ff05b47564a598296287e00f82a0943b05dc6f44a178efa288a4ebc77b13ad22ce4598a1702f2531250bc8b31805282e37586ed0f55275e5128787142d17965058a1d13ae17944ec4a1d8be22872505c9db1442179c50f45e993a217a450549638bd2258a4b2c5e712c9064e0cd945d032522ce0bb81611165279e4f585e113cd295e52c8a570bce2bfa52bca5714b3177c2f68a58a9271c5c206544d804e13d4a26547b8a2e22d2948c8a1252222d2a36c4b125e93a560128e94a8731a1c2c05403805a40229fbc5630e4e50229d5d2a12a814e5e0c3921883f7012c25981faa7231c0c7e386cd0c7d189e00c917a801f12c40cf88310162003c3ee8f8110be189a9c2cfe70cb14e06a5e82a0a6f30bc414e53598cfa134a9a6c15524314a3689e83d50d821b7c11b47bd86720cec3de526d859646ba10bc569251a4a5a107c029104a209c406900324d9001610b8005041d4d2e38e86008ed34d24762876919bd4d269a48f0d04b2343a9a4c25b04c233a27eec6a51fb94ce635d86b50a654b4e9698330a63f067c734428786e60d94143530d858e0a6a97fc15d0fe2067c00181c31006488296fc4b12a254ade01682b5201146560129195259d4ab687a8861250b158426352798cba195c12585da9c8b036429380271c8949be0bf8842a4d30674a5c525b89fa13842555235804e30ba911c16f09b5236e02288daa41f009ca498872a3871524255519fa6921f4a8cec0d902c203c28b5c2c71e59456608f922a82a70a8400f8152a28314c42979120a25b0ebc15051198196033c7ebc57709a51c7e254871e966b1d6c7eb8b3515d5437601a9542a1831164022916aa16300e41659219214729a40c680d2a11b09648b6503d89da14da7d3c0291f4d409e01a848b00a20212808c2590ed30994776475b8eb61da245dc02b27ed0ae625b88ba84d70ae4135424d85ee09327fac1b520613f0616492de9f3b15a4a014b1182be483a562c6651589214e4298b108b5b16b408b4f93807640f25d4c17117512f560dd8bd498c3001c6304f9182c64232059c4b301653cae31292849e53023c8ac4f23804e428a78dc02724b53bd60bf930c9da31eec3e54ec98dee4ce274ad0d52559391627a8deb248251326f5c561218111ae01a85bb04fa11ac1189011209535de87a886125d933c687a886116392abe013856102422aba61ac0c31f3930ce3e191029863009494d901a985f12bca1c4bc990aa5272247d12d1f1507ee32e865705c617147fa4125a00a4ed2038c0711e4604946bb848f270101c62478f1f1bd612c40928d7700e22f2478d81fb1e52481424b93951e563b4401582b525864bd493f87cf1d2a19b43348f811dea3cb47c582e30d3107ee6f58bc91e36012c2478f1f096204946bb8c2f0abe15bc74a81fb109a4a8472241fb891e3c7c0388c2f0ade3a542b68f2d0abe37ac5e48f1b009612c40928d77186a30c427d84f900564a8472281830a5a480c2ac8f2b0e6a16d433286c11da249fc0fd85af05460abc9ac8ef4985f37ac5e48f1b091e3c7c25881251aee)) (q (ReplayFast.packedGroup 6 0x1af601f8fb68d57266c00a847e8c57011430ad39f00c108ae2b3822a8bc3124c23445a38a4e059c2b0808b08b212fc43090f520f2129c04b862b281116861308e8088371e4c963440d8e3a051c20643f78826439a1cfd42f130d0d3e20d9186850b1b2c1e6834e84e71b441cf414587ee21420a1c14303590446088861481c7138c0a280e28107484c2df91b30aa64eb2040c4ed254d013e040804f009a0a12040c081010609cc7bf44c581b21fc2228c34d15910f069a887ce87630ad42d1437183b22ba21b6c0d928990d0e1a693d686831d6c59b8af0867b1aac56740a197ae0282176c0bd14d10b66458905c845f220443d85a0835f1f547dc8dea81430bb4a9380a105da131435e86ab06de0d8c1a0833f035e31845ad8c790d161a1c613828f0e0a099416c85c30542192c2f084cf259906bea4a80a105da1314330836f06c60d0419f828f035e08bc6118b5718be2e7c01f84b105b231bc83142d9867a41c2117c1af06c60dbc05084c5051e0bb433086bd0d5608bc1b882d9284a54d463785c312090b6633082ed014206bc262822f06e21a7c1b1836f051e0cfc19e826511ea23e447d834306da0b6478f83b5078223f43d3890c86db1af435585c306da2fe21a1c2650d7a1aaca9a85c30686531448243718d721aac19f833d182606ec7e98fd50316305c3ab8c070e5e24b486783b0845f0d0419f822f1692304c59e8b92845f0d8c1b7828f067a41c41b1836f051e1af4355833f067a31bc2e18fcb2a4200f4117837117f2167c7db8a3b148a29343e287cb013e400441589d50c6a0c541df872108420ff478f4371aa4239249a1803d18de1aac1b18709068653145c88a6b14ee3edc28992b286870d0419f8b3c845f2d44a9486fe835f028426282ed0d7a1aac34381af045e133ca9a8370845f0d8c1b7828f0d7a1aac11783432606170c5f7891106db167c48243439e2a1ae4355836d06c60cfc19e84510ea2301c39489352a5508be1b186ab0e0a0dbc14786b906da0cf41a1930308a21d441178265121623e447e890d079a1afe3bf8f2c86871af4355836f18de170c2f085db090e23fa0d7c1af05da1a1c26286bd0d56308c62386bf06864c0c2e187e3890e3f2a1a1c6b90d560d0a35fc4c505da133ca9a86bd0d560dc62e18fca86871d44411422f96be2e745a541af88de02841b782ed06e2015ca9040a185da1afc0d782ed098a1984050822f292a2e4a117c33f068212cca86822e81434c54630951900621af435c86ab181a311c61e80b90d124ff40dd8c4f0b862fd488680a10b3e31043a78c2b0e562582117cf8b1f02217c2609495182506be1769519098a19841a18913045e18940038c5f187a54a40d7804b2a8d08bea8c803106820cf46308a19016e06ec5ea8c3d2a52012c2598f8b16724c3c3f1824f105608bc86b941894335464018833f14320194a9490cf168a00f481b4b45a5922ce662f952917f2096c9874a198d7a1aac7e993030322170c816491385da1afe25b86be90470bec1b1836d08a231f45ce8c368d7f1aac35f882286870bb426286ab0d7e0d0c5cd84b7104712549f9883f09f90d0e0dd80070c4a41aa176c4c50cc20bb4411891316720d0c5cd83d329fe2e5a1e9c4af28a10d0e33084c505da208c4898b390686286462f952911ca0f4c61e88371f8a2fe21e9c66106820cf402584b31f164c3c3ee87e3049e06bc12d90f5200220ac6308bf9062600cc1608235012e3c7c2cc83d30c69286633084c505da208c4898a1916730d0c5bb8b8316c212c4a9492bf16ea2ce4433882b062220dc5b44b398c52001a489c2ed098a0d0419f891316ee2ce45c18b61000e2cf6a868ac49227208c17684c50cc2244c0038b5b168a317a489c82305da1314330891318be54a47e18b50922713144118341067e244c5ab8b9f1ff200fc61687ce92271984262882306c60dbc17d828f12262cf450cd5290001244e7fc8025201a1f5c93e94c5112f2274960482385da1984411949518262e4c6318b6c90470bb4330949506820cfc6098b9329fe3034a8692be85db19841a0833f0d1619f4176882317262db444b90e10c960a8244bcc27181a00ac04a87cf1f021f5c44e804b266a18bc2cc84a090470bb4343867d0d161314330836f06c6244c44b824f0512208c1b1836f0512093c1a0833f0542239416082e31e422ea40b58bce90470d0419f834317122d845b38431062a208c15088371f020b8c7c58b74912f1984262867d0d0e0bb44898c7506820cf45c38033045e08d42cc8b9506820cfc1a182a1106e0b04171889717d2313c79695171f15225e44b8c2b179e3e2c93b8a18972b0d0419f8ba705420b04171889717292e1e262867d05da1aac35e8b86922712dc35e86ab12262e1e2e184a096d3096c5b44913818a00cc35586bf092a119c7e784fc85db1a1c33e868b098a198448982ed170e31e45ad8b45aa523f0a176c36306de0a3c1b68371297a4a1c1768b3916be54a47e28897168a2d2c16088e4a50f0d0419f9287173e51945b0528786820cfc9438b831ff21f5c3e7889d1f0254043175287807e0d0419f82652a1a4c3c188849f250e2092a5ed4bd284b16641b7836d06c60dc4176859f284a2d12a80c49f2a1a230aa62c599173e167ca128b90a97b31c42cc859f284a0d0419f8b6928cb54347e1491386c6) (q (ReplayFast.packedGroup 6 0x15b45914b458cda0abc93e49df9f8e4e9423649178962157c73588c593c2401497d46b1806a125c50384670b4e16dc27c8fe9264a15622d8c5b123790f960af802b02ee1ac471992051c8e19cc46282a3054e0f9471248c5a8ea36a2358c15502be2eec015881905924f8c31280070d62025487a886117821d34312800717a215642af93470cc2130c459c4b11b611ac62df874d054e2eac5e884ab0ab64d1c27c92510c9b1934358481982be38ea358c3ab0e3d0df60bc837d02be39821bec15f020a32f40b5815f2782387a082c17702be00ac0908bcf10322f8c08284ad06fa245c1718a3f22620b04719437d807e2f12082c059179e20640fc815502ee057c015816b1c3e2eec09088b3020a2f8c4ef803b06fa44ac2bb8bef118a1f0c5a288552a461ac45fc85af08ba3fa42ab4bf9a256481c8d646b18b8a4b3c9a78e3486fb0df41bd86b117eb015c8af4befa25643ac26985af014246b4378837d06d61bac09889a293bf016404884b513be121c875912b019244642d780a117ce3fa498e4be78de21bbc23e4be3858a0f9240ccbbb02aa05dc0af816b1c3e22cc5e78105005620645f18577096a121c9ac4be38aee048446287c31f022f8c7c58bc100e20b8c3a682c90536522ca2c84fb194d2f8e5d98e41176a1d34164948b17a34f24322481982ee057c0b58e1f11662eec5e78105007e20645e2d103168b00ac3e290f513c239aa40cc02b024215dc40c8e2d168a4d3c71f4819918a1f1487a8bc50e0a38fc40c8e6e978b3bb440c8e22820b00fc090802b1e3e041415d82c1059238dc7148e5d13c209648cf4105807e04845e881051c522f1415a93f11cb92f4601f812107ca397408282af226638da40cc69b092620625e7c15f1b612ef615781049777057c0bc8e609167057c0bc8091179622cc5dd8bbd17c60b548d786931cc619bc7334bbd82be05e45e58e39179e36ba5ddc15f179605e4015809126ba2ef45dd88b302d6387c0aa8be70cd219b43328e671c72398c22182711c9a36bc2578bef2012157c5e84bef856a44cc7154be782be2f2c0bc8be380563e4c6d745d1801615622cbc5290a56448423284fb09523fa42e88597003a12025e8c0950f9e3e04258803f28fa45e40584bcf824200ac2848995060251f25e5c12102be00ac5e5947d1b61045e89591271fd216bc08b4bcb82be05dc5e582a3179e0ad40388bd11b6a4fc46d34bd1824200ac4ca8661268e39aa5e7ce2d147e44cca2f8da697970a8c8ee82af00e22f2c7178b71268e38c4330867920ce3bb49918862979728fc1718509169636d25e2ce37054e38a25d4c743059225225a2c2b5005a02543e990030b3e09845a24235871a0e5411a4b9d857e4fba316c4a50c5910561658645006e484c58181f9208a0fac20a4b97830a0b4c90b441186e60d9414741b1882206c25cac1811f810f9e1f38644972719f49c84b91896202c43f2936c971f41e495a853a97130b5c0544b87823e14825bac029185d02263428283018602225b6c4ed27192da615f91fc96cf13942994b61a236190a5afd2670fca4da25adc1351c910d4e01d913d06a5123e132903888f342ec97d434981b2004a121c6731d7100f615382af0556090c0388e81007a0d24247847896af0384a39448f82be00cc823827d1d721284754867305024f2c7514349855e090c66a82a3055601c41538e81007a0d247518045091e00ec9cd90471d52093c80590fb06021f0c7c0891f1b8d0d261a4848f85f628fc01d94292572411a01ec2af04860aac03882a71d0206bc5f18be7054600f401d939b227a3ae45ab8cd5091e3a8c5a4899a891f43a43e18f81091e371a5abc49508ce2d262708fb488f3280c70f403d854e0abc1218e811d5211e435d86a90b7600f475c4479855e090c1558071054e3a040d78be317ce44f20d7c3ab219900f633981f9007a3ac40d7847929ca3a8a23cc83719aa40346e341af9d62038470f8e210a4e06bc45d403d8ce600ec5f18be71fd213e4233803d01c2387c0af88bb05021f4c751900326ea42ac66a403d89d6008427f803d08f23a8c2578def1141090e12182a70b7e39fa43cc4cb099e256a121c2a30c8a0a8c15382ab16922d5c73e82430e421d0c7418b5b162e21e470f4b5b96ae0a9c15182ab1692090c73e87431d0623945e587490e4200ac0bc88791c3e0ea414f801f03fe51cc0ce82e301261f3c7c08db91f5e02d42588e7a90f305e401585270ac621e25abc2a3054e0aac1218b4b9ae20f92121ce770486191220ac237071e0d6636c835884870bec5e881f9223628fc581841503f223948f8803b178a08dc320838f0c22090c5c7828e969319149f186411cee28fc0fc911b0a5a194425543e5960607e42df803b07c92d167bb800920a92cf69a887c321512ce637b8a7a8bb32a5c8798a5a80ab01542ec8480966f19f432e4af1a17612f2567c2e324bd2b2633983d294ef217c7c093a094d74e0c2604a4d8dae291627084fc947712249f98a1989123e3c5b9805323552586336927e926b158480447a781721e9a097c101025d24b624b9394922705dc61c49118172207a458d039259213044ca825104ba217c7c080b10816525a43dc66526e521461c4910e904719fc95147f1805a47547d247a794d2546c7e94705856a417237fc4a10b222caa368d0e726bd) (ReplayFast.packedGroup 6 0x91612285ff10953c8604980710fa60d341378ef78fd6505a55dc66f20dd25268b490208f9b1b6c86445b18a4e22b22b5cf050ad215ac6b68173005a024c3e990f5210a400c430902b29ee4a5c2768ceb26ea508a2b5cf050b6222744a48f050ad2485c55d856b02aa13b4675902b0f9a53da4a4c2a305960b1c78980710cca167ca2345b18f96219ca7b929719d6122ca11456b9e0a122ca1184971e22485c2d88abb02aa3c4c276856b042e3c54390894895773c142b49217036a14d47248ef719d616c46f08f130afe4b7c8d985bd1c763b1c0c2807106ba13d41a68aba9def29a40da805901a5253e1a69417299916c653480bb1e0a15a46f09217129e4b7c4308e3b20f2061403884f529b515ae0b7856b10c208aa2b5d0790ad6497429c85b11e26149c0388e3b16870b7c5a149339aca127497c476d89da350a07cc2c700e103ce3b6877312d9000e07c800301e520c602584b31062000c91348eb82d615bc9e2440f926623ac1df892886af0e3c11283568707103c826430d880a0e0c1864ea994aa296c2bc869e9ce7167ca65936894ff12bc53f4e719602212c5824e478056391a733d2af190d393625088b307f5391e03680989c8b12cc02392671f16068c8874e339e0216d47604b6b96d638c63328b5f25224afc07f8e3094b30ea40c08a589c63102c8874defa0223c446d5c26504c23b1a6bac4450f6518ae012862a9ae30acc0384c7f82fe053263ed40d1c3d1e7694c8e2c88a7104c1cc879d08a531e66608d1119aa4b7c6574327864e3ff2637c18529f90e6e03b839a98c70ab475a4c5f86d20de41474c2f9a9a1cbc6a4426f805e30ba09fc159027d07260c7826e828707240a1469385aa1a4a576c77715d9313e0b18e4498571d946154b4b85b62d2a623c4b726b10fee24a83fa881b0f84206405589720152620c019238102ce01280b2986f12ec7954b8b89722e2a617c2b11ee930b6015903488d7125c2354aed8cc22bb2615c4bb2051309e01393ce916f0a9445b4c23858e2b7260bc0bf20c10a161c082849827009482e90f5016530368f28f8a980f46c42e54bf982e21f625f7d32110c6400c8ba4bcf8ad209a25e3c00d04192f168cd92be8a37146c28e8a70941331fc992413f801a00247be8f81027d280650483b5079a280235bc6a90d6d2f0629381631bd52eee1d482c925c12cde25b8b36827f067c09f4bb58cde3c5248bd02f197510ce48b816d08652a7e25b824b8496212c32b4a258506186a50fd3f31f9613b42cc903b0a7920ee80090790ace1c9ca42915c86bf1624441883b06be1d724c5c7130d9a1e4c3a8495183f20b049984917a80a10cc0bd8d4c91af1c5c3ab48bd9316146c28f8a9e89d73a242b08e86821f13e42759375021d10ce219816b02de35d2219d4051a91037602680dc861b1e0c186843291674ef48b3489789724bca1cac55314c10c761ca831d089d1f663ec80968fcf156409a4151943e05423a5c9fd0fce48aa368cd470cda354a125c6570496197234cc5bf0c8109fe01688bc84d312c413f84c28477101411d838304d1174633c86568b6315aca544417855601c21ffc42702e23efa1fdc03508cd0f962b38a2522fd0df62998fb4859b0b6c9f14105896252b2036c15f020a01b465e427796462c943bf8ade84df15e49a9426b8d1a16c2094c00b095501b61be806d02be3962056c6af224d01b60af8bc102d6057c70f83e5018604a48c6815502ee2eec17d9523112e01b4056807108821d2c77b82cd03ca1534381819d04d6245c7398db71ce22d7c72a426b92a203ac46b412982ee01c40af8bc107ca05ac0af8e1f08820beca91827707fe01b40bb8bbb02aa225c0568129006a030c7bf826f150a0b34245841707f6394c72885b504d6389a1fdc15f0056012c73583fb24fa4b241519478882f36d46d985b504d636921ffc035096212bc5c68dab09162a1213bc17702be01c4459816b02be387c1f28155177600ac036874b025609da166c035092e1ac42a6846684ef030c2e8809521ea218413b835b05760b321fdc6690cca39c2166c43907fe0fec19784170cc24d140f542778872030c13b82cd0d31174621c80c30546174413b869985ea0ca22e8c35b074e0fea056c74500e101b60aa817702be05ac70f8bbb07ca1b4405680c30af207ac2ae94c309f6553c0368699083e4aea056c15f1cda05dc0af816b1c3e0f94368802b015a1742368c44100e102b60aa817702be05ac70f8bbb07ca0beca91889700561bac2b686d1015a19bc3349455006a125c04446d1a3e60a8ca0380708ba31b442e849178dee39a2368c0c3122e0a0c3428331222e1b4248bc56d1fce245c263886121ea02541519378922f19bc73445d1818625c43ad86850ba239a244bc82300e1174637b897112da1db449f43e590320f945dd815f005605dc0aa85d1122e157c5038599112e39aa5d9d2e72415225e33682af13c2231444b87d6922f245c0038071178e1ac248bc66d055e49fc2488e4117662ed435845d190320f941be815f005605dc48b8071177605ac0af8e1f0af205543a285d08d5f4dd427c84fb279601442458035095214ac5f391610d5e1b0248bc69f122d2eae2b68b1c922f245c6da866d055e27845a287d7093e12bc44e862f0b324f2c7274917806a277c2588917168a39bc73986730dee)))) (q (q (ReplayFast.packedGroup 6 0x465c22a858506ba01c473f8eb7069a10a42b68ab2874b4da42cf825b1f1d02ae8f7885e80231b540088e851b763a2422c84af009631f429382c7242e055406c90351daa39d2008c6d50976034c1d28dbf208a3a74751866d17a612c401881bb058e503490b8e1f02aa418c75080111cf241fc86781af12a207e417c83e30dfa445411b802101be44f2008c2a9005e167c12d8011206a0024108880b101e3df4413918b01560c42008c0110946535410850638a4e12c483150459d5a012c22c84b1208a19b4163940d1c3e10b481a8e7ea0c7125c9f984ed20c3158423c5045858e503490b8e1f02aa03647c885271daa00bc7404dbf9b7e370463e8dc71f9f19b425786239f9e13021d2c3b3006253f40aa81851c3e44147568e9f0a4e48143129045095e0e9498384c10cea3aea1d2c4590a4e023c430885f0fe6129c42a904323164b3c20487110b1a0e943115045895e37146e486730ace2bc627a8af0a06b00bc7c84fcf90c241e45e04cff99fe410a36ac6d51d153dd60bd80708dab1b547ba866d1d693dd67568dc31d6a14de25884c110c241e4800807118c61cbc8728635094a166472484ed206214da74cca7727691b5625d80d31d3e48146e18e9910c2217c4068f811f160b8c92f8fe103e201c47ba86d51cfd3dd69028eb29e4f2a0c03d8a328dab0a9436a4e99a60e3aca74bcf811c43217c9da42438cda090a5e4c8a110c2217c83c853d179214ea5f0c031032e4862435d34b053d215e01c932e8ff3167c12d8f748fe3158466746d584b600bca1a46d18fd220348b2468d8d1a46f21a1c8730fd6000a030ce9f0daa0d0c94a80611d65195656e937880c30d0c36a80291d3e01843688d4e8c4f02341a4c4af01fb0f6c976406181fa018474f86d506920f86169862710110d263428029008a116415e917b05e24de40f880192656387c56e808f0cb217149e3834910ad018607e868506861b540148e9f00c20b4c5cb92171c3e023c8bd937903e20f84a48824f01b243021edc029008a11641ed4061a52a00a402284af08b201840468ead0caa0f6e42f833b07b5195681884be87b7217c3fc88550dce4f1a030c0390d0a00a402284af1b8236f439782b325da2184431909b2006018415e82f126f2491c12783a302aa0f6c195439385a620221a1c6d501fa3a7c25783430caa21ac3f88d531d723e94130928b2402400c805815505460ac443186610cde01c425f8ebd0abe1d14221839328851fc6435865506861b5407e8e9f1a9e19fc9518be11c421fc47594e2185460ac45b88e971e5a19bc9b94be19b8a36f4158920090d70d0c36a802901fa3a7c02c84bb10d6354c0668dc729c2354c15182b126f251fc03883a9049e4b4470f4655868603f474f8be10caa354c75c928b1d321a5c71046558daa03f474f8059097619fc0668d4f1e4e3acc7d2826126e648043e1862b0cde0a8c48f86430caa0cbc3cc8eb69e4f3714130928b20163c9c33786931b912f8636a8e9f095e17744358be097d7154c5f2c49b27e50d0e5f286d501fa3a7c02282bd27aa00e4014921710124cac0aa80711c3e03641a14be58daa03f474f8eb5005212bc16b93ef0cfe3ab46e18beb25d92f865f28be11d62371c97687f9811a00a402284af08b2218442f88631f0221548018f8b24ce4f1c96c80610482102c07f825d100e20e43fc88870b9616342538527034d2fae022885f10c64d4448f900309524d7c3898061049e2faa741c2d7235d2fae19587991a790e4e1c984008dab1b5473f441388261e64963491f808a3e0442a891f28764f1a435d1c701f91b5689980fc8da34a6c96142638a5213e436a40fd9d16098c33680fd1d6913ae03992ca81fb03f474543d9854a0c4e214831481fb3a7c1898259005203f4a98922d0cc219d41ec85b31d650f668de8eb6862703f474f83131cea0f646a380250b7e0b3494d8071084705dc80d43d9810639d2189c0271d3e03f402c81bb097654c47e786610cea0c4c2df91b323e244ac27c849b0b5246f431f8beb23bd0c4e18987411d050c4e33088e31dd9098e7e78e9e81fb3a7c25784bb10d640d407e802904c6351c74782b509d64022131c02923920964368922c81fb03f46a392af1d1103f675a92cb10c243d47fc8d45004e00ec965886121ea3fe45b284af10be215496c88632006219c415909b200219b44e786e7008a54c4916805f1aa2093c129826301fa16ec0fc9047214a08cc6a48c2f068a0a8c31a888d110e20e42118313080e0f6281ac86b1d3e40d47458029095e3e9c12c9003245a218c3369437097d40d681a8e7500b240ee25d952ca06b3a7c435805909763f3c336952d1d012f0e8018bc290d73a7c435903511b7009c2b088daa06b35347448025007a5382435ce9f10d649b474580292a623aca435ce9f206a40eca998059097621ac73a503b80b212ec4358eeca06b2b6c73f48db8242236a816c2cb1c9213b490b864502aa53a2802d3891f4d3f3e022807311413f0e0be90fc9f831cbc318907328953efe3f480ee916300fc258802911613e8e2e784ab0a5614a47f4912109f639227c7c86110ce4004406882b1eeb18d400283cd06293cae354853291bf0d7415281be882b16fc20a486b85ba47c48d7849a9053033446f438f90d620a219dc33906761ed21adc6df071e0d6a2ffc3f51f45) (ReplayFast.packedGroup 6 0x39242a98fd292a702e4885480f8fd6203c0de423b84764f92479c0d7023e5342201c403140d1f9601489528d2b01c41ae816d13e510ae03880d729a10c8625d90b084771f944fe4217884e131c7fb940e83430a9454741038d2a3c54215807081f3481464f400f802212ec08180f9042e012c4798bbf0ad2003c6b08b751ef634fc2bf82f10d2e2e446498b7f16f601c40d082b31b36125c55682fb0506125c52a8947152608ec1908ad49ef735845ba84bb01a215fc6498d9b0ad2125c4a34bef85760ea47bd4bbf820603e46c948f3820603e46ce4403875e44820a9d2671f1606741718152842f040c07c8d2c82b71a044a540f98022100c0ad88f3177e03e410b8bef1f3e3c4210bc01125be39a207cc0110806056c4798bbf1f1212bc24b93f309da085c24b93f3140e166496f87a71c7613b42b484af0cda451c97d82a910c24e8c0aa80f9242d3e2696f8e2d17de3e7c7634bef895e451c4a74bbf91e600440ad8403177e2fbc7c48f8f095e451ca068dec9f133e247c7cf9f1bc53e262b484af25f6218483c904497df004424b8bef27e613b42578217a81a01c43978175042d2fbe24b93f309da281c2cc84af17de1e9c6f04bef8ad219b497d82a910c205bc9d14bbf802212bc7768bbf17de3e7c6e54befa28e2bfa5dfc49727e613b42b48da502ba149c23c87a71b952bfea068dcc91e7056c20180111c223bbc7b4849711e615a49f984ed1cd627f4927941495132efc8a049cb90c221a483c87e9100a14fc00183cd038d23cea06887c82b7100c0088e071ebe3d847cf8f0b1dd2281c2db866d05522fbc0ad940d00e20d7457f834d12522a2404f89f682b706b4730819f11e628ac04f82c71396056c0384bef8cda166425786811ec64fec97d886110be40047c0863513fa1ca4730894fa81a01c2474cf8110be41d20dec02f054a06f2387c00d2999100e00884030e1e2fbc6708d1711d212ec498893990fa0042498cb97030a034c7e948e98096003c65e487d80e205d43f7c34d0ad213d408f902b0fde000a387c01108063fcc65546fb9936503465145878e5e41b2238c6e70dd211c2201c0111dd22dd468641bd82da253a099c4272859040e0818133240a49646cd4133802206f408184030266471c081440380223a0c7f98d1487d30554276870e837b040c6c98e831ebd06de8778ca8820700447c4887d020648146cd4103820604ce7768b751929040e25d80d50ad219e48d788e31f1e0ecc3a183f507d20fc41fc8587124e256449c893111d206f420181b711a223c40818fff0266256c37d89029f1f19e44718721095e01c40ba84f5042d21f600884af10fa00c4902929710c241e47c794fd030a4114025931f172141165e08db29f1f3c440088071095e4a5c43488050ad23ab243ec0110ad212ec7c7849b10f93e3e00884af0cf200e42d991af11c611b416f872109da085c0ba80709f13364c7c492051ebd3e2600884bb24da0a2c3b4849b0ade15fc52a4ead884e503a5ecc02f22b121f606995048d2b109c34a470f8e42085a2d1d07902ba149c235870f0a7511ae047927a832721f4235401180223a7a030c67f0b4500460309133032600446a78bd91d6639fc2da8eb49b830afc17891e3053a2dc4124938497b3018400881931a9e19fc73f82bf05e2478c8fa829d0c8607c412485990cb210647f392750f320cac1278f7711db0ac403845a385aa1ce43214243895e24d20c9c061226601843428243092e0a0ca4c9205006a4114257801103763ad42e785a32042119c2db84f91fd2448473f92c30f9e3e046e1804b24ce06745ec82f10d2e44b41d7801f032605422d1c5a31cfe00b496188ed21ea14dc75645a3895e0a8c15a82b726f239f473b83a90b46387a476c4af126a3702414c1951051238647694d911c13dce1d5829c80c301847454bd9a756387a3f8c2c5235d01868228061007a0f4c3398eb285d719d493f406180c24814822803d05d63ad2030d04500c21fc466986731ee51fc63f88f8f19a91fc62d9802b0cf200f4257927f201219d45ec87f0952b091432d43918b76518a175c66d07a504be01a84970b7609f47c493e12a9a2a541c8812e80eb10d403a82ea9f13125c7c450458022353a7c7c66d1ee700f41e94ef3812e47bc3e74dbf895e4bb264ec673178931f6779921c97b346f466b4bd38cca3dca251c1f122f50046008914f1d3e3a2c0088a690596128c7e98191058600e49308e1f1d6a370c0388e7f095e055433684c110c2217c06c834d005e1fa442a80ef294203da541c35d1249128e008914f094514de43093b48947004453482c71b86128c5418ead1d1619b429b4a8389463ad23f3d1331cf9128e251803100224702251c01100c232746658ccf229e3f4c0aa8a692372335425182c71991128e663872f0cda4ed45e48861094a400487243a589f616dc72443338cca4da42cf94408023004405c824380c23342008ce8b002212ec0698031265e3a7c00884bb01a6370c02584a3074a0e2c1218332874b12ec0698011094639fc0388c630fce090c75983a51d691f9e25d80d30022128c0388c631cfe12bc0dd85cf092e281c9f985990b6e13e41ae8eb50cda13045ec88611fd244841a6900115062ae431a809f0d021c842c287e68dab1b4443044a38062128c16e918f2425128e25d82cb16e2)) (q (ReplayFast.packedGroup 6 0x203401c80d904b6058c711802f0fe6410c1d1808f2a66168c7c88ca28b474c1c430867308b2012c95f801305c645ca073c537260e217c7c084af08de168c61480e7238a1e760088da500961e72073d30710ce1eec43090790ce611bc12d91c5002215a40b78be1205a16642fc80e7220a1bdc6db40e784b600bc9838869100a2184406867308b2023402592bf05c6497c0f882110426004c17f80e7038d168ea99930710c220343f484bb0072168c659825b17fe32dc802d3c31f12034a5ffc02f02f60a941a68bc71c45168ea99930710be3e0443087f320860e8c2d182cb053a0b8c7c58c9e8b474c1c43087f302c60cdc22c84af01b200e4312953310ce1eec40687e920f219cc237802f04b62ffc7119005002215a4a0a84ed09e213dc72485990bf217cc37185c70b4540167c48ca29c470a941a6916497ff12bc22c804b1c4114de048846f066214dc80280b7257a01c46148e2317fe38f2541ca07092e2a0a802cc29196a2abc6d34fff80e23e460c595449f1f05ec26d8cb49f13062ca7e4e2185963e4229bc09108de0cc429b8c291c423e2405b92bd1b4a36cc5ff8da89f13369464d87e51b69388661485371c4248146d94e21985214dc6d284af200a326a614c4af10691b7636e8e48906b15846148bc08b1b0d3436887c48a6f024423783310a6e163441a80b7257a3e247108e2e9f1312bc33684c1016e29a41518861200241e495e86109c4339bc0388bff940e125c1a68a838b6e2a0a5e4d00102f61cbc87284a5179120d65578cbc8b1b02442378331238a14dc16591af1dda32fc017825917fe40e229bc5371f9e12bc22c87f308d6410c3888e211f0221547c592cf05ca16342e5888310693dee05b90929da71cbc19943e787d60f9a603c1f916c10ce665e92591cd507ce257802922ee09647cc87c50f86184c19c81f503e620347c08855000a3e2c96c93c7068e0b9c37480ff180d23a64fe867311d13a663398b9184b64cbc5c880709bc70b2c6208b6097ff19847d985991f4e09643e18f811f160b8c180925f03e23e62567cf8103e22b3c7c54be596ea01c25dfc8271056400c43393691dd63e946884bbba63250cc7754b9188a64c625bac5690cca056a56acdcb19424a546f24aad854a01c2549d41514ef13b45f2442d91e610b2512d369252a21844338cef2002203441587f891e719943398f0e911b0bc49bc8add0cb121fe33989088f8302349da83db1ddd1b1e6f28caf1f4e375a30bc66d08591846336861100e213b439794f88c2319b42b080710c1b1cbca4290e48b13157c3e04453a0b641d21f4c045004e046c47990ec8663003c1f4822f14ee366a117c00f07d2366c00783e91926003c00883e9144a16242dd84bb019a4c8442f8f8110aa3e2c9e382e30b8a08bc3428279123e185c1988ed308a508be0088a252642217c42a8589278e003c1f482010c1a16ec25d80cd0ad235b42bf866d045e2562306d32110be47bc6ce45898022289425792970022003c1f48863200621fa117c94712ae1834308858912b6240c363822f111929de89984bb01a204ba512c00f1b260fa65128e992266004451283e9095e4a5c43087f320760e2c53b91471bc529de86788431bda0e8c0c290431b6528961f48a25226610b43368f0a944b0044704838b246a32a238fc56f1d590fa600883e90e3e27ce2578a77252d1c7e7af8adb1ec10fa6257801113e61c7c70a92130b7e46cc1f493ac8e3f15a42578adb097e218c801871e93e7382c56d8e0891e74254915415b82b60204a6d40ab81564a5a43fd0ef19011c7e1c590ef195d18b643f8d9a8b0f05d497b415b8e5e18b42c3400f8806366c008856f095e003c201871f097e218c42d885f10aa35845ba8c93006a125c23384ed1a5a4b3c2e2811f0a421bcc0ad86851449056e25d80d11ada251c336815b0b09220669689fd1a7d1c7e6cd856f09761c7c43fcc93240a367238fc059024603346ce85b3025a1a342c288d0885714b421546c585924f8a215c1891775100e0078011037612ec215855308064f945ba886110be1fa47c089fd24ce067438f8f9f27ca21a4402856f00721b1478888659d5a1ff699780708d8b4f9442f8f8124ce06744fe83a5092e281c9f985990b4e13b427c86c5183e1ff471d46c5a7ca217c7c08f8b10aa4b3c12088b50a021ba4431885b10c240042b7804b011a116433682a90c5e18d430f86210b962204017811f06761484362887e8ffb1b041d7940a8e3f32f40c389310eb223cc038440383763bb49f28bff10be218c7c0900313fa499c716819d030e1d64a0580e122ea100c67045539baa154c70780110ade12bc25f8869100a21843f4849727e613b42b7802f023e48ac6d8818712a6378434acead129d154e0088dd516ea32aa215c4af002206ec25d89f31526154c7b48c77074a10ac68b8497140e4fcc2d384ed09f200bc08f8fe90d821d2c73584ab030e1c7c34a442b80b200a4091883323061f140ce819f1cd61fa40c3893108561d622a9c0110ade00e425784bb0aa6534c0388aad1a2a496478882a5005e047c756834d0ffe1ff484087e9101a3e0443294d11f16131c006830504192ab602c80290246126c8c1931f025a061ca1e471f8d624c941d685850ebe1c7a549ceed0aa63bba4f9ce0f1c22154e25d86791d0616cc90288e301a6) (q (ReplayFast.packedGroup 6 0x168e11d8de086430c840db4083834a06d40db8091097611bc00780370106207c05c85a3047632bc70a83e90b7642722d1c81f0172191c88f4083834a06d42378091001e00dc09981b701063c5c1c585bb1a2e11b427683e8834b06dc2378011031a210c23780111ffe06dc23780112222443409984bb034a42c46f241a588de00440db9111221a04cc02580d902c206946768ecb004e0d342d141a5a2224434190413388de06940088133095e19b42608869100a06dc38f80390ff904ce23781a5002206dc0998605265a01c421386168dfb0bec81d4617836e4cb4038804508de004408d90ed02da1f24840856f038d04ce23781a5002206dc0998605265a020c0388cc1071639bc10bc673042d181601c813308de069400881b70122100c3398605172238ba302c1a508de02442018039036e534c339846f034a004403882178ade085a0d0cff71d5904ce0d2846f002206dc0d0932d00e212bc08f856f1ab204ca0d0c46f034a0044048840311d2384423781a5002206dc01c94d305960bec25d8b711baa01c408184550b0a15bc0d041a5834a185c37e41a5836e1bf48868cbd031a210c886818d1f22485c1518039095e19b426088671056218440687e92002069464f8ca3005e03643fc8161069a32b407b83a509da0d7472493f30c0a27da0d2c08f095e19b4260885f10aa3e04433882b10c220343f4900110d2116402592c924ce4b3c17282e7034a036467082570ff201c212bc6e7005e1ed43de81f50b96221c41c834b04ae001418a8599070a11b43cec4ed01e91bf63ce8e6b0dfa06da3cec1b7031a210c01c86fd01b23e4403881610f3a039c777479da21a345a37ed10d05f60c82218c67520cd0cde9a38b60836f037c19b81b708621e9c785443181be3984237833700220244198843126d2217c7c089fd01be381a218c0df1cc211bc19b801101220cc4474803901be382c90c819702ae2ea47068abb086215cc4348805217906de048846f066e0cc400880df0dfa4da4332885f10c63e0480181b713fa401c65d46fd81be398437e846f066e004401c80df1e16491c0cb879d012211bc19880111a2232a434989fd1a263e0442f8aba8f3b3fec70346fd85f60cdc25d952d066e0bec06f803909761bf4388c2c701a629a237ec09108de0cc42ee82fb0ed219cc0088197243201c45df8bba866f0cdc05b8a690586037c7748609066e02dc90a818b01be12bc10086fd1c860d345418e630c52167c430880d116e453c71c46fd8c120cdc05b92150316055406f80d90dfa3e7c017820114d20a8c2578071069a2a0c78686290b3e218442f87e9101a215407b80ef299a14449df46fd81b2182419b80b7242a062c0aa84af0cda1304430885f0fd2203442a8071005e00e41a68e2301ee03bc12781150a2253b403f4609866e037c05b8a6905963d8219bd153066d168e8818121212d0cde19b80df0b4638e430b8cba8b47037c19b85a30c123c2c30bc04509d518262578ce919be19b4260885f1f024e8465445a39f2200bc2d187e500e205841a68ddf01b217ce0908fbf1429168e6b8802f040203642578ce919de19b45128161069a130468788610fd203dc07784ed1c924fcc2db86050c120d7428e8ac6866f454c01c80df066e39947c4831b9c8638e401c8be305960c6c715919705161da446f458d86ba28ca19bc33701be3d8219cc86b09550cde06c803901be3e245f1921902aa0cdc6ef8dd31952039c6f4433786361da406c808f1dd200bc686916d21822b3c3e1431b80720b2c8cb85b308da3ecc32281352399039e12c8fa7054a163206fc09108de037c073831b00220cc43d3833706721994257929710be21547c08861101a0bec7f98b3f1682326c95f92cf05c6172483f917b1c8a32cc0f8825f069600bc2cf821286733fcc660433781be0c6c257846f00224a5c430907901220cc42ee85690f4e12ec549431ba2a6037a089c2f11e51039e06f846f01ce46dc0088ff30c4a0ce2073c0df05ae12bc2378527236e29a490b801102aa15a494b88610fe62e3c18d8cfe81bf039c2f980df0e2238ec25785a310c20cdc26040df8be6039c983885f1f02185c3ce81bb1086065c81d93a1171a01364a881af108607e4161803720fe1bf486782f7069e0134080811102260f8c06f913d046d1e76983885f1f0254cc1618a69016e4e8464d471197c6039a30bc0e70be64c1c2d188608be7039c048846f066217cc6148e3d0a6e0e2c7c780708be730a45f182c30a6e29a490b80b702aa1c4430b85f28e23330403884db82f6136a2f9c4db1935168e3f991888a6f062c91844f78f6e221c2e5446b804e3882204c0711ae23b4a073c0e7185238ea19bc6651e25039e29b84af08de19cc983886110be41e48008f8101ce0cdc614846b1c5e1e7405b9215257a0554712840921c911ae237846b002205bc2b4930710c219cc73582a90b3e13c627a93a288d74c1c43087e9101a00c412d8bff016e4af40384409894a37aa19bd533260e219c4158861101a40043398337198232cc154859f005e096c3fc8311042232dc17181f126190cdea998ce1260e21843f9918b2086102422c84af08d61c440b1833701b200e443387bb101a1fa483c867308de096c71185a3002215a4a0a84ed09e213dc72485990bf217cc37185c71079168e98388610fd2) (ReplayFast.packedGroup 6 0x53406b80e104ae3bb41d285cf0d82440c5a3408f836e023c2ca91a30226037c7b04113811e44cc11780df1bbe06dc0478595045e0244237811306624da4433882b01be18944798011285637a2117c09108de044c198862501be10b40474113836e05fc421808e8027039400940df811e08bc488846f022608bc19084af002215a425f8869100a023c06f859513e6468c2b4859500e23ab46f24321aa5e1822117c08f22660c82089c09108de023c0898f7b0662037c2378f7b00224da4430907920022dd44a74113811e02442378113002208bc9b480df10c216543084321822640ec0474113811e49bc06f40bd869a238205cccaf0b6632b2047c0b91f3e02e40898409017a023c041846f19524a547d282611c161f1416b87e9101a46a42cc802f172e0bb490b8de9002205541a683e1184d02e6041808f017a1024089846f1bbe00bc339825b007202e4654952f00220c847058c6f1bd20a941a6931902da20944068bc70da10c869b4859f10c22034a0688b71bd102e601c92951c1631bc6f482a5269a02e2089c083012211bc198817f22fa020c048846f066202f404781132a5e32a2089c08f010602f46ef84090fca382c048846f02260cc208ec1a1163902f6047808308de047420480bd172e163c008832112a601c40aa87ee864312bc23780830b1e004494b886320063e9465540bd881202f408e808f010612bc23784f12a5e004494b88610fd220341908083007231bc237952f12710c8601c8de504b60c82278c409023a023c04184af097611bc2788011252e218443187e9101a400c7d28039126232840738ca289e302f408e808f010605fc90b82cb1bca54cc6574409811e375205ec11d0106102405e44db8b3e15a49b488610cca0aa40b784f0817b0474047936910c240042378083017a00442b4866520f2056c57f40bda6d2219c4158861101a40043328625026e05fca978fd3242e02f41518ad52a66327c3fc86fa823b020c047809108de0cc408e817f1fa602f4a978039243212bc9c486c6823b020ca978cab010654bc0bf8fd3017a04743f28de0823b327c26d8afe811f15ac08e8039012211bc04783310022012c0418617172e181492c82d7171246a40388d0d02aa1664017834d0c8f45d408d82610f8a3c8c40683e08c0b181408e8f608c2f0244237833100223c2c339930704b6219c41586468ad73ba408ec605012211bc04783310022020c257929710be215496786e70b9204745cb846f0022218c8018869100a21f430b411d88de0044048833110ce218c8018869100a185c415803909761a54789856b27e613b408e8c6f00e1047642f808d00961164017833b02de3e042b489cb023a391234ac46f002219cc12d8647a632253a30bc04b21da185c777925919c1185e76385690d291816048846f011e0cc4025866514fe1724948936910ce1eec430880d0fd2004442f86050c2e3ba417d80f48c2f020c5cb936910c21846800907917c91816048846f011e0cc4302809108de023c198804b0cca29fc2e4936910ce1eec4158861101a1fa480080112522217c0418ee90c220aa407a46118cca3c2c3fc894e8c0b11bc008936910c2400483c8b75129e020a2d1caaf1dd5163e0bf917c811f020c0bf917d011d1026a068408811f023c2c78aaf1e15100e1d78152811f163c04787e508063ba22c7c0830b1e54bc675458f810654bc0478d0d0807020c0bf9217054612bc33684c110c2400483c940d0c2104ce257866d09822f24430408f811e04cc01c95331e26020c0bf92188267023c04180392a5e04cc6888ced19c628b498388610fd22034190d40d04772ffc03841338106044e0bf921a81cf096c5ff408f810605fc0da808f007248643e08f608173009c7d38259069a039c3e2800d2969023e041952f007205fc90c8d16810712bc23781b70266020c190808f006e08ec0088113103e02e464d804507d3009c869423ba226369a047c321011e020c09981b71b4e0fa4888809108de08ec00843e98266020c1908da71f3e326a190c3212266044a190c1130096023c0418133036e024423791110022100c9b4866510c2219c42f929114fe1fa440687bb0b9238b407ac6e91f02012c0468459005e167c19d8e45023a0d2c12f82130bf2003428780f4811f020c7358321244a023a1f0c00d04250c860418e6b064211bc04884030bba023c1f081b68643023c88881b6811f04cc0418e3f011e0164190408f8226020c047881f017232f2047c1131f3e06dc0998083011e11bc04884030bba044c66083e185ae19fc8bd9347047f092444641138266020c71d408fa21a063465a92111981020e08983e901060f841008045011e116406c900721da009c33287c50f86004c42a93c7047e13de2c784f687c306d4048846f0477100c3329006822706dc2d183e10b4608ec1f4808322663e7c0da846f0122100c9b48861101a400422c82bd00e2327c06c8157005e0acc2cf8bd3299a129400481128b4704cc2d183e8847708ec1f4c1b708de00440c6917d026637840db846f002204cc1f48fff02c2009c0c680d90be6210c1a68ec687d306dc23780110266443467541a580160722041c6051f3e069404186170c8e177425d846f195e29dc1f446479ff6345a30bc1b70106181416b921708de12ec92c85dd17d64fba302c1a50266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e42b5d1bd196102c67768c9f004a02c494d8dd7050e4172284c4af0a1200b48e4920b054e43d443085530ad624d4704456b895e48145a290090ac2382a2a9c4af25da32a2284d2af1ba50f4e04782ea86931cf431f42eb810634b20dbc67527a502c625780251689023e04780b1036e3bb41758f11005a012c257920b054e1f3c87a8f8110aa21847d082e3000e12bc2378c731ed249fc54593e520124b3c3308f6b0022157c2e28741001646f432c85550b7a16ac3af929c85d73c4477682b5005a25820dbc0b101c3020c6cd40b1811e02c40db9205006a125c503846701c23c4c27c8007009612bc7778c77241644843e793ab1f02100c73540e1892e00d42338a0708de08bc070825794960042070c4f91836169c2db804b095e3b1c60f802d056a44847f49009275652042af8e3b1e2a060c070422f8cda0abc1e941b78162023c02c80830c5a125c01a8467140e020c6b684f90106358415484af009619b4046808308b22df45c0912109824b24430886710be21a417282e70fd220344158f8110aa499c20188b5259e34fc07f80d904ad02c605881b7045e0bac016834929c233aa1a4c2a3235e3c4a175ccd91d962fc45f68c13050f0a8c8d7422f9d8e00b4961929b19d506de058808f036e08bc8e4802d054e345c2d9868d05d63462117cce1004a4a6c82e82a3235e3bba0dbc66d045e0abc7dd8ce08163020c6b684bb0106033c047834901620a1c64b86790b66238c34687470e9a06da143c3490976020c067804b095e09647d387c31f023e841718d9d0cf216cc471891f0d1a1cdc9638d3d050e23da1a4c08301621f94649408f8a123d7c2848349011e3c2c9028f610cda020c90294bb07a51426957834889e70b8c74b8f8a824b049490544f1854e00b433a85670209114e293842d887a03641d19380880714c42014349810635b40418d93011e0d24204c059010618b21f0c56725f621841f2883b06bf16643b643498106366c33684af0982217c42a92cf0dce22d4433886d10c2400402592c905ce11bc007808f010615842808d61055208f4393883b07ca4574279850f0c420d7c3c788c10dc908f633684af0982217c42a8561116a4b3c2e2804b25920b8c04184971b3e1a044a5865915f61e6c0f09554811f023c686823d25ba4ed211ec08f026506de64c8c8b06ba19d44c441338106324a047c04b011a12bc22c8133004a023c0aa901b247246544528f830f9e1f4c373823d1f02215419d90031f424b6402f840b060a03fc428408f8266009404784bb0106033c257846f06920f847878f0d235e0a8c0db43e1809647241178eeb1dda46bc15191e720ba0c148df434986924ed4569802500960234257845910c2217c43183db21ea3e0419d900317e222ba1a4c04b045e0c8e9da832190c2218c87a900320ba0c2c82a422f804a12bc80588a124fa217c17e8aca8267020c6c9846f001e06d431380b181063582047c08f016204cc1178ce919b20494961422f811e02c40998155030312bc0a6c2af0cda1f62099c08308de003c6488c8901063f3c0998c830302322a058c15518620234041846f001e06d40a687e5016106de82e81b9201243d42c48010811f12ec04180cf011e12bc0db81f3255e33a20f9c02b168906de0258083095e3244644866d1f9e04cc26092c91906322c42f82e307523e041509267003e526a047c4af08de023c0da8331256206e40128b45056a3b120a6cd57069235aa047c46f002212bc013814d168a06dc15a808f258506de7628bf117da4b6c87a80b2829b020c05887e5155e35aa058c083155e357a047d00921ea1622041c0b12492023c0c38082816305340588de0829b023c0418187108602c40db846f011e44342a986730022020c0c39217054600e4296913501ba0c8c0a680d71baa253c12d834d02da1b5483a41b7811e020c0c380392432023c0418187108602c47088dd50fca32aa07ac54d11c502c60588083011e061c90d40b1811e020c0c3884301ea3c4c04780b101ea44342378091001e020c01880110ce6061c05482a31dde096c4a7811388a62b0207ac08f016244342378091001e012c3328a7f0b924da443387bb10c220343f4929110be004408980f51d8d044e04780b1010644342378091001e4da4434880500221c7c4a740b1811e020c0c38843022602c40478083030e12ec7e980d31e26177425d846f011e49ac04181870a5a126c9f984fb242e0a8c1458a2d0ce63aa42ec855f0d3e15643a2835d00e22904777411381621774145804b011e020c0c3852d097611bc5af93690cca06744308a7f029a40042e280170152498415180d30bba061c296926b0b32126c31a93f30e4215642bc93a50d3e2c12058c08f0106061c42180b081c31cd42ac40b18162023c041818709763f4c0698f13011e020c0c3852d242e0a8c01c84af1f2201c47778d17005209641a681f31f4e048430985990f8a067423687e9029a035c3ce40b1811e020c0c3852d242e012c257913501623b1c7888ceb1832307401483a50b9e440c090850911621f0c8c182e30cc2247c0ce82a1149203840a640df8ab213e491d40b18106023c2968187242e44d4151803900960234a8184af08b219b496484c105c60b9c172886110ce217c431886905421fa4406882b1f02215480183af01624b3c45a819d01fe) (ReplayFast.packedGroup 6 0x3bc436286f7218d07f60448ec70112079c1578eee83cf2b2400740fd81123752070c86121ea3e52044c46f0112003c257920104c23e943e1900b2006218c25f84bb00b2177424d82a30562215496c89e50b8a0384a7380110abe13fc330800f0bba01c42209101292207f4146839d25d6268a070c5dd0516192452b86cf08ae14544c14089a55e003c016808308de081412e82ef0112079c07082a3056203f400893e510c2217c87a8f8101263e2c171945d162e01c207ec5dd08de023a044c5b5005a1774257846f088e0ac407e80110ade12fc43090f5012605640448de881fb32a406180fc888f00b42da85dd08de162404a801121ea218422342ef84ba003c257804f1e150976102800f005a177425d846f05de19fc2258449002216242b782a304ba2dc433786f727221614591444b8cfe4a8c47680e0889319fc951802d0bba11bc22482b1011e328a224d27f0cde2da470942ef840a12bc007804f005a11bc1778011089219bc78a8b7105461622224c4af009e11bc00885b5000e00b425d88a124fa218415182b121ea2dc403880930b0a1d349f194c102aa05642de85ab0ab22ebc7f442ef8b6a001c257804f0bba0bbc330866f1e2a1d048de85790b7a16ac5058fe90aaa0e1e27c92510ebe1eac3d7844b0e110bbe257804f005a228493e886110be0ac487a8f8100e2024c6f09267033a2e540364205889200b400785b508de0e1c330866f09e6345c1028011244e162415882ef00e1081600785b5005a030c10282a305624f7403842058186001c257809520121f3c2af8f8110aa3e2c93392cf05c606742e28f6d18ee081432c44f3801e16d47084387889212bc007804f005a16d404585dd0976116423788a124fa218442f82a3056243d47c0885500e2024c0aa84f300964afc9489267259e345c19d82e308161ba40ce80ff0b920ba440e8807070e409400843878882030c197832903ca1a2453687f7129a0e1c49b44f38b6a1a5c9ad4449801e16d4257804f1e25111e23780fd0186154a12ec2a3056209721edc2f123c609241a3408f8186023a1a3c2f1270a4de2177c6971cd509765b892a31e59079e2da85dd08de344417882bf01c219fc8f193ef05620924677865925de49d207ec08f1c150386025802d095e025493e87cf25023e040f88c0c811f19fc17882bf22024de419782490872113432c871b0ec5022634b8dae809f00b43398448801f013c0418d9b0106003c0278d60801f0384046808908de013c00781b5010612bc04780fd1b25023e027808f0106079c8e38d9c83cf023c041804f0d0a2e045bf8b7b01c2022401482fb08de003ca9188b10cd2367c226857903ce094469f800b039201c41a680d902c217ca128c579030614b4426855909f21cd42e786c081c3013c1754089809e038402780831926125c237804f001e0224047404f9496013c776808f08de004412e825105de3bb48e38eee85df009494d9399011e0adc012809325b601b434b8ece84a3009494d809304a2009494d809327320a8c15b807125c601b212ec08f08de00447768ce104af125c04442519dde1a440fac17700e1013e02781f5255e3d7a121d2af1c1107d602782571496023c237801103ea090c128825d2769094615182b5056209448e38d1684a30a0c0618071088213cc19441f5811e07d48e382b51ec107d62378011011e0bec0fa82511a19097604583da84af013c0478257255e4e6415a91c71c15095e957802d08de32a490284971c160ad42c480890021013e027846f04ad013e047825d009e0a8c15893f100e1013e12e8625005a023c17d84af012a402493e87cf1f02215402792cf1f16499c120840b0ada19dc40d88a2809f00b4257900904ba013c047856d16d2385a12ec04f011e12bc12e8045068e0a8c15a82b100e24b8c1774347811e4e6412ec4af04ba0a8c15a82b100e23854971804b05df4eac737425d9c1e345401684af201202543e78f8124ce215496785c5033a3e2c171927d0cc2157c17d9523018619647b48c730cd23dac102d14322724522027c08f238e013c047825d05460ad41588071040a0bbc016929b01260ac403882a325c62f2a177c04b095e4b8c9d58cc0840b030c1418035092e23fc0438467040a2d74492425d8096023c17d802d095e025480481f504a21f3c3e988550fd622d468b9481249a145468c93ab000632f4038852d0391000e1a6817700050946025802d0116116404a8a8d23ce1f3c12e82511f02215419d8f8b24ce4b3c20580fb0dce443a0fac08f009600b404582fb095e116404a927d0fae1f3c33088131f02215419d8f8b24ce4b3c45a82e308161b9c12080ff228a110403882e9103a220c403875d0b960d1c0fa821481131a1417d9523050600d4a4c8088809f023c8e3808f009e4e6415a8e10809f32ac2c7866105f6548c0618283006a125c61a9499009e111c17791448b1f00b425788a124fa218415182b5056243d403894b7012516262578a26837b06f403845098b961d7430f862e848700b412143d3885601b20f9c56902e64f1207cc72f2a4a410205ccc81240a34c2058d00120f21cbc872817b2a49023e058808f1bc102c61e9808f095e142405880b9005a2d1470792051c2102e602c84af1dda03e40f98dd6816302c401691c924160a9c3e9927f2006198433686750d8e)) (q (ReplayFast.packedGroup 6 0x1f6433081fc84bb020c79686750501090e1218083255e3c2a121d20504ba217c98393b51ebd07f6162869883eb003c12185bf240a020c00784af0dc20b340fa8f1500e215b448941f5810607d417f8083095e07f417542ff8ce619d470b42eb81063cb46f6866f0501090e1218083255e377a121c2d10486020c9578a1c8487003c2df82d1095e020c17591b30dae481409a87530cf61a6415187d90ce6090a175c083095e18fc322866105465142168cb4b001d08f651f82a3117104ce1558bf8815708f4036408985c6469a041c089001e020c25780ab05d6012c6cd892d07d204ca055c0ab0112003c04182eb00960b443329369259221a4171880505fe44cc6b642ff8ade3ab475f807085a3020c6ce40ab8156003c04185bf05a21b8417f8d6d0cea367a17fc0ab011206d425d8083001e0bfc2df82d101a20b34370810308aa24f433c8d9a85ff003c91282eb001e020c64e8d6c8157020c6c9800f2266020c6b682eb08de02240da8331095e4a5c430900120f215a496f80830156003c3398d9d1a7e44fc11eca0300e102ae0418d9305d6022400784af0155022604480ffa266003a044c08305d6022407f823d259635b211ec04b00e503fe175808901063674025825d186502260418d6d01120bac312823d0096003c04184af097619b496484c105c60b94173886110ce217c80087f310563e0442a9267116a4b3c07f86e90a021714099892d209a366c75f8a3f074601c415182ff0d3e4e1217fc08317022df42e2866d08de0044007857900160bfc19a8599227a18d439084f90aa90cd6895803b08da50c494e42ff8b8e2dec38684031a7e058481784a50c6218bc39685e304bf1a8418a84251071022611e846f001e020c25d8007011224b46ce82eb047a020c6b6800f23e211bc008808304be2e140f3825d1b46217c218425f8106097442f8bab1702003c8f8846f0022020c6cf81e78cf6079a044d12b1676325c19a80890b5219e4360873711c508f6041823d008a0bfc12f8aaf07c9097e17f823d001e097c0418aaf0fe2365a17fc2ff04790f962758d6a85ff020c46d8d2a847b003c12f85bb010608f45038c88847b10241f2825f0106364c33684af0982217c42a92cf0b8a219c436804b2592003c2dd846f00221584099827d092e08f430c872707c21bcc17f879088130f9412f8083081232449028d96881317740078083276a217c7c08f8b08120b8c7f08c9687cb097c0078083095e348c6958561017216ec01d866d2652218483c9001190209f424b8d4309da18348238d2484bf020c1758d930106097c6b684af0cda1304430900120f2012c96482e3001e3afc336856105de01c212fc0831ada020c12f8d9c866b126c8f88c9685df13d4306425f801e020c7f082e31f163e0442f93071b3509767c08f8b05c63f84007423b8a4e5112044c4f92365003e0448083001e358203ac4e50a09003e044800f010601d494a8d9d04ba003c03a938b1f490816337906680eb022400785dd010612bc237807505de14d42b084bf10be3e0419a823b0cfe08149338f8b26a2067417184a9011e004412f888087b313d45c3425fa3c62fbc00f94c884731be437a82388477003c17784af0ac212fc42f88550a6a01d40448083097611bc11d8205116a034412f84ff0afe251c4ac867b073a240c12d8d6c873b1fdc532895512b508ee0448083040a35b400782ef04b612bc2b084bf10be3e04933833510c220343f480750112020c41a8035033a34fc5ca823a866b0224099425f8112003c041825e86670b2458b42ef80ea097604480831b26003c2ee846f034e09720f3c741237a15e40f3428d8ada4cfa12ec089001e020c12e825f8ce635b212ec089010611bc12e80111ada003c2b784c710ce20ac044808304b64c6412f8b71059201c212ec089010635b4044800f0106097412fc25b1b3e1bdc5d5886710561eec2fc859907b2036a12ec67b0e822dc48de8579059216f400580710aaa0d7422e94e283cf16f42d5845d1379036e362807080eb02240418d9d0112003c041866526d2167c433885f0f7621540f3807505f6097203ac00f26d2219c3dd86650b3e079c06d885f10aa0224041807525224b3c37485c916d64da442f8855259e171c33292910a021ba402592c916be102c43387bb0b3e079c4158861101a4004257825b0552136c1f287f90bf20ccc18a80050dea1c8c21a83350f7d01d6007936910ce1eec332859f03ce036c0448083001e348c332859f26d22184800886710562034257825b0552136c1f287f91ce60c4418a85c9080a01d206dc0db04be020c0448d9c84bf003c332859f26d2219c3dd81e710be215417d8089010609761029291259e1ba42e48b7b1c61081604482ea83cf097c37c85f881b702240418d6d0112003c0418d9d04b619cc9b4859f05520ccc739886110ce1b9c2e39001101a20ac3dd87f90c5e00142fc84a50c420cd436486f70e62140427780db08b503f63328f9281134abc0f3800f0112177423780fd1dd2069e33f8dc081fb022477780fd001e079c02582fb095e19945af92c914fe102c2e482e910421fec97a800f01fa1994948804b25922d7c20580ff095e4eac0d341fd85561f620f3d2af01fa07f40448ec701123ba40078673257e003c98388670f7619cc04481e705460aac17e8b7100e2) (q (ReplayFast.packedGroup 6 0x128c2739225009612cc046800f08b2018470e844b005a024c3e787d31f023df47c582e308d600b42758e1e88d73e0426d406180be10d425184e72a46012c259802b02f24b6c7c187cf033a48940078ee318ba3e047c582e310aa00d433f8091259e171432c80611e3e0d34158846a80c30b5434980612352465c7f392510b562d5a275c0d92086455c3dc44a3801e3d5421a800f09d613bc25191b71b15128e251800f1d4e012c259800f09e753ec72c44a3a44a003c6c5803905ae2e5c5c491a91e3e05542cc84f3001e333473d80271f4a09841a687c5101a128c10944f38096003c771834d1a0a00bc32344ef801e49646c544eb80be139e0078f0489b7003c4fe8e5888d70afc01a919706ba243c4ee80c30335116e8cb86410c8a19ec9bf405f80be0c4e0078f4c81cf16fc8d98b4b16060b1432086450e2e19ec8c9405f801e3d54073803923824864165805f086a012c25982fb001e1164237831309360a2c059900501a628dc78f817f054a11aa189c0390596003c22d825b09b631bc78f82a5069a0c4a26dc2cb009612cc0078459206a3962235ccdd08d638a2225ce7b29f638a2073c05f05f6003c23780e70847126c21143e7853619040f8924481cf112c01a805f0602003c1f38f1f02fa025c3eb87d310261fac073845b801e3b8a1f3c44b006a10d402f8301001e11bc1648ba9232e1c0c771825b24161f3c7c08f8b05c60a6c14e81f104923ddc2cc83e702f2279a225c05f0602003c0a2c2a71dc5017e17d91f10b7e46cc22592131fa20b749d686990cf6017c069807b026a0514118444b886a003c1808b4b0895108e067842288973c7c155817d1de5112687b9154888f43dc5724435801e37fa212c34d041e094a211c28b016623fa204c50509ca12aa144c2891ce10f963cb92c6871f19c4214872b0ac61bdc129838f0f210cc63f4880d17fd0c4e01a919706ba3c9c4874301801e362a17fc8031f350bf638a8f2b0ea508f62b2811f02de1bdc273823d07b10b4659184cd161109e625b84a107f616f492d4275a4a612aa129c671062508f642d88008467258c2f88964830308cc78f40b381660604683423382063aac743422f82f63d320fec9d913aa17ac4ed41a9921224142f5890a830302cc673825b19b903fe526863e8167404478382611d8502ae808949c8107374406982a51f123c7a02fc5372345004e1b9884b0839003e007808301fe004c0c0901b20ba01b450182808027003c899805f095e03fc041801301660bf482e84c106023c4a02fc00f01fe020c00980b320ba0a8c25782fd0982198434c4013800e0bfc07f8083001e11bc02f80ab0b7607f491b8011002619840c0901b20ba05540bb806d054601c46f2844104ea09e4195913705e606a47054013810603fc0128045001e00ec04584af08b2402c45284c124fa093c4308863054608cc80181f1002502ae055800f1c2212ec237911e81cb01cc260405f81fe020c02f80710302108a02fc00f00be16a42dd800705fe020c07f8045007612bc0728661064219d411784bf0abe060480d806d1c1611b4a3384f90e8a28220c0c083137203fa072c00f0b76020c07f803b2016093c823405f810603fc02f807105564e6202fc0ff01060094a98800f0302017c330822f1c29017e04180ff004a54c4022808b001e08042578459201613044e7825310be218c801805f01ca13dc3da422f85b61a620fec0ff03fa020a0c0c18101fd07f68d782a3273103fe07f80ab05a207f4450866d19d507f6168823d03fa02ac041886110be43d47c08f8b05c608bc45c88bb05460a0482c8cb4845f08bc168c0ab001e12ec23783310156345a11ec1fd01560b4411e88a10cda4ed4674423d83fa217c7c08f8b05c6218487a8083047a003a168c0ab05a207f49da8d0c85a307f442f8f811f160b8c43090f50156020c00792db1fc2344212ec2b7117107f607f80ab04ba43d443088a105a202ac65783e5001e097487a88611142198425785bf08122a2c0fe4409801e02ac2df90f510c2228433086750ad50f960558ca9095e35dc12e42d18cda328212ec08305a2097419dc8b905030adc038425d84ba0a0404142d18156020c168923d19ea003c04182d1234a22e2198c7f1223d0b460558083001e097416894528027004c02f430186160c0487d87db1f1502ce0418025008a022c0078201095e11643e787d321ea3e0442a833b200621847c5847113ca415426083050bce02ca17ec08320ba0094022808b095e116442f88631f02215419d90031f16499c238905500be0bf4a8542ff81064b746df42eb8cea3d9a0c0cc31010502ae07f808301560602140c06d1406003a0fad13d06690606007892d030207d414093691e210a06041923f10c1097691e8082830307d40c08082845f08bc04142438e5243420c9c5bb032507f68de8f1483eb03fc0fa80830157003c0bb80aa83eb07d478981fd03ea020c00784af125a090c03882ab0fb219cc7b442438106003c01580930f9e3e049938f8a83fb07d46f281f50106003c257892d048601c4155817703fa1f62121c00f0106090c501806c8487003c4968083050207f63398e1483eb07d400785bf01060b4412186e103fa01c478a8177010612bc2b68c3883fb003c2df86e1010607f40bb800f1e5a19d45e241fd801e020c257825d0556) (ReplayFast.packedGroup 6 0xb74183432784c245b2183d1c71e750b7601f826126e6479c33782b11e7e1a4c78c428d9b1a1bdc6c8426989722da41c341e789da166412241c5854e0412089c113015a108c089d20507ba0c1c0f38011006e044c7768ec10ade2c744348805038a00c47568ecd265e128c23741c5806e044c0f3846a82270c1c0f38011006e044c6ed8df70ce6096c2b78b1d10c2219c01a90f51056482c98c8d271bce4cbc8828df3047a37ea089c113006e3d02089c1e700220c1c01b811300620b2c05292191dfa19cc0e2932f094615bc79c82691c9d071633981550596004401b828d054a15bc58e885f10d23e04402894f1c82067c0e28b12851b00441468b7108aa15bc0818585151d0a36008857f1fea2a8433d832702062a3a089c1e700220c1c01b80d102260b2416e84e7054e00d48cb8d370e06361c2c2828c85bb004469b856f0b0a2462089c11305ba359c1528d72822712c420c825b009e19cc0898d72883312c46b383e58ade500a183c67f05e20afc9bc91e30032092432c864308323f9c1f2879908360c1c195807700f6119c9b589a289cf00dc77e44a3806231ba237cdcf1c4e4b7c76c446b9b9e356c76b946d1cf1079e8e281e6888f203445b44398d9e1c2221accf1241510ae4768dcd0556372a1e9c67317690e1e33f82bf26f23f9c8a543078cfe0bc415f832e85bb23b476082ab1d9902f61a681770179079e18380ad060e00d49028037086a0e1c77c8ed71afa3ccc61e8c3f054e079c79b89df0ce21bdc16e818f08560b2403689ea85bb0b7478f834d02ee10a44958ac713f20c9c55a4387a40a36041c38bf718222e641aa8c48870f36043128007006a48140f3843920ee0e1c7768edf0cde15b401583d327890e1e83b84471e8200b43378387054e10ac2b688192789111e78a804f1e9110e601a92050c4a001c0f38d8108723bb47608dcf1dbe3b34337802b08770aaca3a4439805a23b483b8f451e820e1e337927c83cf1b8433d81e70af21d042de838708cd10d61839205034d0c1e1838423891601449ba93cb1ede16f492a4307860e0f7601b8f30860f00dc902830706723b646f98d7f1df63cec1aac4b1009d0d1e258883486734abc19bc0371b010c1e0619205237619fc17882bf22024fbc1978249068e1e6432c42f585ea1d8421d92d286030bd421c832e814f01bc1658c410136497c053865102fe0ce216ec35d0dbe16f44c84245869a09fc1378ef70fa50836017834d116e531c07b415f8e421cac3cf8d90828b149c6d640bd978e03da04dc2cb1bc605fc053405faa7e026a01bc037017a017a01bc03708de069c05ed1c7006d01a633f82f1057e22349bc864300d2527a04dc67f23ea0afc5b493ef26f20d1c1788069a92609141954037817a051401b800f18ba057a01bc0371fa2240404d8069206d057e05e814515b6017c01b82dd10124cac83f81f9180e180432886a50d6a46b20a2c145060102f605e8435001e3c142598145001e057c1068d051dc6362c0148259030e184c0ce93bb0eb10836007820c82bf003c0af83071a0a39647fd8ea6860f05140af8301001e06346828ee3005209648b687c31f0211aa0afc00f028a0c0401894d31e3e44340d68ee31cb23a9c152819f02bd08366c58031272d057e018815f2431080e16f934683030b2c90c8019066d057e165803123822dc47fe81811451051605e8145040614b425585bf02bd080e5f1814482bf0b147f086510c8105160078dff041a02f42738307240a003c0a2800f02be10ac78f81830a5a480c1018f8124ce06747718f551eb2441c1a6825b006a05dc12980d70da22092101c7cf00564c6a0afc00f02be15e43a0800b0dc22ea42ac85991e3e05547718a911ea9057e025808b001e11647718f551cb23d64016825b0dee03640af80350ce202643eb87cf0fa6204c3dd87b50fd6459410185f8866712a41fb865c862716643704307817a0c1c2df82cd23450c1e0078ea7001e3b8c18384e7017a003c01682a7062614b425584ad1bfe012c153802d001e3d5412d816b0856026478f87d70f9e109c1a6882b1026215418a928900090c4e0078dff09b61f7487a809902b23962183d205041b139c1068201017a0244007846f060e108c153802d0cf216cc471868d0e421d346858f1f02ee10a41a6809921120f7a183c04523d208360078d05017a003c237820d223e3b8a106c045001e19e4471874d1e3e46bc1518177088e440a05ec05f0cf2003c25180bd1e0646bc90288e31a061c846fe820d058a3b82106c2a30056003c12c82c91e3e05dc1a680990fae1f3c40988451f0208341ee90691f1502f6251805f001e10d405e9205138e339a05ec4350946017c96d87cf1f023e2c1718179012219e40078313019e0c1c1998201235e238c16487211e3e066405e43338056012c04584591fc238a48d782a308a50c1e21a84a301220c4c067800f00be4b6c3e78f811f1605e417187d7108a19e42758201054e0ccc78f834d235e238c39088e107be1084181830711ee0d5449444eba5b61f3c7c08f8b05c6003c7f089c719b9128e180926d00bd11ae7c582e324be006490c444b9fca3eca189d20500bd023e016922680bf017c1894061969a4aac70f405f80c2017c25184e7244a003c7aa92db0fa6400c0078d051f4a3b8a030c05f09ce11bc047805f086a)))) (q (q (ReplayFast.packedGroup 6 0x12e40898039040e0a2c07f867b05fa06a46f782cb2382486422d81d903b640a41e18a731472294453883d10d7d03fe08980430082081c01c912702ca12e407f81a90596470490c864310d607640ed87151fe2007429984e5090a09ac3d886f304d240441308f1084d3449c165886b0972007432187150a66139424285c501fe07c42cc802904d217d4445880d04260d340384269a24e0b2c43581f1040e3c441758c4f09d609a47cc42eb86360c1c6d9426b8ca62b7414e41a981a642da07fc0ff1c91066625c85d30ba2121438c8b6682cb044c02181990cf20a2c33d86610082449c29782090c72059472481a9205215f427e84c70dbe218c521900326dd0826534921702fe034a0b2c6391c9240a42be84fd0dbe059404f89d3142208244fa41a9a02209840d442699e4a0a94786419980821894003819883533dd478641998972091c13a8fb282d30b2c0204165924e240c104895682bf0f4c1758f0c80871894003830a808301040218ee281b7107c96340438082044c01b804319ee00a46be80db1df20a9c12c815e81b7471c01b8041008635f40898cf701b63be41538f3304c200a40afc0950fa6400c8b68df081b701040898037008635f433f80db1e3e0b5434983da81b700dc7998cf70cfe098415882bf05e20f9a021cad9008601046c5404380860104089815f10461d34059828b019e449c06d82a7182a0a8c5eb8bd082bf00b40219263097201040898f1f056209a4059828b019e449c295852902d2059404c88dd0fae1f3c2a585451056204c0af8f5504a63d6433d86e1141604a42cc925104222e6c09f8bd482d3498c65c8bb7177238dc72d92510dc2109472f415f99ce38dc0b291db0131010e020811304d202cc1458043191e36246c6802902be34a40cc8d3b22da05a43e24199897212ac5bc8b7704ea0b241d4829f0c8a07fc3a491d682d31fa41b6415f808235a478f82a50226362406788f502be34ec0b4819882bf12e42558b7916ee09d40af81a90c762432021c11304d20a2c02080b3019e010c199830f04d6339a187c0cf061e09ac781430f819e09ac71b8167061d0cce021811304d20a2c02080b3019e01b40ccc19911b90c3e91c8ddc8087044c0208d050972044c134828b008202cc06784ab00860c3c19982a317ae0a9c60a8275162e06a4322864b0e92481c8eb43338226033c06d430f9e0e09ae15380da808712e408982690516010405980cf095600b478f88ed04d63d3c6298c551bfa3c0c13a81a90cf63d4c1298043104d06a64828909035218fc2ef86cd066e241a135c26902260a2c0678041016623b447a8f1f097212ac0be88dd028e23ec7aa826b0cc219ec31d890d0e560eec8718f1484d7044c06784b90956051c47d88ed005a02543e990030fae20ac0208f1f048e0ce41a4830f11fa0b8c135833286930ed41dd88f929b22432135d44f1d2209aa19cd16d1bb909a60208d8b0082044c6828041097209a40208f55005a02543e9900304c219fc7db800929463dda19bc5d723ad09ae13a834923ad09a61588f1f0d260e1a092c7d30087400c8b64041822600dc02181251ab6336c0208dcf235e0a8c1934041806e010c0928d5b0226336c0208eed034e3b048068dce824b010c6b084b900821894003826b0086044c67080431dda010413481248157404443f4043822600dc0218cfb0156010c20c430b8972106a055c4b900821894003826b0155036e16488f48157010c08980ab19d632ac1aa8d14815709a402040438156010c19b40ab8082189400384b904d6010c0208625000e044c18580ab224e14ac2948b811ada34b46cd925122ee1b843e580db1b3e20ac1528252861712e431280071046106a143c673091d010e01b804306160a1c6fa832782422a32185c043006e0c9c1858df5201a3bf2185ceff061637da193c043034e0102189c0291bea0c9c7a0430b807e47a2021c04109721894003804304d719e42e985d1083a19e412384ab04d62bd2021c04104d212e43128007061612ac295852900860a9c60f83388087098482e8313008643d4258859910c21b841028e12861712e4255852b0a5231cc185431384c200a493e804306260f4a19cc2a311da49449f1430b8c4a001c788920b24a243d4370886108623daa021d1e123cd010608980410086399c66f4043808200dc0218ed91abe00946e983391d8a403477689ad05c6246c3ee87df1f0243d4801885f20ba45b41858bac867300dc76c846b006e3b6425c8386808701040218aaf1a41010e02080371db601040218ad91dda0496763900d1ba9010e0208ad91dda19fc2358ef10ace0ce2020c1130946343423784a3024a00dc021803f06fe09849b991e70cde0ac40208f630d2601c21bfcad91ebd010e2518e06808309846328c691e16482c153867306fe10d43e391e90fae438c004804100861eec1c284051eee20e42cd88870a3e17342fb44eb95b23822273d1fb2555128e957846f9b261064092846f15b22abc697446f9a5a098401484b1271245b2235c4b90c4a001c349841b8cfe091c8a582bf26f247d413a8adc8833044c64943398cde1bdc9c8857d16450b763908dd8824b044c01b82dd0672482c3e99003024a33e48bb8df2824b00dc0928df48673349c6bf8c8d060f12c4976929322ed0b7608980371b020ce467c8df31df6) (ReplayFast.packedGroup 6 0x1d843d9848b1fb605a21e3cf55009a3d5c7828d8b055e0efe33380d107770b0448e404d809a54b2133ca3d04ce263a026cc5d18b201321dac19f14550e367ab8f4d1e0a3d54771838d07433e441cecd8b001b167c12d8667005a0aa44f08f771f8a1f3c00681f105c63df415083a30752482472c438d9eae3d54771859f1e0a096c1548f4d0cce3a9c1c68d8b02e64ccc7bb8fc50f9e00340f882e31efa0a841d483a3234239621c6cf571eaa3b8c782825b0552199c1c6828b058e28f21c6cf551dc6096c7ab82a90cce3a9c7ab8f551dc6167c7a6856516422a84537860b15f60c2c03d83ef1fa50e1e02f81e306550e162de863e820711540818ade86ff03444ac437b8ada00b40e240b3819e0a2c0598908866f22f419b437794262b341df8abe814f1e3405383770f161de45994377814e1e34575877115cd0dae5f9888e86b32b5c584877316190d5649e83cd12510c6e1aa831b12ce1dc44b5435592be256c3b7895886a312a485f4243855a090a19fc56507b10ce6156941c84630cfc19c409b9f8e08c2037c06f0135064e13e819286931bc43e64037972600da189c4af20ed0b6e01d928c858b19b461b42ab85560ffa087c529021d075e2448596837f1bfc870404180821fc401b411383b6075c0434037808200dc162874101cd00de02085bf00760b1401b83ed022506a635386b50ea5057e1b5837b051d00de0df82c506920c4c020803b006e447c3a681a8806f01048f891b3006e06fc16283491f920d4416d863b23261c4c88f8f4500f6057a1a8c041069206fc34c91f12366447c03d936b0afa40a41ce43498626010401d91ec82c701b40b143478ace3ce21a0c0111d350b1602082c50681058e6bf81631a710d06189864486731c7427486c0859b14144d741bf80820c4c1628041037e498c16683390b5a12e432086450142474a19cc3770d5a436c5814337954626320b4c4b900a205a402a8f7f010909ee13d8351087e04ac1d042d796460b5c592426984d20cdc3c1878912d90cde49f877b128108c64538a6d04610cce1f98e8a8657259c4b5876712d10c6e3c3877512dd0c4e2df804084db12e40288169006602147b7821b022209b2185c57f0f650bae38e93f885af1d9c593415f82be09de13b87890eee25ba143d0cb1e3d09de4b3877312d509a64b489670efe24f2034c0691e5907f680b8f6e837f039c02041a984f60d64089419984ee0664594878915c506663c187810ef62b820bfca0113de27ec1dd89f081e725c40798c01127d05a6378940082bf24f449f876f1285044e0fc82c5046d029e3c68fd916461dcc56f408383fa020c2f885ee810728842f68a1a80d305dc0bd8d9880bf1d6c1a08b3515da1dec57740438086017c56183c915c5017e1eb83d11565010e5438aa5079a2a3a020c04100860f72020c04100be0c4c089804100be0a1c17d952302d1017e020912700be01a4882817e80d3010402f95270331017e020811302be010c089805f19ba010478f803900d20a2c0598ce7054a0d3416591970b1901a6021811300be2d44185405f808209a40218ee3008200e403480431e3e044c02f80b30516449c25c81a9059621ac053919708b607c41ae8599010600a48b68f990f8a0a943f48f0306da38da041cddd010606fa0d3cb5b21863922034c2eb00bf010403482fb2a460c2a021c2d7008601040d3831b0cf2080c02f431b8086010408990b0834f0b5c02080430226069c85842d78082010c16b831385be00e440442d780821894003804302d2044c143d12724c614ac165886b22c60064069818d243105a689384b90cfe0b5c9f7824716e2474c2eb90be808700dc0218edb008205a4134c11302bf01a40af423d9ff638aa0b4c03700863b6c0898169008633820b4c0410c4a001c0b4819984d206620b4c16900863bb4143802704790a1e0209217097200e422d8625000e19fc8db824704ea065a11ecec7050e3752109c027050d057e01c90048087044c01b815f19f6044c0af8d0d022601040219105224e05fc034815f00723e246758d151a3208f4668415f806e057c79c804100860b7c8d7815f0082010c01b80391f12004483b929710c6400c189415f8082010c8828113224e01a40bf828b00723e242c190290426057c9a4830fa706131a11fcf150dee3c32109c03918de3e24882912702fe148c16f821304b23e7490b81550072465c5348a550e7e1c0c4c2822b163a218483c851b0a7108ae6278e68842700e47c49105224e05fc034852305be3c547ce921702aa00e48cb8f1104c208ac430886320f2400c38185390a3653d20bfc4b90cf2174c85f4069897244141c34043808601a401b811319f501a60218041006e01a493680291bea3bf41438f4080d300dc0218f39008605fc034804105ae19fc11f910082ff010416b91a927de19fc01b804300e23a0c2cc907700524de4178910124921c5c0f8824902fe3fc432c80110f3215a4195830f049e0d34109430f9026219c25f40ff997e4b7c6694043808603fc0898d0d19560d1c65e42fd921228f4527809f13b20efc1dc83c7148e294c53e838d0bfd066689384b90ba606642e8801d15ba4ba2021c04305d7010408982cb041109ae069857f2062251a134d1270a5e14c425c8679048e112a103c4b1195505962b68f1481ff010489381650086)) (q (ReplayFast.packedGroup 6 0x34c119ccd1025a048446a422f809a016c24880d30cda0716096811f11a906f638794d082a70a8c15694a500e1016e0a9805b009a0044189800f1bea06f467d803f07d106f6008800f1e860c4c018800f0716125c5038edb27e616642b784ed25f6218499787e9101a06f20a9c04d00b6050c244849104d5050e0088313001e3ce47a18df5228e19b40388bcf01e35034727406b826a0d2202dc04d00b635b40358de081bf003c2488efc80d7003c77e8e8b0922547c675405b809a016c75a8d9d1c22003c7a184912a3e345a02dc04d00d6016a059c489129501ae007866d00d602cc244884716e60054029927108cd02ce00780111bea3604a8f8cfa80d724b42488edb002237d46c0802d0ade071202dc04d0cda15fc818837e809b01347ac8f5700d6016c0598c5d18b2002e0c68579074a173c7d1800b01be448a059cf5700b63a9c0598d051d4e00e47828dff01a608cc930807111563962059c3a518ba31641c58497140e12447718dff27e6169c79884ed09f200bc08f8fe90d821d2c3af873524ae396202dcf051b160abc059805b1dc502cea79892d1e62341402293cc80b7016c7828d8b005a03c46828ff90fa6400c05981531e6103c60168c5d18b200d424b8a0708ce16642d385b709da3fa412881c900da3c8202dcf051b163a9c078805b1dc503c6a79892d1e6248dc682405b805a482c3e990031bfe016c8468d0480b73a9c6ff920b0f9e3e040168035092e016c50384672912079c038406b809a3d5c03581431f220bfc7718f571e9a0aac68294f31e6201142dd83cf09da01c43978dff09663d3411780270242440c8c187c5033a41e43f4853d01e2148c9ff80d718fd0bfe7ab8f4d055634140148f0504b23e4403880391bfe45b419887c485570e2c24b952f242a3b8c9f98e5927fe05540c584ed00e200bc06c834d0e5e03dc920853c82873d347828143055601c43978d051e9a3a9c782842702ea0c64771802904b237fc17f916c863316ec1e784ed0aca048c43842ab9e0a3d340a182339a0a3a9c6ff89311ff639620a1c49727e613b41c58ee30552281c2cc8ea7028601c43978175084e0d341ef880f1081050e2488f311bfe12cc025940d09e501ae7a6806b1eae3c146c5804d1eb2050c6828ff9004a1f4c801815317863cc20a9cdff007e317462c85d309721224423841d06321c0480f861a82873c146c5804d1bfe3d5c1578491092e3cc40a180710e5e05f434e8096828700d40a183911dc5050e0258459055e022c016920b0f9e3e047c5926705c6067452c84531cb102ce8018fa680d73d346c58f051d4e3d5c15793330faa42040b9804d00d601c421380d1016604bc7cd8d0481673c147538071084e3d346c581731eae0abc99987d7108a1cbc1ef834d1dc501ae7a68d8b1e0a3a9c7ab82af26661f3c7c08173009a37fc02d8d0500d63b8c1608a03105101ae01f87d32006404a02dcc59092200d424b8f311f16136c17183a902a62a24234404d809a3c147ab8f550cce3d6402d885700e202cc771825b0b3e050c2bc818d221a0a2c53a8af906ba01aa0a1cf571eaa3b8c2cf825b00e20ab43338ea7084e0c54223882481673d5c03886671bfe02cc61d8ea681670ab401c82c31086433c534932b02860ed472c405b809a3c147ab8f550cce3d646c582af016601c41198ee305c2096c2cf8a3d154e0d5c02d423380e23d5c7828d8b055e199c1198d0504ca47441558f311d4e0e3625c812884673c146c58dff00e23d5c1578c5d18b208cc2bc817711721f3c7c088550016449c7988f8b259e0b8c2e2904d147e19643af8add066a060c9f5822313161792119cf051b1637fc0388f57055e199c75380d1084e0aac0b8893d049e025c88487cf03f23cc442a908b259e113c2e28399046502ce7ab8f051b160abc02685351eaa199c62b8c5b1eb20ecc1c68ee304b6167c0168dff13c24a0c05987d70f9e188430f889d1026215486e8635000a3cc436588b50a021cc21c6cf551b163c14333838d034a03421c6c2af077505a6a1389e0809b05a47a68f051eae3d54333804d20f601c4156838d1dc63f7c12d859f14ea5124553828b112a0b8442a8e491f9637fc595922900fa3cc4596947b137d0e367a68c5d18b20e347ab80710cce05f401d82ad012e1f5c3ea889d1f72512485a80f8871b0e346c5439d8eae2984894438da0f6433c0fc82c311ae1c5c35482da809b1c847828f550cce013477182a90b3e18d444a8f7d07423d547718ea7073a503472c8feb1bfd01367828f550cce013429b8d8b055e0b048668a0307d639640b389e882d33d347828f571eaa199c7ac838d00e21cbc0b48ee304b6167c53e8b2f06ae11420b4cf051eae3d543338f59071a01c41568f4d0e5e2aac1df816905863d5c038872f1b1605f451181db12d105a67828f571eaa199c03882ad0e5e2aac1618f051eae3d5433380710e5e362c0b480cf12d105a63978f550cce05f45118b2500760ab462c8f591bfe25a4820809703b2127c25287cf0faa05a442a8fb91e624ee429e43bf9eae3d34038872f1e0a199c753857f0aca2c921c6cf571e9a3c147aa838d077e3b8c1d0857e873b0e7478243bf9eae3d341e38f04809b3c140268d8b055e0efc7aa438d9eae3d34782838d078f0f1c29b8d8b055e433450183a31cb24ffc21e41698f5e) (q (ReplayFast.packedGroup 6 0x25c3ea8fb90f9e215482080f9094a493410d43498082002a19fc59901c50cd6939809686673c240078f00864b17ac19f4321801e3b0218ec00f1acd0c3e0078efc85ff1bbc241424d85fe414a03bc1eb03d2115c0338f7f00ee0932081c58502050c1e0078d2685ff0c9496b42fd8cce099a084c187221a04241d6926501090aae8868011006a3a6208ec00f221a00441c5932d1e8e0474038404f9b0a3b740278f468363515ca014109830e0eb4a0592a507fa04240d842978242047c66a426b860e3bb2133c2ad0ff1091635194a6846740442d2422f9ba6167c7044081a8920204306422b9b0e15e46bf41c5838a3212113c59f273a3eda112c51715ed038607092fa8447124486e41fd89be225a0f7c579031e11140fe85fb267a07ba10fc26523b62b92104c2c303f212ac104886a843705f410d421d8b8a0cd210dcd7b1f8507f62bc87451ae905a635484c882a700ac0b44149933a054a04ec59f013904ce0b68c0881cb0b8c0ce8a5881c705dc12240d58c16281a055c4f51b1102165ae835b0109013615482af1ab9002e02680ab1e26002c788866501aa33ac6f084b1007e039206acf131e22199407180d5242a54bc05b8fd5257a055471d8a691e1601c429382a30e5e287c245942304d503567898f110cca3a2c0078efd09164dd409980d5265a01c42b7816d15f6153c5064133801e437477e40e39ada038c763800f03ae3bf2071c5b51e2103560078efd0916199411740ab81aa013400580ab1ed2345c1098e1081570354026800f0156002c0718133029207f429b81f905860824435912683fb33ec0fe8df4829334541618843041206341158f5e8267038c02680d50156002c1458133055619b452d849b0cda296c01c8f9100e20ab417e8a3d052a0a5c25c91270cba196c611847b02920082099c66d1a2a3bb46f780292072383a071c13301c6035402680cf0436324c1098d2c843719b4157891d058201c410d8265004a438c4848b450842087c1aa8892843714946554219a3b63fe210bd04102fa050e24f87d88267013406a800b1b3634547fc90f510c219b45d68e0e81c70354005804d0cda038c067814281c7366c68a91dd1dd90356026800f0156002c06a80b714d2038c7a191092796088c86e40e3816e29a433682c3016e4af4a97910d001e437479c8e4f00ca20d206ac04d001e002c06a8f431b3a075c70884b11ed2013c77740d581c6003c06a8133042e075e245805103ad085e3368d81055e1492099c66d006a003c6968df5055e01442458a970266405c0108219043a409c580933d1a8504ce0078f6f1be9038e00780d521ba03760078d810b6a3b6a06ac1e71e8102ae06a800b009a02ac75a8f6902663ad47b48673001e3d0c86e80dd1ec24cb410b807081bb003c7a18e1109624dd427693cb00a200c42b48bcf260a39ac430886710d2165483c882b100a01c421381750a7e071c08a9027049e088c112821b044e2b0490b80dd078a0f5c0718ab083fb4c5c56240ab809a035400580ab03f9050e14582ab121102ae0a182ff19a208cc14580d3015508ce66882650cda0c3c818932d00e20ab40388cd1025a08cc0908267130e027c208821f063a265a187c2650cda0c3a17fc1432a5a0a2c155856f007219b42638867105650cc53780710afe20240c882a3062a04b41cf42ab9b56096c670410b80a226740858153844e409a0a1c66d0286004424593752796437436d88370586138c54b815309f9050e0a190dd0ade4dd4245866d15f615fc2a78842828700e42b793b310d22014432814283fb0354026800f00163d040f38d151d6619b42d2952d2021079e245805121ba075e0fe883682672a6468b40d5809a002c06a8f690ce63674a838eb481ab01340eb800b01aa079c155856f02650aae7598dc3201a3342099c66d055e247417f82ab064212c4160813300e10c8654c8caa85570a2c15580ab040d0bfe70781b91a29079e6a78d9b1532324a0ebc04d03ae03440f38291806a0144245918d13263dba0f3c4b1001e004497a8d8083af19b4059848b01a2252a06fc035129102ce0078df48017002c026800f1dfa016e244884714324d02005c0df00b60134007800b1eda318463b8f430af20a440eb848929e602cc0c692d51f96156427c8735224102ce777802f00e20a942448d9d05c205dc48a80cf140e079c9ba400b809a003c06f805b016628ec6218f45188a002a059c04d05fe033c17f866d001e02cc190429185220724222947703ad0c863368d8119f637d418cc2af142d0bfe007892d092219b46c08df51db60abc51a40df809a037c7b08e11001e3d0ca798eef09220c1c68b418b855a01c206fc0df00b6013451d818a800b512440a80048317003c0c58f3919f62abc6fa418b8cda485405b838b092e12440c58c7d00e2003c494834d1db509ae2b08af081bf013406f826b1ec2345c6ce800f1e86122470880cf007e4ed4190894a84d709ac026866d01be1224067894a855719b45d988c5004a3382135c04d01be003c3368f3919f636049568ff881bf013406f800f09223d0a06fc491009a19b40078d811e720c4c827405b809a016c06f800f1dfa307c0dd825183ae449a06fcf0b1bc2037c5578cea845f0ccca0d405b809a016c1178e110962124468b803f1d6a0fa468b422f80b60134336822f0922) (ReplayFast.packedGroup 6 0x277c895823505820c7400789670dee360a11ac66b12d21d943a887170e2607e4826829f05c60a8c13b82c4845302741a4801b0452075c007866b006a1d9449689df062615b497d8861046a360c37b82c106a508d68008035055e18d42cc902100f6411a114c001015a02741a4866b003624b403283dd001e35cc6c184290409078637b8f1c813b0d2400d809d03c2362c39482291e3d07866c58349003602740f08229855e19ac1dd41e18036000401a83490eca19ac04e896922561d4438b8f1f03c219ac4ac85510a9a11b40fc829f0452103a0f0c09d000200d41a48765003624b44ef912b0abe07843a88713063507861a48371013b0d243358001006a1d9400d892d13be027439087291e3e06ce0c781650332078c1c38fe7058206ca0ccc7650ab206641fb82d682cb1c843b2855f0efa1e143b5855915ce0fdc599409d8036075c1a4801b000224b401a876513be02740f0866b02ca08d42a6846d0b32362c1578152846b19ac3b2835882cb19ac01a8765125a277c591816505190786335912b0eca3c7c21482350d6e1d4438b823f03c215341f5423f95be0fb47fe8376846b0f6c592409d8692000401a8765003624b44ef809d1b160596335818f055e0b0450183d0813b19ac78f84290abe44ac3b2809d0ea214ac38b8713014e077c7fe838303f2155c1b48235194a11744d1409d96622ba428f81df1389000600d803506921d940008273013a19a40b2835b04f61c9c11f89668643003c4b386f71dfd059600083490eca02740b28669003609cc007827b0e4e08fc77d848b06be2bea13dc09d00020d243b281650cd2006c13d876502ca19a4190427b86921d943aa83cd164902761a48765003609cc00080351ad23c0c78387270ac6198c37b817903ba0d6c598809d0ea907761e493571646076c510400180360d240ee827b0e4e1ca40eb83490cd6003c00040d594c603521e6c7650af90d7e58481e101ab035481340019e3235fc6f982af000109ee0ee827b06921d9400d866b0ada0c82139c49704e50d4e04d8aa8864302741a9427b869219ac3b2875512d20d2433587650eaa077413d848b161509ee00787650eaa19ac2b68065164a130c0f1886115d243d42148f951ae507761a4866b003600d43b2832103ba0f343938d89055e0f5c24b835b04f60b041af43d78eca09cc99b91251e9d0f360ee83210692006c3b2809d06e319ac4b4435b94c647cc5368fc713fd0d664a882c10e162aac59882af051907760ee83218692006c3b28321013a0d241908359003509ce13e85bb203218748f98273102d0d66335876503f2254416083590e4e3624157835f092e0d6a1afc7650e1622fc7a7435b806a09f42dd870686b30b04335876515560abc6c4856306a715f459243218cd61d943aa8f1f0e5210a41438370863b0abc48e41dd869219ac1eb409d835e0274351874e813b07e416088e5035e1d3c35486a706a5006e1a48765003602dc88692bd0eaa027433483e8839f3f0483984a5217212f204ecf05069202dc95e8f1f0e5248543b2866b08522ba40ea81dd138a2c9404e8497161502767e6851f1661006e111809d00360c7404e801b0642027400d8349020b1d940b28669056a00b4082800f1bb50276782801b8446027400d81cd801e3602074d00106be20ea03fc00f00fe35fa04ec01b06920274111800f1db5027690590f510c219ac8334085896234b203fc00f07c212c4693401b869219ac01a8765010a122c24b89df003635746c6828d06b2027422e807d0809006e0428497006a0d243b289df0cd6006c03c807f224a3bb203fc3490cd6021424b801b00fa1d941f78f548037021424b803506921d941e6848b039a277c335804d039e063c20283e71dda1bdc4e18aa9144203a40368ac725ae14b4829835b07ea006c2ac81d100fd10163b289df08da05a41f5c5051eaa1bdc4e18b190a222c7a1f3c497006a1d944ef866b08ba3d541acc6f70b3e2cb20e7c04d0cd63c7c1708729131e2aa4555851f0a3a2a842a68a9c839b19ac3b28ee11e9e1bdc04e8a6507cd02161e6804d069219ac54b82e11b1619ac01a87651e9a063c2338a0d00da4b5c29690530036021455c80e9135209cc0e781cd06b2036c2ac43cd809a0d2433583cd06921c9c29a804d0cd61d941f980ab0ac62c2c579935515f50f3624b83cd07d50ffe2cf917e87e719ac1ec909f09da1f5c6a1889d0b3245fa1f7c6f701390fae026866b0eca35746c6828d04b6167c2fc89b722fd027612d809d1f8e29ea06ac03501a90d7e1af917e87d3520c03843098eca1d54038800f10ea25a204dc2a301362c24591830912cd0f9e03d8966861301ec0f18a7b06122b9a1efc02b2901000675f82e3000108162b686f729de08121eec56d01c10f6e0f18ae887b305e4393909f185a1f542528b5887af1d9478f875529050f4603689e8879b158c61684a525f9090e82883a304850f2651181db16490dc61b88a22878f0f147068db71bf6386429384f5095e41821e2c4b1001e3cfc72a8f4b0717158427a838a877f188c6da43b58c4636a21d9c6730cda38521d6c6730cda3d921d0c6730cda3d1a19fc4ed067d0e7e21d80708717149c23c437f89ea15844994217855a19b410b43578cce167c45b825b041a202c4068855111622d428785f881ab03547ed435582fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3200dc01b0f9e3e0493380e51f1500367ab8f551e9a0034771400580f20012043cf1500f7003c6b381051d8100160028f05061e001600280798082026a002c0010cc200149028065092e1a0403d808b010e44344969021045a01e42cc80010d024814330800f1bf2349c0558dfa810f48143aa8079092e4814330809d016e4854a978fcb02aa07ac30383c721b2021c089856d08520754571409da40a125c02c809d1a5634cc05c8561055a12f40748860813b003c6fc82171be5022e03d8001000a1a043309205092e003c045910d125a0664038803508ce13b48108599221a0734007809d01d602ae3948152813b06cc76f408b80e2000434092050eaa1984032800f011602747a58d851e7a15b405b872b0afa257204ec00f092e4814156807f242a54bc0aa83c507c23ce2045c00f082e022c1bf8f3c8117003c10b83df1e7d01ee00080050d0219849028497006a3c7c03d8e031c0a022c886892d204234a42338dd100560cfa045c729055a07446fe83f31a5254bc0a28a1e80f73c7c0028497240a00d4000807b221a24b48108467045a0b842cc85b709da0d74045941f1ab9022e1ae82e1045a3c7c340866101160354772834d013a243a045c02b012a1f5c44e86350e52038c773407b800a01ec0008681092e022c05b92151f96181c0899029128d022e9028f1f03a200d40558d8f1b123644156872902ca10a42b1827d0b76064c29f8d6310ee0d14427407b9e3e074400080050d02125c902841700f63cdc79a83f31e5d01ee20b80970faa3ee43e78f810fae21140488f1f0d021984032804b1f160b8c04580911e3e19841aa80d50ac613d403d408b9ea2090c7a94079801e379a002c079000a022c88681cc8117001403c80010cc2010403280f903b254bc0f5808b076a37a20f5c3bf1c15022e05b8a69054648540aa952f006a07746d780d9058607747048dd3045e00bc12d834d01160834368881110c21fb449784bc83b30004330804100ca01e4002830701f3003c07c80b7242a54bc534815503c2076478c86231c81078679e86231ca50766151800f03b218a443088672002203441582fd212207763978561039d07660078e5107163cea07cc00f1afe35cc6c293b50ac2218483c900105dd001603c8005221a362a002c0411eae3c7c03c80010cc207440ec80f91bfa380469480b7000a29a41618dd083b335f47998f2f016e001453482c31dad07460aa9215219503e603c80f91ef6362a07cc0010cc23c7c7aa8d8b2a5e03e47708e5701b20d5a07cc0051dc501e600086610082019420b8079001e074407c8de683a319840bb87d881f300ac1cf40798002053c03c80f88117167c45b407980823d5c78f8041082e1984032807902ee37fc04b87cf040215e40e887210e5a1c949f58f551e6200ac42a8f81011611640258f8b08e611d417284711cb214042e380d903ee1ed20e8c7d7113a198431a86310b16188479887cf10aa3e043eb882b1f1611c496788b505ce0b9462b8f550bc61404281859d04bd01e678f8417005602543eb8813105622740208078836f1cbc3eb87d5113a3ee4a9290e481f33d3478f8417000219840be80970faa3ee40db84f501f106de0208f5680ff003c6c3807f1b09059678f81650eaa363c6c8828705c21cbc21489ed124106ce01580e280f33b8c7aa82fd1ead01de0f4807903d500ce0fc803301423afc4a882c10c9e0bdc17c818f0af21d1422287ad08021bac369834f00ed03be1a6817701dd02b63309474809b01340568d8e835f003c79f8ed9068e2eca0ccd08700e10016156834d04b6167c0024165854a0ab4772414f80821a7a09dc3a32199035602086811eb902b602682a71dc90006020800080f73c7c14394a8803700ac905809302f23b82000c3490002006c78480ad0922122c3b28f1700f60f4caa940ad8002006c199409b83ae088a03dc48b01a9006e03d81d7003501ee00d849121ba006e000803506921d9400d8675015a443409d892d13be053c33a8765001e37e46c28f470ada1bdc5d5955301362c8c359807b03c629ec1818ae6827702b488683490036000433a800f1bf23614075c37b1db902b61a4801b0cea000407580ad0692006c000876504e604ea0a7c967001e1bdc7a3413b8ada19d43b2800f1b0a37e479e8f47096206dc37b886101361f6487a86b3229a05f41718e53053201c2056c349003619d400080ad01d702dc95e8308815b0d2400d8001001e36146fc8edd09e23cf204ec2a700e20b841ae842902ee0d344f181d91501006e7ab800180363dec00080ad069206bc334809d000200d43b2801b125a277c89581b3031e03ac390816503320c843b281d1001e0e1c77f8fe70dee2b440a78a21146204ec71a40eb869219a401a8765125a277c1908765001e3bfc2b695530dee2c8c0ee8079166215344e180eb163106ce334832100e21ca43348765001e359c77f856d040a0a0437b81dd07722aa4598901515a106be782809d800202b40d9834904521ca4390809d0cd6000401a8765003624b44ef81e1031e05940cc832b04d206bc3d041b3800202b404e834904521ca4390866b000200d43b2801b125a277c0d981e1801e19ac3b280651e3a35cc6f381e10ada18a41578b230d660e1c1718fe720a108a600080ad045202741a4866b000200d43b2801b125a) (ReplayFast.packedGroup 6 0x167c6428c95025a071408f868911a6556464c407f80fe32040459133195a12ec0208caf0b6a327a03fc07f1926022c89984b9097601041c684ab01da03ec296802b00da4a3a07dc665156d03b668d8eed1a3a00b415a9480816700ac4758cd080ff324425d80411a22022c68791330b6a337a021c07f008602cc01382bd05da056a021c07f006603ec07f84b9008503ae27d80ed0ab5010e25d804100720e4c0389111057a44cc92484ab26f203ac2a2854b081a04ec02140ff897601047b040fbaa4603ec07ec0390726444425c82bd05e245ec92484ab26f22ec48e18529194e15148f5812d1c921b3c1ba879481f7454c07d84b9009a44cc3f3823d1ba503ee8a9808b09720af4026924909564de40aa8523074603ec6d7887b1cc503ee06c81410fea400c07d95091c1103ee43d8ffb1d5d03ae1ae84fb0db903560cf9233249502766e28dbd1b72387c0138121069a036484b94f4810f2c2411289a880ff03ac00784bb008200cc06a80870022547c6fc809d056a01fa04ec56f004a0c4c8044087806603ac06a800f0976010404e80fb1bee021c6fc40fb8976003c0208f43001e0c9c15a91331db5027601980eb01aa02cc01980eb01aa03ec00784bb00823d0c34283272266003c0b181a5013903ee0078f3881ab548c07d80d501fa12ec0208e1081fb022c70786650b6a44cc6dc856f02a5035625d952301f6033406a84bb0082009404580fd162a44cc01f84bb00823a049b981650cc219bc0388ebd088651c207ecb151d710356a91808b004a03f406a82b503723aca07dc4bb2a46022c020819301f6384425d804101163da425c838d004a12ec02081af05464de47f3914b0cc203fa0d7d4750cde3db207dd5230116064c0d780fb0b6a44cc6ea40fb8cca16d401284b1158a4d944ca903910be0e2412a8f81201e102c07d82e9103a44cc5fd8bfd100d06bea91808b01aa548c0458e0f056a548c0458a350cd20e347b54193897601047b091331ebe16d477440eb839a548c25d80411b3a02140458d9b0cca13044319003226603aa0b2c2610562479a039c0730c51058e15a82b71d99056e58a801082a746146dc415185764b8a0a1c6f105fd04169c38104827715bc75a410580da406a07fcf931c2103ae881803f2a123482019c0eb006633aa075c033155e378203ccc25184201e2027c4bb0cc219a40054033809e00cc074c00f19f500ce0279523020a32ac8a98151011612ec01982d31262485c0aa80e90cca03fa074c5610116050c25884c310d22014431885b10c241e429a84bb01d62f3c08f84f5038e148468f853f08421bcc661872102a500ce25891530ac2054404584bb008200cc09d80e882a71a241854151a2a612ec0208535006631e20a1ccd3179e32fa082d52301f2050c1bf8104829b32bc65685b52266327a082d523020a320425886970c46320a0a2d133190d04160a281048227022c089414581f2050e0458d170277199468a4113992e199464a410581f204146408ca3195e05f482082b70285041603884b10ac2130c430900121ea44cc045810502fa09fc04b82b719c5041664b8c87192a1cbc159911c81f312ec02040eb9782387a074c0eb01f2130c4309079200203a207ccca319922f3c65b40eb81d632ba074c15b01d103ae66a8bcf198103a611d8e1e81cb0ebc0a840dd8d2e39da06ad1331dd902e62d08eb8816f1c541ca8fdf1c91013e557804e813b009400782b7056a3b3476f8441292219a41279038811712e42448be70115013e027809c81571cbc0bd82b3039d02769578d2c81370adc10d408b8d0a12241388b8a810f16d403fd1331b9d01ee130917080f322c4776404fa2a6313c02792231c3d013e91180330021013615e93792492051c2554033857a4de49248147224d006e0b7834329b5003606c8ed4800b0afc14e4001800202840028079001a481424b8491003624b481085b70b4e180c019804d1e2a013c007807b1e01013e0008005001a124400d8f05009b028424b90210b4e16dc3018033125a063c90280790cc20134189800f009e07345d980e11db9013e007855f0ada3144358404d892e00d423384f92042169c2db8079014201345bc8fe9264a013a026c04d240a3d5a026d205125a01e40268661092e40842cc802b012a1f5c44e86350e42317424b803508ce13e481085a70b6e02847f4804f8d8219342554033888a1d140e485790f5a1bb47f4401b801a001401a8391000a01e40198d6d0066006c000800d0d02124424b9205000a01e403f4033801a124400d8313240a001403c80010d0200cc043833280671984027401b800a01e46c58001001a1a042488497240a0014782902900f201340198f3100363d349ff92fc80ff003c6c28d5b055201fa027c1af009e003c2b38f448067380c6fe83f31c0900360068001029e0694002400d801a108c0f3400d801a001403c80330399013e007809a8067013c0eb8001000a053c027803301160c3c006408b809e075c0008005001a010402780790cc2280c0078163062605340f0404f80824374027800d001e38cc77f404f801a0104002800f00f20c4c045804e81372ecc6b28ed88117003c06e8f40801b003400280791b15003678280050002053c0d2800c80f302dc95e400d800a003450180411eae3d3472c82af27fe04ec21e400d8082)) (q (ReplayFast.packedGroup 6 0xd7427d899080cb002c3b28573020500ce91593d10165001e0038065040d001e007806519f600cc17d80070c4a12ec25c8085010201e42b6805b0156002a03cc08500ca01e2040c081010b00cc04280e1000d0216042806501d102160328c93010a00cc17d80070c4a12ec02d809d010215b40a6409d810a016c01c8065040e001c019866d05f612ec97d886110ce4004406882b01124cbc04ac07119c2099c68a408580ca01e425c8065040e00cc17d800709764bec4308867200220344158095041202746778cdf1476021204ec15300e102567c88710810b0bf4687408180ca15bc66840658066003c003866d0c4a021403282af010240342da851901fe4c9c6e74081810a03ea032c4bb00ca00cc17d80cf010a020400780070cda18946938d8309622b149b9826509820b8c6ad886710be218c75f882b1f02400c6b9819925e2429ca198253062a067408a8011084207940f6815503ba08aa042c033012a09940038219012a00cc13280070cda01940428a6a812b00cc003866d01020254157802528ea383a04ac06501022e0c5c2809d097600cc17d80cf012a001c3368117071a053c0a2409d813a001c0198ff921ea218401282af010219b4a3a84c70ac2382204ec065010234bc5578d94812b020401980070cda06ec04a809d01fa0abc01294751742045a07ec09d012a06ec0328081170a045a04ec09500ca020400380330cda02746a883191b89027603280810066001c0ad886121ea3fe46ca8d2f0962019404080070066545407e9147004a027207ec4b100ca020401980070cda07cca8a9147013b35045018d78812b00cc04080070cda3bb40149011207216946e2406580ca02540c68843013a025407e8033001e001c336811b26e63b6a04ac09d0066003c25d82fb012a0d02032c03300ca084c07ec09d01f702040078f4080cb027401980fd04ca03ec08d85370976001c019866d0c4a0194007907f1bce0b8c156942082370274019800f000e19b431284bb1b9e04ec7c885b881f7027400784bb068203f404e800f1be600cc13280070cda046c07d40fd813a02040078df6815704a40a7409d815603f4019809d0426027401980812022001c33693111dd9027605580390066020480882fb0516001c33686250976059404e838d13be053c59c800a813b215c019808120220bec14580390976034c7e9926102aa04b4a9d809c82cb020470740ab897200cc17d84bb02ca0824055803304260594055803304ca0204003866d034a08bc6f48dd3055a04ec58e84c1093e2f4c44c900310ba2c1c85341a58156001c019866d250a04ec6ea41659f2200cc17d84bb0e2102ae25c803305f612ec0b2820902ca020401980070cda40447768029207238240558dec82cb05940408033000e19b417d84bb03264044776802920723e446e241938a6e034c981416580660bec25d81b5012b54b404a415b810200cc003866d098240742588e08812b00cc04080948283009c85090a68277218c8018861101a09941548029044d03ee602901c815715840554095800e19b41194081812a020402d81cc810300cc17d84bb02b6022451d83130066001c336815b09822184800907901f604ec0a080810a6e01c20adca3b0066003c003866d1bea4c4c76d40fb8066003c003866d1be600fc25884c12592218c171900322ee03ea0a9c007006619b497d886120f2400404041418dfa00ca04ac033000e0abc012809521ea218402d82fb0c4a12ec0a0856d00161a040078f44828300cc4918006827700cc17d80070c4a12ec6158113205103e60fc9056800f001c07c800f1e8503fe25d806501fd001e07c80071a2d044e340800a800f00cc17d84bb000e03e40ad8113011200cc0768153098e218c80181408227001c01c815b01f200cc8088113265e384477780ed00e20bec25d8aad22ee1f2c801882b10c60c54263842902760536005838d029d044e01980f902b6053480881132622168a089d0110226382a0adca3b000d054e2b08f60800f00cc07c800700b636841098d30800f03e402d8033000e054c0b2811702b505965d2900d18f5056e0768025202240e47084153806603e402d802502a63e4c9578e0a82a70ecc1d6803f064505361d9867304d60eb20a2c2fb20220a2c4844141a1563da2089d383250903fe012841724f903f699684b9095607e4161926310d503ee83f8ed881db0bec25d86610cea002a03cc5611a19010e1799142806700cc0218cea80e71fa48018f1a8067010c03980331bc212ec0208f130976022425d8041001e01e46078c0b1d82013c45840798976016c020804f00f24dcc763408990860b0c851403380e6010c01984bb1bbe010478780891e1a2b1443d82e320fe3b12044c00f14763bea039c04301da378425d80411e260c3c01f84b10976010402d80fb00e60094027927d01124b22039c03f096201cc6b740fb8976016c02080fb009e00946f7903881f7548c5b78d5710f609446b740ed808600cc785407fa70e09fa021c04301d2010c019807f01fa32a425c9153199e4f9443087f3057a49242559379009a055429183a3122d02ce0cf953880ff010c0199523011612ec020807f01da053489984b109760104a6f808b096203ec33280b281f712c46698eed0ade4ada076c4bb019a022c0208113028a12ec0208c97192a) (q (ReplayFast.packedGroup 6 0x42047dc8565023e002419681c302c6035c934401d8faa420400e423999f6489c65e4003823e000a063c0c7197e489c67e40c7818e125498f88ee846b00ac91342338576058a117c49b119d08b60b18165113d018e243899b00c611a2115d20f001108a62b280270012006c43992a90179089e8ff835d0dbe39220aed13d21d503560ae80d4844b086c4d489bb099a235210dc66128d2132c26788d08433066c219897712f6133446342178aca346c00d8cf284273e440b1420da2b60002084c531021100460148010841700ec1ce41b1890e06c2019d5190065082617d800a840f4ebc0204205966e01020fecfaf008107de623804083e70ae402041ed9f0e01020f5c67d008104de09b8d3483cf1b8c11c41e18e2a1d3a0eed3a51f8e0f3a0eccb0b0e2a1d3c41685b708c9075e2bd908e83ab1a6c0d2919111c604d416a919283a314f4926853a80070ac413f87d70fa6204c3f5800316da03be38780ee81ef0d34077851101ed03be01680ee839f4f6400041cd80da17a20e4c2b70131071625b8040837b25f42678976836b061c0da8163038a04cc0b6834d084e06f44f84133830e058c0e281328223044428341c586ba1b6436f9410837b504c1cb414181b205020ddc0f31ff603a20dcd2050926032c34741b3892a4fa20d8c4b509024e4c00a899a835f15c49fa41a589264dda0d0d1830333067c69f404f8052013a0b8c2b3001d001e00393fe82cb001ca444163800e3c7a0adc0071b1d054e0038c58829f001c62d414d800e315a0a4c0071a7505160038c5c8287001c7ad413b800e3422097c0071dc904760038f568237001c7844115800e3622087c0071ea1041e0038f4e8207001c7a640ff800e362a07ec0071eb103ee0038ea681e7001c68240f1800e3c12076c0071cb903a60038e5881cb001c72540e3800e3c1a070c0071a0d037e0038f54819f001c79840bd800e3b5a059c00719cd02b60038ee28157001c7614085800e3372040c0071dc101f60038d5c80d7001c6ff406587f612549b58947128a145428988cf267a2532031d3bd00d5013e37b801184c2167c0318ed10bf1003e08f81bc801313d4a6e4007800e00240078df5000e0044004c4bb00120004040403380a2122c7b78fcb27e607f44ce933b04d9004602784bb0082001c00480010022003c0198d8501a23c04258856f00ca0e8409781b11db9019625d800700120004008856f009e010400780331b0a12c48cc4033809e12ec004800f00823c040768065009e12ec003800900020044007804100663cf45e7940d1ca5019602784bb000e00240008011001e01040198f3d0ade3c0403881a1276900ce25d800700120004008856f009e01040078c4d1e0206ec01a811d1dba0aac7a38497074a281c9f985a709da13e48d680ed023e00bc7f480332242394c0c38065264a0422032c00909760104032865101c9013e027946d0109013e0278007097241242eb807d00a2122c0a184bb001200040dd80ab1f964fcc2e081fd235a13f2055c04f00fa001c028848b1ede12ec00480010155013e0568085001212ec02081cd009e02cc5e7800f01e102ce0078007006a4cbc79c40ad810a15bc00784b109760024020804f098621a44028efd1d5a01c2055d22f020e034401a9022810b12ec003800900020044040c07d00a2122c7b79017052203447e5814927e501f600384b92092175c248848b0976010406f401f89ea0202004d1330012001c25d8041003e003c1118df8803f12ec02080070446007c008946d0109007e00382570976010486e800f001212ec0208f42803b067ca304009800e12ec02091330446007c004807d0156003c00e8df6815701f400f800704ae383a03ec01f0012523c0ff9133010a12c403e801101560076008800f291e007434b8085000e125c1418685209652442b781150842386c10540ab8976010400380351dda0ad4059894880fb021400f80092266001c12b80c308823bb4a38802d056a02b200fc009291e07fc8998007097601042ee8b2b00fa1774004948f03fe44cc00384bb00822cac04284b1003e199400480ab29d60042055c085096214d415d82f1000e12ec0618441065e1a248148d64803f177489980070976010486e801f00fb44cc042800f0179007e070808500121a5c899801f002216d400784b11c4e05640cf92e526c9007e00785dd0012523c0ff801f05764de41789133010a001c25d9495008200d4061844106520cbc05586890c1e063c7f3894900fa16d40f28bf71dbe043c99280f28013001c067800881c3001c067c4bb0082124489990dc8167001c24b83e51dd90026042800f000e00d489980b30012379c6fb8dcf092e00b4503833f08cd00260048011010a003c89981630ade12c40079009005a3b6a059c665010a0024008800f2266058c18980b3017b16d46e740b3801e28d43ec81711d99002600382570166383c0598df5226612bc3328085001212f443090f50675002601584af00e209743e788551baa167c071826f00124932059c00704ae003c7a091330cca021400784b102c65142055c00f0b6a3b6204ec2bb074e4de200dc4f5069a047c00d4085a26612ec02080070446001c0078f9f1b01020613f87d30fd61f3c42a87d7102605dc1a682b1005a038c05e80f70bc6516a032c4bb000e00040324079a3fe) (ReplayFast.packedGroup 6 0x88c9ed810a801f0474004c009096e20fc00484b7001e03849bd83fa801f002425b811f000612841fd84950db613b4a35870320be06b4007802f005605ac7ca82af066a489c3e9931f011e39b2017cd9f0332437c517400f801212dc00784a1092a0fec9b58035005e25242c9849528d60fec25086db0e0600d425b84ab26f601944d18067020252e4010402f89f216bc01786ad0d7247da018cb7d170244f2017cc43188a44f2007c4b721c24ec437785d7086e47dc1fd4009800600240078491023e281c24b83a5125a169c9f984ed09f200c407480ad019e00bc3a540318062047ca818145015a1b040da873b0211003e004849100060bec06882fb01fe033c24b892d02d60abc19a88e7122a0b840c4824e8013000c007811f006602cc12780cf01d212cc02589fd01b2055c3ee87df0fc201343f4885921024a7c0e0802f084e002405640b3823e061ca068843036a02b2007c2fb01a20a4407f80cf00563e5415787d70f9e1f4c4098f8110aa1fac45a92cf09fe1714059814502a609342018163001e098c0fa40a5884e50fa047c85b035d002699681628007000c047800919d63fec71d4009800603c425b905f0011023e004808f014a12dc41f40a5800603c2047c08f0007000c7cf80a5000604b400480bb037503562b880fc817700e41c9811f26560b3c09980ac814b3ea4001c0a526ce000c07f40a5800603fc001811f025a00249ed80a5090e06b40cc8980814b000c08f80a50966324c01381a0814b32347fd8d3881270bc4a5f82491f7900260048f0b0012024c07840338066088a049c093014a02ae24a80bb096e3e14a1c903e814b002404980a51e25013e331804e814b04b408f84b7014a0354055930300e21cbc46c80eb8e2a082a06ac0d50aca131471d8ceb0b2a08ac03840d58aca0a2c6758def0485029625b8039092617842db925b27e5028e01c87e31166266a049c009011f000c6b6407d89420fec00dc6db169213f2004c0030012006c9b38f9f0229006e004800300364d9c7cf815a803700247cf800926ce44cc00d404da466499a00dc0030aca01f400d8163023e131434b8148808f1c9c37b8b0f0e2a18da004c009023a3ea400480031b3900260048fa9008e000c6c940478d1612dc2b28047157a03046258039025a028c0528fab02aa0b4c05b808f0126047c27a804d138a26cc29f845d10e6270442d83248127085c776408f82462364026c72f00e1011e0018c93025a15940018123009a023c02384870362175c049803b21d6119c36d84fd09c24c72049c1231ac2366c2cf84f5134e459c4d0408f8102048c2b280478d2e011a026c1230aca0862023cd811a7e12cc06a4009800615fc004810301e6011c2b281230972126c09689a4808f03fc08180f30aca048c02692ff01d10026001808101fe033c08180f30966159409180d501d22e5c0b1912f0451000e0048f1300064d9c00480470126345a023c047011e000c004868b096e03ac82f8cc081d712dc01292210f864d447a1408f811e011c00184b50012121c34593b709a606c42eb8d171cd64dec233803b047a14b40c4937b01d653c2047c0470012000c9cd8493025a0a5c68b823d02d625dc0c48e6a808f000c9b38009003b3d8474a8d168013000c25b80092a46007425083fb092a4d9c023808f0b5e03b48fb8be7046a3042076c19f0b623c2a047c00300120074023819f02b24d9c24a83fb096e023ca358f150ae212ac0d685410a922722063c0e1016b15047da408f87f613b49b38049011e159405a408f9d8a023c77d40b582b220c429383b11d81012624881be808f4d9c71d401d801203b400e809319d50076001800901da548c89984b70d16024c0cf815901de00742698487023e00ac8128b11115a489c06387d70f9e1f4c3ea849d094a2d3c66d859f113a204c7c08f7d027e1fac8408f83016a011c94182b502e218cc09e8215042207040248407061a0d2c42440ef811600ac11c401d8abe047c00e902481db4dc465e40e5a8721352071ce951979033604091670b2206c2049c159004a435404940098006033400440e1893242b2066d3db09420fec36d84b72a4609149de91d70955026e8eb8fb48013026c0019371001202f204dc09b00064dc405ecfb50a5a343204dc003025a024404d80cb1f56047c055c28b119637bc675409b80061a5c2b28fb50a46026c0384081aa46022a001c11d000644cc0784009840205cc2b2811f204a13d460187d521023ee40e381c30012497429f8381050a068c417400381e202040159523000602ac86e80b3019d02ae01a802b092e022c81287d30fd602ac059d22701d102ae05e80e522a22f62001c0810d2e000c015816302ca0adc0e487d70fa6204c3f5800f815a037c2cf800e810b1a5c0b14003892e1a5c0b1800301590206040913326e202ca040c11f025a0244066802b01c602ac042813b025e050c0b591d90d7a231c7fd80ed0101021608f812d012203349b880e1010a40942cf82b50fae1f4c46688130fd603bc11940e3aa4603c407180f281db1f1407690f5031208b2071c08b0056487c41980ce8157046c05980ab04a6038a040c10f0102041c129c70521ee1af2128c57f035a23c4127c19f01d1090e4c284cd130508fe86a8a9a847b00fc038807f1ddd08ee15d8f7281af1f4c3ea85230fd6)))) (q (q (ReplayFast.packedGroup 6 0x1f2c3e184a70f763e0442a93510c3e18847c592d913ca198420585010a0617240f385f88147000c0048d4d009a44cc0fc8d4704ca028c1518c63053e35241d48e1f026e13d406340a3800644cc6a38667001e013413280ef0196352c25980091a9a00fc07084b7261e0b8c75f8d49185e03ac1c789690d0e3552026c0ef01c9003e0708009090e013400787e2810328ec051404d819a03bc07080090006013417d80811d65033607080090bba033405180e1090e03349f987e3096e2f9c2d78fb52a6a0b0c0fc90cf09c21c7416d40cd81c2121c07784b70012033423284691f1a005423f83cb02023e1407a93df0195033607d80cd02031a2c02640cd8bba3f740b48fb5090e12dc7c280cb05f63ef4066913b08ce14cc00c86972202066c219831f13a103ee899804d8196013207acf851602032c18f85d481df0384004807c81db12dc1e092c281af3a8c8bf8ea4808f0f0c74780471e29031e0908140813f157c97e408f8e5e512444a889b10aa3ee40e8405589720144245893b231a11fc9e58169133d002606380390012027c90c400980120164063803901c212dc02a805b074a124c341946b011d0156001800900b204b407080c701ae4f6c70f803f007201547458eb51d3e009c09084b322061f143e187e910aa4cbc0388eb30cce4b648ce850d0449015625b8059090e2f9ca35805501da0d8c0508bdd17d2548c14786712065035e06b80e08013031c001800901c103b625b8039090e1f8c4cd946b1f8e13e48fb937b1346164c088400980123342071c09f0301035e7d480c7818e035c07280e3007e0412072c00319a1031e001803501ca125c23380c701f5039606b80e301c21254a3583fb274a12dc0018eb31d6e01b437b91c3141d038e9ed80e1800603ea06bc0031a9d03560018e8a80cb0c5c54a401d83d607f41fc863e80070074001804103d612dc03284ab007226c490d809f032e034c16f91051c92266c052864281a71384019409f808212dc25581eb0a8a152c0f9809f0c85019e02084b703d6124c8d78fab0b6606e496288e3063e3dc43d181d480cb00740d680651a6a065400180d3025a019c08f897281a709e402040d182fe3cb205dc2c9035102ae02084b703d6195c31f87af0f5617f41cc8438813747fc1db4067833e06640718e6080cb000c059801d00ce026c0968041096e07ac05580cb03e64e9c25585430a56019431f40b3808212dc0f581a501ea4b12055c03700e62e72052c24b00264b1a039c041096e12ac2a180730a52151c166409b808212dc0f586e10e8215d487f946b0196117495190b2811f091c25584dd26120d42039c041096e07ac255854306a2151c23b81f680cf000c02084b7092a0fec9bd81f680cb092c3b1835106e6212a00ec003008207ac25b8247095614bc296801d040e00e4019846d1336137413a40338d860e1427e401d8006010425b84ab0a4600742b292fd0006010425b84ab0a5e14b400e803302ea01942b281eb048e324c5be82750c7e1c840338d8126a21f0c43788330a7e008c84e406783d6010431f86c31409019602084b7095614b42978066803b00cc0018041096e12ac29681eb048e00746338d931a1a09d401281fd054608fa00ec035240a010425b84ab0a5a07ac1de81b3092a00741b1836f067a45841448c6a8067000c032807300660bec0018041096e12ac29681eb048e032c26b81f30b02013403887430f3e09d423084dc80e7000c02084b7095614b429780030082019e25083fb0b7a13f2019c003006601965a18070806700cc03885650006010425b84ab0a4607ac123952304ea07f4a58863f05460b746b6403380e2000c02084b7095614b40f582472a4609d4a588f0a803b010425b81eb048e09d4250401b85c20cda007c01b27e5002625b883f0155000e004811f0006003c08e8033025a007463a8d171ec23fec2b2816f09ea39ac04d80710b0e1ffc0398800803b00746ce40338012003c03e811c801f002408f800305f6003c0968065007200cc25b806709ba023c2b2816f09ea131405280710136393c65e80271066086c9cf409b830a3f4c4bc897b048a4ef42668fcb0db6026a047cf391a1a12cc0258ffb22ea39843e587c310563e0442a8fa113ca0b8c2e2894f20fe196c21382ad1dd2198483e406780721f8c00d899a8067034c0194065823e0bec06580331f560134032856511a2160434388d50cce366c68a89c71e81019679c8d931a1a012c5de404d896e4e9c24380e4806715fc46885650205003e0048003001e02ac08f81030aca05bc27a80a5129e1314074400f8012000c03e82fb01a2040c07f856502e64bf401592db01ae0942004c009001e00cc9ed8d171ff639aa019c00f001204b401984b700064f6c026868309264df49f9404d835a00e408f806700ca0644026819f263e32f4038866704ca109c15690af22e901960328fd280cf05b43fe406592e64c7c33381bc809b23240c8809f031625fa019c00900060bec065800f025a047c7d593db035a23240cf8199263e32f40b5802f855e087a007c009025a000c17d80d3023e00bc296811d001e449c11786810b0a0354468402f849e06b4464400f841219ac46a4009801e12dc41f800f096e00241fd849528d600cc9ed81ad1e8600bc9bd80e0805f4e9401782351cd500ce1fd84a12762) (q (ReplayFast.packedGroup 6 0x99425b8687167900ae29a84b7018a128424a9301266e135c6cf90df0e4e011c0158b0e80ab001c6b68d9b002214d407f84b70006121c00790831926367c01f90df0e4e01340238d60809b00c47cb9154800b011c43c8967099a0012023c1dd21d62c3c2e081e0807b430c4cd403185520ffa007c0c527da0284007401181fe12dc00180110d06124c7eb8d92802303fc25b80070006366c6c98d6d0cce00f46c0804b0086324c1328fb5025214a42958d9f21be2df45c08121220600443e58d610f7600c410e85f680870314832403d9ada366c3338003090e073c8418c931b3e00fc13281212206437c00887cb1ac200d63dd90c721d500b69d28fc71409007e24384b7007643ac2d791f71335003e01a80632761001e00180070013032422f93b71f561a2c25b82f11f7a452c1248fe70541001e004800305f6548c003808b04ae053c0a68047019e03cc82e84b30f9e0b645468f8110aa049c08c900f259e102c120910e800f0024007801f000e03a40218167008e000c061803d019e12cc0259133015a00b404c87cf0faa21547dc93f703a203f4397844d0d1251c40b1401f801e002402680cf003e037a023c2b5008d007e2599133015a007c042404d800600f4021d1d901e500f606180548013003c00180ff096e1a2c064845f1f5613646cd8d9f21be1c9c331853509ea002409a93a5105a2cc2015cfdd0c6d003e001803d001e12dc3459367269e032422f8d0d00060c9c151830115ea452a007c103007a00ac001803d001e095c079400f801e00ae01f8105064e0adc042400f805603cc00180c300aa010c036808d01be03a406780fd0cc611640259133015a0ad42cf8e4711521f3c25282f1001d010e0018183006a277c06f80fd0dee44cc056815102c601e40bb834d13f100ae079802b000615e4344844d28ee0beca918035018601540f782f502c62a1412e81770f9e1f4c42a87eb008603a406780d9116a03dc023d1330159010e06185790d121134a3b82fb2a46060c03b94c328de06ac0958042807b000c07f934f1b25003e015842c801b404482a400996364d5c58c400594de29b459140038012000c07084b701de00340f5803d000a46d420a89b11dda334c746802904b200fc00786151d4100f600680e1096e07ac12380ef001217740268005007246d420a84ab05160b2c7d995270c86465c2d5800f0e2a029493c86c101aa1e4c3cb84e109ca0432002c005009a00fc00680e1096e07ac0514005800a013400480031d3a47646a54005801a07ac07780e1096e121c9d384d301960bc48a594b3000a1e5c7f3400f896e12ac01c81eb01a6266a006c0ef01c212dc001800f007a3ea40068047011e00fc03d8eb91d463a3c7408683273e455203dc0e1007a3ed400780ef0072137425b807b013e124c34185cf0bc24fcc12381fb0b6e13848b7409f811e000c070803d001e03bc01c84dd1f6a3ea4006807b013e011c2598459007e148c25b808d17be2f6c7769011055245543e287cb0f86129c4158f8110aa4d4430f8f8b13ca22d4330868705ce0b9428183151d76172c21791b0813f00e425b8e8d179a124c34185e127e613840fd8719224101ee00680e1007a3ed400780390012000c03d8ea0811f00340708fb501de00f401c80090006334c03dc4930bc24fcc2db8a44808f3ea47da939b00c100360018eb501c203bc007803d1f6a3ea42ee8061001a00fc00184b7001201ec259808f008e0994333809f0b3e0aa48aa930f1f321f143e182e303e240049a8829b22fe5124343916a813f03bc01e80e11f52003c7da85dd00c2000c73f404780060024077803d01c23ea4007800d1f6a1774030807b011e0a2c01f84b71cea098404f8fb70f864d443438fef008e3f2a04fcfa91cea167c2ee84b71fa631b403880b70e5e297c53c845d09ea299a047c4b3007e17743b48e7d1d1200a42cf82a90cce43147cc930f0f8a1f2c0f882e320022034415829b05fa0b1c749407b807e12dc74e8e851cf20994333859f22aa0aa43e287cb200220ac3dd80d7062201ec34391f880c300e4161907f03f2433c42182f7028e0bac1f19071046e317c0af85af0b82015c1188020801b000c077800f0bba03847da8523007a3ea425b8009199e33546658cc70966012c333800d198a0a2c2cf82a904b6018498782e3011e1a1c7f784d119ae158c52a408f8cb64d442e2888880c33f4c6368155011e3322006c523219e210c0a38155001a387a01ec00f01de03840048003007a02e4063809f00c2271c75840618006002407080ef0172031c04f803f01ca03ac03080cb1f563bb474684490e09018601284b70d163ef49a885c50f9e4654382806102fa0372075ceaf1cfa1a0c076409f9f6a148c74e809f1d41039605c80030012038407780c727363a844e38eae818f3ed42918ccf19a6027e249809f215902e607780e1096e000c6a58d51190a088434180a3a6a230ca01ec00f01de038425b80030bba028c6a98cd51d4600f4747868b226602e4315403d807a4742051c003001e177407084b7001201340518253019a031c73e8e751cf21a2c7de80930b8a39dc0be9194818f000c02680092266476406340cd804a3fe41328124818f3a249c78e9c8147003c026800301c23ed429184b7011a2d946a584590966028c6a2802904c2167c7d286130f8a) (ReplayFast.packedGroup 6 0x4e44008c01d11c5002e000801f03e6000c00581d3008207dc24384b703d612ac021802a801700040058013008212dc0f5801f03ee121c96280a503fa00c400181f3018a12ac1a880750086034c23689af0022005c0e585db02964ce2021c001008212dc00f92c503ee121c00981eb09560d441248075001602940fe8031000607cc0628fb10a8e01cc8d981df06d626d41508653014e07ec78a90111a01004e00580010e82010400f81f7090e000c0f981eb0026074c7da802b80ea034c4d74013801600043a08041096e07ac25580d30002002c00f8003008212dc7d881f3018a004c0fe82a303ee121c25580750e821d0c96281eb2366214c14589b50ed201c4015901102f6020c68a402ba93a2a346754013808207dc24384b709561cf43998743258a07ac12385bf0b5618f4230824b0026137420991d700e2436c04d401f80160004001801d808215ec2bb84b703d612ac38a801d03da078c0ed801f0052034c2324029808212dc0f585b3000d007e0f58351008212dc12385d7003e034c502401f8b7a18f47f8948723ae494486184e50d550076020857b03d612dc25583510aee121c24980a5003e00740d492790bb60dcc963401f83d6010425b85770af612ac2438493014a07f401483f707e2007a014c0410af612dc0f58487092602940fe84cd092a15dc0158028803f06a493c400b800207ac02084b7000618fc471801f03e607dc243845d0496004c25587190ec601d400587b2803f000402080030af615dc0f5863f11c612dc12384ab000e4e9c0f181db090e18fc2df80d31336005423f843709ca141c92883690e321c747f183fd003d00d602081eb017e01ba018c2951fce0812015d2c701b60dd41b2813103c900a605d9278803f017c03480d080230de45f9850b135d003e20489ae8017077c4d740078496004c57a40018006000400580bf11223f5495e8755000e01c47e98f611f523c4c0018f6d0e56158c214948c80170474003c0070006000405f8fb500723bd47ea81a70002000c00380bf1f563f5400580391dea05a47ee837c8017001c00089990005001e008800f000200e4003803f0006002c08180ad01e200a412c812100ba1f141988212801700440078007007e0164000819302c6040c07884f5001602c43e2910280171984335800a8023000c0008fd5031a003c00380591f2202240b18227002202b407480f104b20d340b08121139a25d45f9839a802300040018f9102c6001c02c800f011200e40c680a90546417c93184ad015a03c4067802904b20d348788613041e1f140ce9001101a426ca0582fd0746037c19c8010801f00048a98002800f03cc000820d00050016090804e8003000c0008007007e00146ce800f27363eac77780c923d23c4a007c007000236740128005096e00fc001808d1ed2003c7a184590966007c789826521d2184c3e287c3033a43d47c088551f164b3c17185c50cbe4d443438fe70542414414e81f114b20a8c3da8e6b02720262007cf6900b2121c00790831e263db401682650dee19c482a8a5d0f9600d4145401f8012000a007c0c9276d001e0008003000a345c24a80c526023eac7b68ec91ed1001608e8001800e0014007801f0bba000401f802b096e1a0c9cd80311ff21f3c3e9900326a2455476d4031800617740158683096e124c7eb8efd138e3c2a015c0cf01e2053c0a684b3055e3fe454682d90fae1f3c3e9812702320b9c172889d10aa400c1b092cf21f6221418285088003000c00084b70d06124c0eb8fab09a63f5c0628d0d19d600ac68c401f801e00140038031003e01647fc80cd009a1f3c3e98f41096e3e0442a90030966230c96790fb26a20b8c2e28def0d0e03e200fc005000e003c01882af0006000425b801f19f63454333804319c2482c2cf825b0fae1f3c44e882b0f764d4431a83150bf21a1c3bf8d1880873ed468a8667009612cc5a98b55096e0abc0018043008e32f403680970f9e1f549a88fb90d0e4fdc68c4047855e280c8c0807109da05f40db809680873ed468a8b5316aa12dc68680bd0aee04a4294852b197a077468c83d502ba01b495086f70a8e470c43c89d6800300040794031800600c46758efd0096010c3e88f0a80873bf402580f127b60412018c0f1096e3c4424a8043260200c47858f150dee1c9c02340318086393200fc003096e010c03e400f80b6003a008c11301f9003e0018007001e001401882af009a121c841801f00223fe406687d70faa3dac44e8fb90ac61c9c8bf915d0b32129481e8a0480230abc68a8d190cce015467080112415015601d899b09da0f6200fc4b90006003c018804d090e2f9c02a803f004a3fe406687d31ebe31c4801812100ba007c6f74055890e420c01684b917ce003c6868d151a322d4c33386f720be3e5403687d7113a20ac409811705160254670818f04b6276a026c0df019a03ca018c003001e12e4a918c1f19d63c440788253090e3b1c841803b03ba43ac2d78f151336554437b894d23ee134487c8f0a80233de4018400f80024f640074005800e000c07f84b700220014341849303ae134c6b68d9f005714d4335872703b10016008853501fe12dc00380031b3635b433380551b02012c0158c9304ca018c9068d9f21be1c9c0268d6103ba0012031c0ff000e35b46cd80551b02000c008802b1926))) (q (ReplayFast.packedGroup 5 0xcc02b81eb03fa1b8431f80370a96151c03691b301060c7c145400d83d612dc2ba800c802b12dc255946b03ee00a42a084648007012c25b848717ce000c01981eb03ee449c2a185290a561abc31f8069292a4942001c0030096121c87585af0076266ca35802d096e2f9c00d91f700a2028400b8063003e1ea421b8663010d000e0258487096e00549f98002802b006c00a805308d246ac8b385d708f9006e5f3847f090210dc2eb91f68007015c02580490086121ca35802d096e11942338169002a11fc240899f0bae490c00d80032aae01c4015803100c2016c03682b5043d01c6021812300e1000e001804a8037015c0258577269e51644d5801a80e3032c467406ba7b6012a033c5710dee19c40334025804a011c026826109cd019e03382d0808312d424384d280670714255806b0a5e417c0f5803300720714255806b0a5e14c40f58247040e0104724899b00df1374928406b83d63ecc0f580e3038a07ac03587151f5901ae0f58fad00d607ac0e280410c7a3fc49b18197242d01ae5a181eb05be190c39c8203038a12ac86182df03fa44140208039133600a2034c4b71fae032c7c24067899e134457e4001800210aa031c001174501860008dc680bf00046d8405d8002372202dc0011b75015e0008d2c80ab00046fa404f80023782026c0011b85012e000806a808f00047074043800232aa01fc0011c0d00f60008e10806b0004709403180023712015c0011b71008e0008dd4803f00045cf401780022e9a008c1eb2aba0044033400d8a860032009cfb50026007c00b401980063ed425b868b22961c64a4786970126006401e4003896e1a2c8a58fbd05e22ec4a4a93db00062b7474894ab054247dc2ed80191335000e34584b70126000c243946a80433ed49cd84b7226600eca9a90cf00c21c742438be7133613840ae401f9f1a07fc8b3401785360a8417083ab0752430a009cfb508ce119400c8fdd02d20a6c15093e70a65002e12382748007452c178809d04761d8a000c003000200d4005400d805218fa005c0010016010425b800300264b1401b81f3018a005c3c981eb03ee121c54f81fd05461b3493c86bb040a0b8c0fd874101ce115c3a187a5006611b4011801f1b0200ac010819d03d2055404c87d32006003467d402b8fba1f7c87a900301324d84006c03f001900860578cfa803f0004001800b002607cc0f581f7008212dc96280370f2607ec3a08fb101ce1d0c24380c516c601c46b68ec100fe339200bc041096e12ac962803703ee121c0f582470c8618fc05585bd08c21d7c38484dd06d20d9c9288057261613a401082930cb5004e02081eb0af6) (q (ReplayFast.packedGroup 4 0x15401e804d29ae008a001c00300aa012c02380050942000c0068043000e015c03580450209001e02584a10086001c25b8e49001e470c7e9400f80aa012c060804f004e43143e287e9004e13b402584b7009a417c9d4805e800f012c003909900ad001e025934f009e099485487c521ea3fe401e4005801a012c00785770aea00541fd8043000e000c01c803b00ae015402291cb005601740028060800f012c001800f0aea005425b84670996001a00ac0b50095003e001804b096e005434586870786005c26a849508ba010c00794cf06d626d4132804e801f012c25b801709aa117400a86870786000c00740178096005434383c3001a000c26780170a0a268c00a801b08c6012c34383c3006a012c267868b096e1bdc027905f2386019c507804d00da305c02b401b8096133c34383c30d16000c1fd93f3025a0dac5f9805703a6213442581cc802f13e40b4803b08cd005602584b709a61254001846109ba117426c800d048e417c25585290a560f5400a80170d9e170c384859306d20d9c5fa4017800601d402584b709a6136422e80170e7e26ba00bc04b096e134c24a84d908ba157492185910bca01b402b80bf1fd90056032828a801b000c02584b703d6091c25585290a56005424a800d03e6011c00b846100dd005e02584b720be) (ReplayFast.packedGroup 3 0x600fc003800d0086000c01980570096004400081fd295e0a8c005400181ce00cc02b804b002207ac004800b054600043218ba90052001400e8040801705e4023821f009d00260f584b72a1e452c15f801900161952003c00d008600f4003805702f2012c8e78055091a011c004802f009d00260259133001200940114007801a010c025803900423ea40038023009e015412c90f10f8a1fa4198836d129e017a006c04b000601f2003c003009600cc04040058096121c02c80910362123406593a703da192c00940038006012c249955d0aee02cc9cd848d002a0fec9f9804300ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36693 : (runProg 6 (evenMask 217) (s36693,get4 s36693 0) p36693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h47 h71 h74 h85 h98 h102 h108 h111 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5136,Z883,Z883⟩,⟨Z1552,Z6386,Z1552,Z1552⟩,⟨Z2681,(R Z7148 u71 71),Z2681,Z2681⟩⟩,⟨⟨Z189,Z3786,Z189,Z189⟩,⟨Z1033,Z5432,Z1033,Z1033⟩,⟨(R Z1814 u97 97),(R Z6713 u71 71),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u119 Z2890 119),Z7408,(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4791 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1205,(R Z5775 u36 36),Z1205,Z1205⟩,⟨(R u44 Z2172 44),Z6855,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z3096,Z7657,Z3096,Z3096⟩⟩,⟨⟨Z700,(R Z4927 u36 36),Z700,Z700⟩,⟨(R u27 Z1395 27),(R (R Z6084 u47 47) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2484 u108 108) u111 111),(R (R Z7004 u47 47) u111 111),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3278⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3542,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z921,Z5187,Z921,Z921⟩,⟨Z1606,Z6477,Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7304,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z294 u69 69),Z3823,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5490,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1881 37),(R Z6736 u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2929 57),Z7457,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4811 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1241,Z5839,Z1241,Z1241⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6887 u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3158,Z7709,Z3158,Z3158⟩⟩,⟨⟨Z729,(R Z5012 u36 36),Z729,Z729⟩,⟨Z1446,(R Z6156 u71 71),Z1446,Z1446⟩,⟨(R Z2565 u34 34),Z7031,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3601,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),(R Z5342 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6578,Z1646,Z1646⟩,⟨(R (R Z2802 u102 102) u117 117),Z7344,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z395,Z3883,Z395,Z395⟩,⟨(R u85 Z1126 85),Z5635,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6776,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7503,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,(R Z4857 u8 8),Z643,Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5967,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2356,Z6928,Z2356,Z2356⟩,⟨Z3198,(R (R Z7787 u47 47) u111 111),Z3198,Z3198⟩⟩,⟨⟨(R Z798 u8 8),Z5045,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1507,(R (R Z6276 u47 47) u111 111),Z1507,Z1507⟩,⟨(R u98 Z2587 98),(R Z7076 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3690,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1005,Z5382,Z1005,Z1005⟩,⟨(R u98 Z1754 98),Z6618,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2859,(R (R Z7383 u47 47) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),(R Z4755 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5735,Z1147,Z1147⟩,⟨(R u121 Z2096 121),(R (R Z6801 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,Z7540,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z677 10),(R Z4892 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1377 27),(R Z6030 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2446 44),(R (R Z6954 u47 47) u111 111),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u119 Z3246 119),(R (R Z7834 u47 47) u111 111),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z821,Z5091,Z821,Z821⟩,⟨Z1529,Z6337,Z1529,Z1529⟩,⟨Z2649,(R (R (R Z7113 u47 47) u71 71) u111 111),Z2649,Z2649⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3486,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z5146,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6452,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,(R Z7159 u71 71),Z2687,Z2687⟩⟩,⟨⟨Z193,Z3793,Z193,Z193⟩,⟨Z1037,Z5439,Z1037,Z1037⟩,⟨(R u98 Z1847 98),Z6719,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u119 Z2894 119),Z7428,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4795 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,(R Z5783 u36 36),Z1212,Z1212⟩,⟨(R Z2220 u108 108),Z6860,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3102 u108 108),Z7664,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z707,Z4953,Z707,Z707⟩,⟨(R u27 Z1402 27),Z6098,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z7010,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5211,Z927,Z927⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,⟨Z2757,Z7312,Z2757,Z2757⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3835,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1108,Z5503,Z1108,Z1108⟩,⟨(R u101 Z1895 101),(R Z6742 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2933 121),Z7465,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z596,(R Z4834 u8 8),Z596,Z596⟩,⟨Z1248,Z5850,Z1248,Z1248⟩,⟨(R u101 Z2307 101),(R Z6893 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,(R (R Z7723 u47 47) u111 111),Z3173,Z3173⟩⟩,⟨⟨Z751,(R Z5017 u36 36),Z751,Z751⟩,⟨(R u85 Z1481 85),Z6234,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2571,(R Z7057 u71 71),Z2571,Z2571⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z5352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z6588,Z1650,Z1650⟩,⟨(R u119 Z2837 119),Z7350,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z399,(R Z4734 u8 8),Z399,Z399⟩,⟨(R u85 Z1130 85),Z5648,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2044,Z6782,Z2044,Z2044⟩,⟨(R u57 Z2950 57),Z7508,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z663,(R (R Z4863 u8 8) u36 36),Z663,Z663⟩,⟨(R u10 Z1319 10),Z5982,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2362,Z6935,Z2362,Z2362⟩,⟨Z3202,Z7793,Z3202,Z3202⟩⟩,⟨⟨Z805,Z5066,Z805,Z805⟩,⟨Z1511,Z6294,Z1511,Z1511⟩,⟨Z2604,(R Z7081 u71 71),Z2604,Z2604⟩,Z3355⟩⟩,⟨⟨⟨Z173,Z3696,Z173,Z173⟩,⟨Z1014,Z5390,Z1014,Z1014⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6655 u47 47) u111 111),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2873,(R (R Z7388 u47 47) u111 111),Z2873,Z2873⟩⟩,⟨⟨(R u10 Z471 10),(R Z4761 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5748,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u121 Z2109 121),Z6823,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7552 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z681,(R Z4899 u8 8),Z681,Z681⟩,⟨(R u91 Z1381 91),Z6046,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2450,Z6974,Z2450,Z2450⟩,⟨Z3266,(R (R Z7843 u47 47) u111 111),Z3266,Z3266⟩⟩,⟨⟨Z826,Z5098,Z826,Z826⟩,⟨Z1535,Z6346,Z1535,Z1535⟩,⟨Z2656,(R Z7122 u71 71),Z2656,Z2656⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,Z5172,Z906,Z906⟩,⟨(R u91 Z1585 91),Z6460,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2692,(R (R (R Z7164 u47 47) u71 71) u111 111),Z2692,Z2692⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z1041,Z5462,Z1041,Z1041⟩,⟨Z1854,Z6725,Z1854,Z1854⟩,⟨Z2898,Z7435,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z558 91),(R Z4801 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),Z5789,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2227 44),Z6871,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3123 57),(R (R Z7678 u47 47) u111 111),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z717,Z4963,Z717,Z717⟩,⟨(R u91 Z1423 91),(R Z6114 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z7015,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3290⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z5307,Z931,Z931⟩,⟨Z1626,(R (R Z6514 u47 47) u111 111),Z1626,Z1626⟩,⟨(R Z2777 u38 38),Z7319,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1112,Z5594,Z1112,Z1112⟩,⟨(R u37 Z1962 37),(R Z6747 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2937 121),Z7476,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4842 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1252,Z5869,Z1252,Z1252⟩,⟨(R u101 Z2322 101),(R Z6898 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,(R (R Z7771 u47 47) u111 111),Z3181,Z3181⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5026,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1496,Z6252,Z1496,Z1496⟩,⟨Z2578,(R (R (R Z7063 u47 47) u71 71) u111 111),Z2578,Z2578⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5366,Z992,Z992⟩,⟨Z1654,Z6600,Z1654,Z1654⟩,⟨(R u119 Z2842 119),Z7366,(R u119 Z2842 119),(R u119 Z2842 119)⟩⟩,⟨⟨(R Z403 u71 71),(R Z4744 u8 8),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1134,Z5702,Z1134,Z1134⟩,⟨Z2057,(R (R Z6788 u47 47) u111 111),Z2057,Z2057⟩,⟨(R u121 Z2975 121),(R (R Z7517 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4873 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1344,Z5998,Z1344,Z1344⟩,⟨Z2371,Z6942,Z2371,Z2371⟩,⟨Z3206,Z7805,Z3206,Z3206⟩⟩,⟨⟨Z812,(R Z5078 u36 36),Z812,Z812⟩,⟨Z1515,Z6308,Z1515,Z1515⟩,⟨Z2623,(R Z7087 u71 71),Z2623,Z2623⟩,Z3373⟩⟩,⟨⟨⟨Z177,Z3743,Z177,Z177⟩,⟨Z1022,Z5400,Z1022,Z1022⟩,⟨(R Z1786 u36 36),(R (R Z6674 u47 47) u111 111),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2877,Z7394,Z2877,Z2877⟩⟩,⟨⟨(R u10 Z481 10),(R Z4777 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5752,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u10 Z2124 10),(R (R Z6834 u47 47) u111 111),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7560 u47 47) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z685,(R Z4903 u8 8),Z685,Z685⟩,⟨(R u91 Z1385 91),Z6058,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2454 44),Z6979,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3270⟩,⟨⟨Z830,Z5116,Z830,Z830⟩,⟨Z1541,Z6355,Z1541,Z1541⟩,⟨Z2665,(R Z7137 u71 71),Z2665,Z2665⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5179,Z910,Z910⟩,⟨(R u91 Z1592 91),(R (R Z6473 u47 47) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2697,(R Z7171 u71 71),Z2697,Z2697⟩⟩,⟨⟨(R Z272 u38 38),Z3813,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5470 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1863,Z6730,Z1863,Z1863⟩,⟨Z2903,Z7441,Z2903,Z2903⟩⟩,⟨⟨(R u44 Z574 44),(R Z4806 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1235,Z5811,Z1235,Z1235⟩,⟨(R u44 Z2235 44),(R (R Z6877 u47 47) u111 111),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3143 121),Z7699,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z722 u74 74),Z5003,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1427 91),(R Z6136 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z7026,Z2541,Z2541⟩,Z3294⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3579,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z935,Z5320,Z935,Z935⟩,⟨Z1640,Z6520,Z1640,Z1640⟩,⟨Z2792,Z7337,Z2792,Z2792⟩⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨(R u85 Z1122 85),(R Z5613 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6771,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2941 121),Z7483,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R Z4852 u8 8),Z619,Z619⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5954,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2351 u38 38),Z6923,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3193,(R (R Z7782 u47 47) u111 111),Z3193,Z3193⟩⟩,⟨⟨Z784,Z5036,Z784,Z784⟩,⟨Z1503,Z6264,Z1503,Z1503⟩,⟨Z2582,(R Z7068 u71 71),Z2582,Z2582⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z1001,(R Z5377 u36 36),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6610 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u119 (R Z2854 u117 117) 119),(R (R Z7372 u47 47) u111 111),(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4749 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1138,(R Z5714 u36 36),Z1138,Z1138⟩,⟨(R Z2061 u102 102),Z6794,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u121 Z2979 121),Z7533,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z673,(R Z4885 u8 8),Z673,Z673⟩,⟨(R Z1356 u74 74),Z6016,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2379 u102 102),Z6948,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3210,(R (R Z7811 u47 47) u111 111),Z3210,Z3210⟩⟩,⟨⟨Z817,Z5084,Z817,Z817⟩,⟨Z1522,(R (R Z6332 u47 47) u111 111),Z1522,Z1522⟩,⟨(R u119 Z2639 119),(R Z7107 u71 71),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3380⟩⟩,⟨⟨⟨Z185,Z3749,Z185,Z185⟩,⟨Z1028,Z5406,Z1028,Z1028⟩,⟨Z1800,Z6690,Z1800,Z1800⟩,⟨(R u119 Z2886 119),Z7402,(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4786 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5765 u36 36),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u98 Z2148 98),Z6850,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u44 Z3072 44),Z7652,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 Z689 10),Z4912,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1390 91),Z6072,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,Z6988,Z2477,Z2477⟩,Z3274⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5124,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1546,Z6370,Z1546,Z1546⟩,⟨(R Z2673 u36 36),(R Z7142 u71 71),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z5139,Z892,Z892⟩,⟨(R u27 Z1554 27),Z6390,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2684,(R Z7149 u71 71),Z2684,Z2684⟩⟩,⟨⟨Z190,Z3787,Z190,Z190⟩,⟨Z1034,(R Z5433 u36 36),Z1034,Z1034⟩,⟨(R Z1815 u97 97),Z6715,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u119 Z2891 119),Z7410,(R u119 Z2891 119),(R u119 Z2891 119)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4792 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,(R Z5776 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2179 44),Z6857,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z3099 u108 108),Z7661,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z701,(R Z4942 u36 36),Z701,Z701⟩,⟨(R u27 Z1399 27),Z6086,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2485 u111 111),Z7005,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3279⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z922,Z5188,Z922,Z922⟩,⟨Z1608,Z6478,Z1608,Z1608⟩,⟨(R (R Z2722 u21 21) u55 55),Z7308,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3826,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1095,Z5491,Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R Z6737 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2930 121),Z7458,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4827 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1243,Z5847,Z1243,Z1243⟩,⟨Z2276,(R Z6889 u71 71),Z2276,Z2276⟩,⟨Z3166,(R (R Z7718 u47 47) u111 111),Z3166,Z3166⟩⟩,⟨⟨Z732,(R Z5013 u36 36),Z732,Z732⟩,⟨Z1447,(R Z6158 u71 71),Z1447,Z1447⟩,⟨(R Z2567 u34 34),Z7033,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z5345,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R (R Z6582 u47 47) u111 111),Z1647,Z1647⟩,⟨(R (R Z2803 u102 102) u117 117),Z7347,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z396,Z3890,Z396,Z396⟩,⟨(R u85 Z1127 85),Z5636,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6778,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2946,Z7504,Z2946,Z2946⟩⟩,⟨⟨Z647,(R Z4858 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5968,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2358,Z6929,Z2358,Z2358⟩,⟨Z3199,(R (R Z7788 u47 47) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z799 u8 8),Z5051,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,Z6280,Z1508,Z1508⟩,⟨Z2589,(R (R (R Z7077 u47 47) u71 71) u111 111),Z2589,Z2589⟩,Z3351⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3691,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1006,Z5383,Z1006,Z1006⟩,⟨(R u98 Z1758 98),Z6626,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2870,Z7384,Z2870,Z2870⟩⟩,⟨⟨(R Z455 u74 74),(R Z4756 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1148,Z5736,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6803,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7541 u47 47) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4894 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1378 91),Z6040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2447 44),Z6955,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3260 u111 111),(R (R Z7836 u47 47) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z823,Z5093,Z823,Z823⟩,⟨Z1532,Z6338,Z1532,Z1532⟩,⟨Z2651,(R Z7114 u71 71),Z2651,Z2651⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R Z5152 u36 36),Z901,Z901⟩,⟨(R u27 Z1570 27),Z6457,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2688,(R Z7160 u71 71),Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3794,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1038,Z5440,Z1038,Z1038⟩,⟨(R u98 Z1848 98),Z6720,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 Z2895 119),(R (R Z7429 u47 47) u111 111),(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4796 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,(R Z5784 u36 36),Z1214,Z1214⟩,⟨(R (R Z2221 u108 108) u111 111),Z6862,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R Z3103 u108 108),(R (R Z7673 u47 47) u111 111),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z711,Z4957,Z711,Z711⟩,⟨Z1420,(R Z6106 u71 71),Z1420,Z1420⟩,⟨(R u57 Z2493 57),(R (R Z7011 u47 47) u111 111),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3283⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3550,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z928,Z5218,Z928,Z928⟩,⟨Z1622,Z6498,Z1622,Z1622⟩,⟨Z2762,Z7314,Z2762,Z2762⟩⟩,⟨⟨Z317,Z3837,Z317,Z317⟩,⟨Z1109,Z5504,Z1109,Z1109⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R (R Z6743 u47 47) u71 71) u111 111),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117)⟩,⟨(R u121 Z2934 121),Z7467,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,(R Z4835 u8 8),Z608,Z608⟩,⟨Z1249,Z5851,Z1249,Z1249⟩,⟨(R u101 Z2310 101),(R Z6895 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R (R Z7724 u47 47) u111 111),Z3174,Z3174⟩⟩,⟨⟨Z753,(R Z5018 u36 36),Z753,Z753⟩,⟨(R u85 Z1482 85),Z6240,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u98 Z2573 98),(R Z7059 u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R Z5353 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z6590,Z1651,Z1651⟩,⟨(R u119 Z2839 119),Z7362,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R Z400 u71 71),(R Z4735 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 Z1131 85),(R Z5668 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2054,Z6784,Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7509,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4864 u8 8) u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1321 10),Z5986,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2365,Z6937,Z2365,Z2365⟩,⟨Z3203,Z7795,Z3203,Z3203⟩⟩,⟨⟨Z808,Z5069,Z808,Z808⟩,⟨Z1512,Z6296,Z1512,Z1512⟩,⟨(R Z2616 u55 55),(R Z7083 u71 71),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3357⟩⟩,⟨⟨⟨Z174,Z3699,Z174,Z174⟩,⟨Z1016,Z5391,Z1016,Z1016⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6658,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2874,(R (R Z7389 u47 47) u111 111),Z2874,Z2874⟩⟩,⟨⟨(R u10 Z472 10),(R Z4764 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5749,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z2112 u97 97),(R (R Z6824 u47 47) u111 111),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7554,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4900 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1382 91),Z6053,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2451,Z6976,Z2451,Z2451⟩,⟨Z3267,(R (R Z7845 u47 47) u111 111),Z3267,Z3267⟩⟩,⟨⟨Z827,Z5099,Z827,Z827⟩,⟨Z1536,Z6348,Z1536,Z1536⟩,⟨Z2658,(R (R (R Z7123 u47 47) u71 71) u111 111),Z2658,Z2658⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5174,Z907,Z907⟩,⟨(R u91 Z1586 91),Z6462,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,(R (R (R Z7166 u47 47) u71 71) u111 111),Z2693,Z2693⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3809,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R Z5466 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u98 Z1856 98),(R (R Z6726 u47 47) u111 111),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2900,Z7438,Z2900,Z2900⟩⟩,⟨⟨Z560,(R Z4802 u8 8),Z560,Z560⟩,⟨(R Z1225 u8 8),Z5793,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2229 44),Z6873,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3132 121),(R (R Z7679 u47 47) u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4972,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1424 91),(R Z6122 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2523 121),(R (R Z7022 u47 47) u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z5314,Z932,Z932⟩,⟨Z1628,(R (R Z6515 u47 47) u111 111),Z1628,Z1628⟩,⟨(R Z2778 u38 38),Z7332,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1113,Z5601,Z1113,Z1113⟩,⟨(R u37 Z1971 37),Z6765,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),(R (R Z7479 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4845 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1253,Z5870,Z1253,Z1253⟩,⟨(R Z2325 u111 111),(R Z6900 u71 71),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3186,Z7772,Z3186,Z3186⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5027,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1500,Z6258,Z1500,Z1500⟩,⟨(R u98 Z2579 98),(R Z7064 u71 71),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z5369,Z995,Z995⟩,⟨Z1655,Z6606,Z1655,Z1655⟩,⟨(R u119 Z2850 119),Z7367,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z404 u71 71),(R Z4745 u8 8),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1135,(R Z5708 u36 36),Z1135,Z1135⟩,⟨(R Z2058 u102 102),Z6789,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2976 121),Z7518,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4874 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1351,(R (R Z6010 u47 47) u111 111),Z1351,Z1351⟩,⟨Z2374,Z6943,Z2374,Z2374⟩,⟨Z3207,Z7807,Z3207,Z3207⟩⟩,⟨⟨Z814,Z5081,Z814,Z814⟩,⟨Z1516,Z6316,Z1516,Z1516⟩,⟨(R u119 Z2626 119),(R Z7089 u71 71),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3375⟩⟩,⟨⟨⟨Z180,Z3745,Z180,Z180⟩,⟨Z1025,Z5401,Z1025,Z1025⟩,⟨(R Z1787 u36 36),(R (R Z6676 u47 47) u111 111),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2878,Z7396,Z2878,Z2878⟩⟩,⟨⟨(R u10 Z482 10),(R Z4780 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 Z1181 119),(R Z5757 u36 36),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u44 Z2129 44),Z6835,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z3052,Z7561,Z3052,Z3052⟩⟩,⟨⟨Z686,Z4904,Z686,Z686⟩,⟨(R u91 Z1387 91),Z6060,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2455,Z6983,Z2455,Z2455⟩,Z3271⟩,⟨⟨(R u1 Z833 1),(R Z5117 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1543,Z6358,Z1543,Z1543⟩,⟨(R Z2670 u36 36),(R Z7139 u71 71),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z5180,Z913,Z913⟩,⟨(R u91 Z1596 91),(R (R Z6474 u47 47) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2698,Z7298,Z2698,Z2698⟩⟩,⟨⟨Z284,Z3814,Z284,Z284⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5474,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z1869 u108 108),(R Z6732 u71 71),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2904,Z7453,Z2904,Z2904⟩⟩,⟨⟨(R u10 Z576 10),(R Z4808 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1237,Z5812,Z1237,Z1237⟩,⟨(R u44 Z2236 44),Z6878,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3144 121),(R (R Z7700 u47 47) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z723 u74 74),Z5005,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1428 91),(R Z6138 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2545,(R (R Z7027 u47 47) u111 111),Z2545,Z2545⟩,Z3296⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3586,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u27 Z941 27),Z5321,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z6522,Z1641,Z1641⟩,⟨Z2794,(R (R Z7338 u47 47) u111 111),Z2794,Z2794⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨(R u85 Z1123 85),Z5618,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2011,Z6773,Z2011,Z2011⟩,⟨(R u121 Z2942 121),Z7485,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,(R Z4853 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5956,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),Z6924,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3194,Z7783,Z3194,Z3194⟩⟩,⟨⟨Z787,Z5038,Z787,Z787⟩,⟨Z1504,Z6270,Z1504,Z1504⟩,⟨(R u98 Z2583 98),(R Z7070 u71 71),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3326⟩⟩,⟨⟨⟨Z149,Z3661,Z149,Z149⟩,⟨Z1002,(R Z5378 u36 36),Z1002,Z1002⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6611 u47 47) u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u119 (R Z2855 u117 117) 119),Z7373,(R u119 (R Z2855 u117 117) 119),(R u119 (R Z2855 u117 117) 119)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4751 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1139,Z5718,Z1139,Z1139⟩,⟨(R Z2063 u102 102),Z6797,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u121 Z2980 121),(R (R Z7534 u47 47) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z674,(R Z4886 u8 8),Z674,Z674⟩,⟨(R Z1357 u74 74),Z6018,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2380 u102 102),Z6950,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3211,Z7812,Z3211,Z3211⟩⟩,⟨⟨Z818,Z5085,Z818,Z818⟩,⟨Z1524,Z6333,Z1524,Z1524⟩,⟨Z2644,(R Z7109 u71 71),Z2644,Z2644⟩,Z3382⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1029,Z5412,Z1029,Z1029⟩,⟨Z1801,Z6692,Z1801,Z1801⟩,⟨(R u119 Z2887 119),Z7403,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4787 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,(R Z5770 u36 36),Z1201,Z1201⟩,⟨(R u98 Z2160 98),(R (R Z6851 u47 47) u111 111),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3074,Z7654,Z3074,Z3074⟩⟩,⟨⟨(R u10 Z690 10),Z4914,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1391 91),(R (R Z6081 u47 47) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2481,Z6989,Z2481,Z2481⟩,Z3275⟩,⟨⟨(R u65 Z866 65),Z5125,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1547,(R (R Z6381 u47 47) u111 111),Z1547,Z1547⟩,⟨Z2675,(R Z7144 u71 71),Z2675,Z2675⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3475,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z5141,Z894,Z894⟩,⟨(R u27 Z1558 27),Z6392,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2685,(R Z7151 u71 71),Z2685,Z2685⟩⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,⟨Z1035,Z5434,Z1035,Z1035⟩,⟨(R Z1817 u97 97),Z6716,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u119 Z2892 119),Z7425,(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4793 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1208,(R Z5779 u36 36),Z1208,Z1208⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z6858 u47 47) u111 111),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z3100,(R (R Z7662 u47 47) u111 111),Z3100,Z3100⟩⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨(R u27 Z1400 27),Z6088,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2486 u108 108) u111 111),Z7006,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5190,Z924,Z924⟩,⟨Z1617,Z6479,Z1617,Z1617⟩,⟨Z2753,Z7309,Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3830,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1106,Z5492,Z1106,Z1106⟩,⟨(R u37 Z1885 37),(R Z6739 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),Z7460,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4828 u8 8) u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1244,Z5848,Z1244,Z1244⟩,⟨(R u37 Z2284 37),(R Z6890 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3167,Z7719,Z3167,Z3167⟩⟩,⟨⟨Z735,(R Z5014 u36 36),Z735,Z735⟩,⟨(R Z1469 u21 21),(R Z6160 u71 71),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2568,(R Z7054 u71 71),Z2568,Z2568⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1648,(R (R Z6584 u47 47) u111 111),Z1648,Z1648⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7348 u47 47) u111 111),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z397,Z3891,Z397,Z397⟩,⟨(R u85 Z1128 85),Z5639,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6779,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,(R (R Z4860 u8 8) u36 36),Z650,Z650⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨Z2359,Z6932,Z2359,Z2359⟩,⟨Z3200,(R (R Z7790 u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R Z801 u8 8),Z5052,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z6282,Z1509,Z1509⟩,⟨Z2594,(R Z7078 u71 71),Z2594,Z2594⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3692,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1008,Z5387,Z1008,Z1008⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6653 u47 47) u111 111),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2871,Z7385,Z2871,Z2871⟩⟩,⟨⟨(R u10 Z460 10),(R Z4757 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1154,Z5737,Z1154,Z1154⟩,⟨(R u121 Z2102 121),Z6820,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7543,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,(R Z4895 u8 8),Z679,Z679⟩,⟨(R u91 Z1379 91),Z6041,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2448 44),Z6956,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3264,Z7837,Z3264,Z3264⟩⟩,⟨⟨Z824,Z5095,Z824,Z824⟩,⟨Z1533,Z6339,Z1533,Z1533⟩,⟨Z2652,(R Z7115 u71 71),Z2652,Z2652⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z904,(R Z5153 u36 36),Z904,Z904⟩,⟨(R u91 Z1580 91),Z6458,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2690,(R Z7162 u71 71),Z2690,Z2690⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3795,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1039,Z5443,Z1039,Z1039⟩,⟨Z1850,Z6722,Z1850,Z1850⟩,⟨Z2896,Z7430,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z555 91),(R Z4797 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,(R Z5785 u36 36),Z1219,Z1219⟩,⟨(R u44 Z2224 44),(R (R Z6869 u47 47) u111 111),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3105,Z7674,Z3105,Z3105⟩⟩,⟨⟨Z712,Z4959,Z712,Z712⟩,⟨(R u91 Z1421 91),(R Z6108 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2499 57),Z7012,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,(R Z5273 u36 36),Z929,Z929⟩,⟨Z1623,Z6510,Z1623,Z1623⟩,⟨(R Z2774 u38 38),(R (R Z7315 u47 47) u111 111),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z320,Z3839,Z320,Z320⟩,⟨Z1110,(R Z5544 u36 36),Z1110,Z1110⟩,⟨Z1958,(R Z6744 u71 71),Z1958,Z1958⟩,⟨(R u121 Z2935 121),(R (R Z7474 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4836 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1250,Z5857,Z1250,Z1250⟩,⟨(R u101 Z2311 101),(R (R (R Z6896 u47 47) u71 71) u111 111),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3176,(R (R Z7726 u47 47) u111 111),Z3176,Z3176⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5021,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1483,Z6246,Z1483,Z1483⟩,⟨Z2574,(R Z7060 u71 71),Z2574,Z2574⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5357,Z985,Z985⟩,⟨Z1652,Z6592,Z1652,Z1652⟩,⟨(R u119 Z2840 119),Z7364,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R Z401 u71 71),(R Z4736 u8 8),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1132,Z5689,Z1132,Z1132⟩,⟨Z2055,Z6785,Z2055,Z2055⟩,⟨(R u121 Z2973 121),Z7513,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4865 u8 8) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1324 10),Z5994,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2367,Z6940,Z2367,Z2367⟩,⟨Z3204,(R (R Z7803 u47 47) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z809,Z5075,Z809,Z809⟩,⟨Z1513,Z6304,Z1513,Z1513⟩,⟨(R Z2620 u55 55),(R Z7084 u71 71),(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3359⟩⟩,⟨⟨⟨Z175,Z3727,Z175,Z175⟩,⟨Z1018,Z5394,Z1018,Z1018⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6662,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2875,(R (R Z7391 u47 47) u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u10 Z475 10),(R Z4766 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1175 85),Z5750,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2117,Z6826,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7557 u47 47) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4901 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1383 91),Z6054,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2452 44),(R (R Z6977 u47 47) u111 111),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3268,(R (R Z7847 u47 47) u111 111),Z3268,Z3268⟩⟩,⟨⟨Z828,Z5100,Z828,Z828⟩,⟨Z1539,Z6353,Z1539,Z1539⟩,⟨Z2660,(R Z7124 u71 71),Z2660,Z2660⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5175,Z908,Z908⟩,⟨(R u91 Z1590 91),Z6464,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,(R Z7167 u71 71),Z2694,Z2694⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3810,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z5467 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1857 98),Z6727,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2901,(R (R Z7439 u47 47) u111 111),Z2901,Z2901⟩⟩,⟨⟨Z565,(R (R Z4803 u8 8) u36 36),Z565,Z565⟩,⟨(R Z1227 u8 8),Z5798,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2230 44),(R (R Z6874 u47 47) u111 111),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3137 121),(R (R Z7681 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4984,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1425 91),(R Z6126 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z7023,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3292⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3575,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z933,Z5316,Z933,Z933⟩,⟨Z1629,(R (R Z6516 u47 47) u111 111),Z1629,Z1629⟩,⟨(R Z2779 u38 38),Z7334,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1114,Z5605,Z1114,Z1114⟩,⟨(R u101 Z1985 101),Z6767,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2939 121),(R (R Z7480 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4847 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5871,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6917,Z2329,Z2329⟩,⟨Z3187,Z7773,Z3187,Z3187⟩⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨Z1501,Z6260,Z1501,Z1501⟩,⟨Z2580,(R Z7065 u71 71),Z2580,Z2580⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R Z5375 u36 36),Z999,Z999⟩,⟨Z1656,Z6608,Z1656,Z1656⟩,⟨(R u119 Z2852 119),Z7369,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z405,(R Z4747 u8 8),Z405,Z405⟩,⟨Z1136,(R Z5710 u36 36),Z1136,Z1136⟩,⟨(R Z2059 u102 102),Z6790,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u121 Z2977 121),Z7519,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z671,(R Z4876 u8 8),Z671,Z671⟩,⟨(R Z1354 u74 74),(R (R Z6012 u47 47) u111 111),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2376 u102 102),Z6945,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3208,(R (R Z7808 u47 47) u111 111),Z3208,Z3208⟩⟩,⟨⟨Z815,Z5082,Z815,Z815⟩,⟨Z1517,Z6318,Z1517,Z1517⟩,⟨(R u119 Z2627 119),(R (R (R Z7090 u47 47) u71 71) u111 111),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3376⟩⟩,⟨⟨⟨Z182,Z3746,Z182,Z182⟩,⟨Z1026,Z5404,Z1026,Z1026⟩,⟨(R Z1788 u36 36),(R (R Z6678 u47 47) u111 111),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2879,Z7399,Z2879,Z2879⟩⟩,⟨⟨(R u10 Z483 10),(R Z4784 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u119 Z1183 119),(R Z5761 u36 36),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6836,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u44 Z3066 44),(R (R Z7638 u47 47) u111 111),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z687,Z4908,Z687,Z687⟩,⟨(R u91 Z1388 91),Z6066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2475,Z6986,Z2475,Z2475⟩,Z3272⟩,⟨⟨(R u1 Z840 1),Z5120,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1544,Z6366,Z1544,Z1544⟩,⟨(R Z2671 u36 36),(R (R (R Z7140 u47 47) u71 71) u111 111),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z5183,Z916,Z916⟩,⟨(R u91 Z1597 91),(R (R Z6475 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2699,Z7301,Z2699,Z2699⟩⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5477,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),(R Z6733 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2905,Z7455,Z2905,Z2905⟩⟩,⟨⟨(R u10 Z577 10),(R Z4809 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1238,Z5820,Z1238,Z1238⟩,⟨(R u44 Z2239 44),Z6880,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3150 121),Z7701,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z5008,Z724,Z724⟩,⟨(R u91 Z1429 91),(R (R (R Z6150 u47 47) u71 71) u111 111),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2552,(R (R Z7028 u47 47) u111 111),Z2552,Z2552⟩,Z3297⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u27 Z945 27),Z5323,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1642,Z6570,Z1642,Z1642⟩,⟨Z2797,Z7339,Z2797,Z2797⟩⟩,⟨⟨Z393,Z3875,Z393,Z393⟩,⟨(R u85 Z1124 85),Z5625,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6774 u47 47) u111 111),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7487,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,(R Z4855 u8 8),Z639,Z639⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5958 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),Z6926,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3195,Z7784,Z3195,Z3195⟩⟩,⟨⟨Z789,Z5039,Z789,Z789⟩,⟨Z1505,Z6272,Z1505,Z1505⟩,⟨(R u98 Z2584 98),(R Z7071 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3327⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1003,(R Z5379 u36 36),Z1003,Z1003⟩,⟨(R u98 Z1752 98),(R (R Z6612 u47 47) u111 111),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u119 (R Z2856 u117 117) 119),Z7374,(R u119 (R Z2856 u117 117) 119),(R u119 (R Z2856 u117 117) 119)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4752 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,Z5722,Z1140,Z1140⟩,⟨Z2086,Z6798,Z2086,Z2086⟩,⟨(R u121 Z2981 121),Z7536,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,(R Z4887 u8 8),Z675,Z675⟩,⟨(R Z1358 u74 74),Z6020,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2381 u102 102),Z6951,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3237 u47 47) u55 55),Z7816,(R (R Z3237 u47 47) u55 55),(R (R Z3237 u47 47) u55 55)⟩⟩,⟨⟨Z819,Z5089,Z819,Z819⟩,⟨Z1525,Z6334,Z1525,Z1525⟩,⟨Z2647,(R Z7110 u71 71),Z2647,Z2647⟩,Z3384⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1031,Z5413,Z1031,Z1031⟩,⟨(R Z1812 u97 97),Z6698,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u119 Z2888 119),Z7405,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4788 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,(R Z5771 u36 36),Z1202,Z1202⟩,⟨(R (R Z2166 u74 74) u108 108),Z6852,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z3089,(R (R Z7655 u47 47) u111 111),Z3089,Z3089⟩⟩,⟨⟨Z691,Z4917,Z691,Z691⟩,⟨(R u91 Z1392 91),(R (R Z6082 u47 47) u111 111),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z7001,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3276⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5127,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1549,(R (R Z6383 u47 47) u111 111),Z1549,Z1549⟩,⟨Z2676,(R Z7146 u71 71),Z2676,Z2676⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z5145,Z896,Z896⟩,⟨(R u27 Z1564 27),Z6450,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2686,(R (R (R Z7158 u47 47) u71 71) u111 111),Z2686,Z2686⟩⟩,⟨⟨Z192,Z3792,Z192,Z192⟩,⟨Z1036,Z5436,Z1036,Z1036⟩,⟨(R u98 Z1845 98),Z6717,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 Z2893 119),Z7426,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4794 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1210,(R Z5780 u36 36),Z1210,Z1210⟩,⟨(R (R Z2219 u108 108) u111 111),Z6859,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R Z3101 u108 108),Z7663,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z706,Z4948,Z706,Z706⟩,⟨(R u27 Z1401 27),Z6090,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2487 u108 108),Z7008,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3281⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3547,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z925,(R Z5198 u36 36),Z925,Z925⟩,⟨Z1620,Z6482,Z1620,Z1620⟩,⟨Z2755,Z7311,Z2755,Z2755⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3833,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1107,Z5495,Z1107,Z1107⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6740 u71 71),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7463 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4831 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1247,Z5849,Z1247,Z1247⟩,⟨(R u37 Z2285 37),(R Z6892 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z7720,Z3172,Z3172⟩⟩,⟨⟨(R Z747 u47 47),(R Z5015 u36 36),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u85 Z1475 85),(R Z6166 u71 71),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u98 Z2570 98),(R Z7056 u71 71),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z5348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z6586,Z1649,Z1649⟩,⟨(R Z2805 u102 102),Z7349,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z398,(R Z4733 u8 8),Z398,Z398⟩,⟨(R u85 Z1129 85),Z5647,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6781,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z7507 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,(R (R Z4861 u8 8) u36 36),Z654,Z654⟩,⟨Z1318,Z5976,Z1318,Z1318⟩,⟨Z2361,Z6934,Z2361,Z2361⟩,⟨Z3201,Z7791,Z3201,Z3201⟩⟩,⟨⟨(R Z803 u8 8),(R Z5063 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1510,Z6284,Z1510,Z1510⟩,⟨Z2597,(R Z7079 u71 71),Z2597,Z2597⟩,Z3353⟩⟩,⟨⟨⟨Z172,Z3694,Z172,Z172⟩,⟨Z1011,Z5388,Z1011,Z1011⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6654 u47 47) u111 111),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2872,Z7387,Z2872,Z2872⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4758 u8 8) u36 36),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1156,Z5747,Z1156,Z1156⟩,⟨(R u121 Z2106 121),Z6821,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7545,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,(R Z4898 u8 8),Z680,Z680⟩,⟨(R u91 Z1380 91),Z6042,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2449,Z6973,Z2449,Z2449⟩,⟨Z3265,Z7839,Z3265,Z3265⟩⟩,⟨⟨Z825,Z5097,Z825,Z825⟩,⟨Z1534,Z6340,Z1534,Z1534⟩,⟨Z2654,(R Z7119 u71 71),Z2654,Z2654⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,(R Z5154 u36 36),Z905,Z905⟩,⟨(R u91 Z1584 91),Z6459,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2691,(R (R (R Z7163 u47 47) u71 71) u111 111),Z2691,Z2691⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3799,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1040,Z5457,Z1040,Z1040⟩,⟨Z1851,Z6723,Z1851,Z1851⟩,⟨Z2897,Z7431,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z557 91),(R Z4800 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R Z5786 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2226 44),Z6870,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3110 57),Z7675,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z713,Z4962,Z713,Z713⟩,⟨(R u91 Z1422 91),(R Z6110 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2503 57),Z7013,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3285⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3564,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z930,(R Z5274 u36 36),Z930,Z930⟩,⟨Z1624,(R (R Z6513 u47 47) u111 111),Z1624,Z1624⟩,⟨(R Z2776 u38 38),Z7317,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z3841,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1111,Z5587,Z1111,Z1111⟩,⟨(R u37 Z1959 37),(R Z6745 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2936 121),Z7475,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4838 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1251,Z5858,Z1251,Z1251⟩,⟨(R u101 Z2320 101),(R Z6897 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z7770,Z3178,Z3178⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5022,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u85 Z1493 85),Z6248,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u98 Z2577 98),(R Z7062 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5359,Z989,Z989⟩,⟨Z1653,Z6598,Z1653,Z1653⟩,⟨(R u119 Z2841 119),(R (R Z7365 u47 47) u111 111),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z4741 u8 8) u36 36),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1133,Z5694,Z1133,Z1133⟩,⟨Z2056,Z6787,Z2056,Z2056⟩,⟨(R u121 Z2974 121),Z7516,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4872 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1329,Z5995,Z1329,Z1329⟩,⟨Z2368,(R (R Z6941 u47 47) u111 111),Z2368,Z2368⟩,⟨Z3205,Z7804,Z3205,Z3205⟩⟩,⟨⟨Z810,Z5077,Z810,Z810⟩,⟨Z1514,Z6306,Z1514,Z1514⟩,⟨(R u119 Z2621 119),(R Z7086 u71 71),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3372⟩⟩,⟨⟨⟨Z176,Z3742,Z176,Z176⟩,⟨Z1021,Z5399,Z1021,Z1021⟩,⟨Z1765,Z6670,Z1765,Z1765⟩,⟨Z2876,Z7392,Z2876,Z2876⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4774 u8 8) u36 36),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1176 85),Z5751,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6833,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7558 u47 47) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4902 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1384 91),Z6056,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2453 44),Z6978,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3269⟩,⟨⟨Z829,Z5115,Z829,Z829⟩,⟨Z1540,Z6354,Z1540,Z1540⟩,⟨Z2662,(R Z7125 u71 71),Z2662,Z2662⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5176,Z909,Z909⟩,⟨(R u91 Z1591 91),Z6470,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,(R Z7169 u71 71),Z2695,Z2695⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3811,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1073 85),(R Z5469 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u98 Z1860 98),Z6728,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2902,Z7440,Z2902,Z2902⟩⟩,⟨⟨(R u10 Z567 10),(R Z4804 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1233,Z5799,Z1233,Z1233⟩,⟨(R u44 Z2233 44),(R (R Z6875 u47 47) u111 111),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3138 121),Z7682,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4987,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1426 91),(R Z6134 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7024,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R Z5317 u36 36),Z934,Z934⟩,⟨Z1635,Z6518,Z1635,Z1635⟩,⟨Z2790,Z7335,Z2790,Z2790⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨Z1115,(R Z5610 u36 36),Z1115,Z1115⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6768,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u121 Z2940 121),(R (R Z7482 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R (R Z4849 u8 8) u36 36),Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5872,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2350 u38 38),Z6921,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,Z7775,Z3192,Z3192⟩⟩,⟨⟨Z780,Z5033,Z780,Z780⟩,⟨Z1502,Z6262,Z1502,Z1502⟩,⟨(R u98 Z2581 98),(R Z7067 u71 71),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3319⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3644,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1000,(R Z5376 u36 36),Z1000,Z1000⟩,⟨Z1658,(R (R Z6609 u47 47) u111 111),Z1658,Z1658⟩,⟨(R u119 (R Z2853 u117 117) 119),Z7371,(R u119 (R Z2853 u117 117) 119),(R u119 (R Z2853 u117 117) 119)⟩⟩,⟨⟨Z406,(R Z4748 u8 8),Z406,Z406⟩,⟨Z1137,(R Z5713 u36 36),Z1137,Z1137⟩,⟨(R Z2060 u102 102),Z6792,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u121 Z2978 121),Z7531,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4883 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1355,Z6014,Z1355,Z1355⟩,⟨(R Z2377 u102 102),Z6947,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3209,(R (R Z7809 u47 47) u111 111),Z3209,Z3209⟩⟩,⟨⟨Z816,Z5083,Z816,Z816⟩,⟨Z1518,Z6326,Z1518,Z1518⟩,⟨(R u119 Z2632 119),(R Z7092 u71 71),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3378⟩⟩,⟨⟨⟨Z184,Z3747,Z184,Z184⟩,⟨Z1027,Z5405,Z1027,Z1027⟩,⟨Z1799,(R (R Z6680 u47 47) u111 111),Z1799,Z1799⟩,⟨(R Z2881 u55 55),Z7400,(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4785 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5764 u36 36),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u10 Z2136 10),Z6848,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u44 Z3069 44),Z7640,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4911 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1389 91),Z6070,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2476,(R (R Z6987 u47 47) u111 111),Z2476,Z2476⟩,Z3273⟩,⟨⟨(R Z852 u21 21),Z5123,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1545,Z6368,Z1545,Z1545⟩,⟨(R Z2672 u36 36),(R Z7141 u71 71),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z5184,Z920,Z920⟩,⟨(R u91 Z1598 91),(R (R Z6476 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),(R (R Z7302 u47 47) u111 111),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5478,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1880 37),(R Z6734 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2911,(R (R Z7456 u47 47) u111 111),Z2911,Z2911⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4810 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1239,Z5832,Z1239,Z1239⟩,⟨(R u44 Z2242 44),Z6882,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3155 u117 117),(R (R Z7707 u47 47) u111 111),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z726,Z5009,Z726,Z726⟩,⟨(R u91 Z1430 91),(R Z6154 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2554,(R (R Z7030 u47 47) u111 111),Z2554,Z2554⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z951 27),Z5341,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1644,Z6572,Z1644,Z1644⟩,⟨(R (R Z2800 u102 102) u117 117),Z7340,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z394,Z3881,Z394,Z394⟩,⟨(R u85 Z1125 85),Z5634,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6775,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),Z7501,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z640,(R Z4856 u8 8),Z640,Z640⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5965,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z6927 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3196,Z7786,Z3196,Z3196⟩⟩,⟨⟨Z793,Z5043,Z793,Z793⟩,⟨Z1506,(R (R Z6274 u47 47) u111 111),Z1506,Z1506⟩,⟨(R u98 Z2586 98),(R Z7073 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3689,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1004,(R Z5380 u36 36),Z1004,Z1004⟩,⟨(R u98 Z1753 98),Z6614,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z7376,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4753 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1141,Z5734,Z1141,Z1141⟩,⟨(R u121 Z2093 121),Z6800,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7538,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4888 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1368 27),Z6026,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2435,Z6953,Z2435,Z2435⟩,⟨(R u119 Z3239 119),(R (R Z7833 u47 47) u111 111),(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z820,Z5090,Z820,Z820⟩,⟨Z1526,Z6335,Z1526,Z1526⟩,⟨Z2648,(R Z7112 u71 71),Z2648,Z2648⟩,Z3385⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨(R Z1813 u97 97),Z6708,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u119 Z2889 119),(R (R Z7406 u47 47) u111 111),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4789 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,(R Z5774 u36 36),Z1203,Z1203⟩,⟨Z2170,Z6853,Z2170,Z2170⟩,⟨Z3091,Z7656,Z3091,Z3091⟩⟩,⟨⟨Z699,Z4922,Z699,Z699⟩,⟨(R u91 Z1393 91),(R (R Z6083 u47 47) u111 111),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7003,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3277⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5134,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1550,(R (R Z6384 u47 47) u111 111),Z1550,Z1550⟩,⟨Z2677,(R (R (R Z7147 u47 47) u71 71) u111 111),Z2677,Z2677⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36693 ok36693)
