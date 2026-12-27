import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135030264486920288) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 1117015866312949856) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679557) (lf 8191246166121964421146) (lf 1679557) (lf 1679557)) (lf 8121131093)) (node (node (lf 900812294652502148) (lf 117660629778496) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452239) (lf 8707854069482969071624) (lf 16040452239) (lf 16040452239)) (node (lf 5839167513) (lf 8707863092075386617892) (lf 5839167513) (lf 5839167513)) (lf 14093889002893577404478)) (node (node (lf 981886983952621714) (lf 8265096191712208519192) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 8191246158425383026700) (lf 1548349) (lf 1548349)) (lf 122610245099679) (lf 3244321)) (node (node (lf 35736342732825) (lf 9371810772940340330536) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953509409) (lf 108863462883376) (lf 35737953509409) (lf 35737953509409)) (lf 8255283307) (lf 3178861))) (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (node (lf 128654538801314) (lf 76974940848136) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695943) (lf 8117360113933724549152) (lf 1695943) (lf 1695943)) (lf 141303956283577)) (node (node (lf 9961593105863866925062) (lf 136353669906516) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460909) (lf 122055186694156) (lf 12953460909) (lf 12953460909)) (node (lf 16846135515) (lf 130853695766576) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 121506572230797) (lf 6641602571436743295004) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 120955809267726) (lf 33538661785629) (lf 33538661785629)) (lf 70925010313249) (lf 3522869)) (node (node (lf 123708011454621) (lf 9298185926231953539112) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 120959433146436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13429788191944845590572) (lf 3408249))) (node (node (node (lf 1006706695) (lf 117658348077086) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 108860778528776) (lf 12685025453) (lf 12685025453)) (node (lf 123159128408264) (lf 8781541979780278698016) (lf 123159128408264) (lf 123159128408264)) (lf 17114816699)) (node (node (lf 14429659287) (lf 8264843990133075312664) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 7231844329804901122060) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 122058944790596) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224555201)) (node (node (lf 52229017165839) (lf 8265096193911231774748) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472885) (lf 90170288537626) (lf 139101174472885) (lf 139101174472885)) (lf 15369789603) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 8412679162496524402732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 140752253354076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13503584176538449985582) (lf 13087801408))) (node (node (node (lf 9740061028098481635332) (lf 13423181868) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 8707601867903835865096) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 8707655926492527198244) (lf 134155184283858) (lf 134155184283858)) (lf 139105067049149)) (node (node (lf 1269787) (lf 7084324427007554584600) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8191147079233580695564) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 130856648556636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260685)) (node (node (lf 122608365592731) (lf 9150368779262130241576) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 122056528871456) (lf 4228243487) (lf 4228243487)) (lf 1099008066820260004) (lf 3277145)) (node (node (lf 11745435815) (lf 954873085050912832) (lf 11745435815) (lf 11745435815)) (node (lf 110514207752328) (lf 90170288537626) (lf 110514207752328) (lf 110514207752328)) (lf 2105581) (lf 1008913530995081268)))) (node (node (node (node (lf 286727) (lf 86871619387416) (lf 286727) (lf 286727)) (node (lf 6789194545579406164104) (lf 8412679184486756958292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738501) (lf 8781641055673546145818) (lf 14832738501) (lf 14832738501)) (lf 7852433461)) (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 129751499767816) (lf 1450033) (lf 1450033)) (node (lf 8120967253) (lf 8707709976285125509168) (lf 8120967253) (lf 8120967253)) (lf 141304358756543)) (node (node (lf 51129505521691) (lf 8412679151501408124952) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 9445624755439914237964) (lf 68723839311931) (lf 68723839311931)) (lf 9371954918371161194654) (lf 3375401)) (node (node (lf 10625612834976808796184) (lf 7896161319033439420456) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691421857) (lf 129754184122416) (lf 106115691421857) (lf 106115691421857)) (lf 16846266603) (lf 3309933))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8117197971152999383048) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8117414157129253093408) (lf 14966972615) (lf 14966972615)) (lf 16712106168)) (node (node (lf 113260302033030) (lf 136353804124246) (lf 113260302033030) (lf 113260302033030)) (node (lf 103916265447589) (lf 140746884644876) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 9445615774628938547260) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 121508719763613) (lf 9297933718055750565916) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 7231844330904412749838) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 123710025212065) (lf 3473719)) (node (node (lf 1008911880453079192) (lf 9298275998224501112872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 130855037943876) (lf 1614019) (lf 1614019)) (lf 139104127639781) (lf 3219847))) (node (node (node (lf 9597689991) (lf 94569274638376) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 129751499767816) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 8707863089876363362336) (lf 14698602707) (lf 14698602707)) (lf 70926889492573)) (node (node (lf 14429708439) (lf 8412426949922274918424) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 8707583855704349605900) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 120959567364166) (lf 123709890978005) (lf 123709890978005)) (lf 17248821441)) (node (node (lf 86441664369572614550798358) (lf 9298167905236374257692) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103915996946589) (lf 108861986488346) (lf 103915996946589) (lf 103915996946589)) (lf 1876069) (lf 3342661)) (node (node (lf 125905692598437) (lf 9150611975841031946284) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 140752387571806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943791) (lf 15033983072))) (node (node (node (lf 1188972293469052934) (lf 125355869110316) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61026049777679) (lf 8191147077034557440008) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151175) (lf 103365099356196) (lf 5839151175) (lf 5839151175)) (lf 139104664527069)) (node (node (lf 85232590957988797898440714) (lf 8412490000317058220056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 9445525676248111906828) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 130856782774366) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 8412526037910170271784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 140748226822176) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3277149)) (node (node (lf 11745419399) (lf 7896161332227578953792) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 96767358402586) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1007733) (lf 1008913531800387648)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (node (lf 828759099802157192) (lf 9298167936022699835476) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738445) (lf 129752707727386) (lf 14832738445) (lf 14832738445)) (lf 16712114357)) (node (node (lf 9887652997285959254020) (lf 15034024032) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430828) (lf 84671790792716) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1549291054145634328) (lf 108863462883376) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153061709118423230)) (node (node (lf 33537319477261) (lf 9298167903037351002136) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 9445723834631716569100) (lf 33539064438813) (lf 33539064438813)) (lf 1843297) (lf 3178801)) (node (node (lf 10625756967207516209176) (lf 8486466136592473571368) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557105825) (lf 108864268189756) (lf 106115557105825) (lf 106115557105825)) (lf 1958123) (lf 3260783))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 8781280757807751200776) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972559) (lf 8117450185926272122912) (lf 14966972559) (lf 14966972559)) (lf 8523833435)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 7231817308207136849932) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1810525) (lf 8781641074365243818044) (lf 1810525) (lf 1810525)) (lf 141304359002305)) (node (node (lf 990895282853224602) (lf 9297969746852769595420) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472891) (lf 8191237152325639897102) (lf 139101174472891) (lf 139101174472891)) (lf 17248821469) (lf 3522875)) (node (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1622086) (lf 1613893) (lf 1613893)) (lf 16980484269) (lf 3441021))) (node (node (node (lf 10134610055) (lf 116559507521576) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 84671522357256) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 140748226822176) (lf 1744981) (lf 1744981)) (lf 68726792364093)) (node (node (lf 2214797321) (lf 7084306412609045069848) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 7231862344203410636812) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 122059079008326) (lf 139103053766813) (lf 139103053766813)) (lf 3178761)) (node (node (lf 88521357582479) (lf 9372080982320913285148) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 129752707727386) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 130307497681093) (lf 3260743)) (node (node (lf 6641602578041397330052) (lf 8265006135112823734324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 130857722298476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114718383) (lf 17047249022))) (node (node (node (lf 92919001325701) (lf 116559910174766) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819243183) (lf 107761266884616) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 8707745998485074772004) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513900345131228)) (node (node (lf 120409073885339) (lf 8265006119719660945432) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414197357364871227) (lf 8707709956493916209164) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 69825364451359) (lf 140753327095916) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 8412553059507934543912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 120957285662756) (lf 17114325179) (lf 17114325179)) (lf 131407143526599) (lf 3211615)) (node (node (lf 22542605918217) (lf 9371954901322555981888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 8781496940485470027802) (lf 1925325) (lf 1925325)) (lf 2007251) (lf 136352865214584)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (node (lf 15772115117) (lf 9371954913417183887446) (lf 15772115117) (lf 15772115117)) (node (lf 5302181903) (lf 8191093047033168429088) (lf 5302181903) (lf 5302181903)) (lf 16443547861)) (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702697) (lf 103363488743436) (lf 11879702697) (lf 11879702697)) (node (lf 6241869851) (lf 122057602613296) (lf 6241869851) (lf 6241869851)) (lf 70927023841401)) (node (node (lf 88521223397517) (lf 8264852999531353325596) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311925) (lf 129751768203276) (lf 68723839311925) (lf 68723839311925)) (lf 8657838175) (lf 3375413)) (node (node (lf 123705863954585) (lf 8486511172588747358248) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 129754989428796) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 90169080578056) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101173961) (lf 8781532972581023940640) (lf 15101173961) (lf 15101173961)) (lf 16980599003)) (node (node (lf 2080579607) (lf 139654620758136) (lf 2080579607) (lf 2080579607)) (node (lf 1396149973103722518) (lf 8707556834106585333772) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332555767837) (lf 9445624786226239815748) (lf 53332555767837) (lf 53332555767837)) (lf 141304224751841)) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 122055320911886) (lf 103916399599773) (lf 103916399599773)) (lf 1153045214564941984) (lf 3408193)) (node (node (lf 55528357437477) (lf 9298023798844391161900) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 122060555403356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 61030076833839) (lf 3539327))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 7231862342004387381256) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 7231916400593078714404) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792886373586534460)) (node (node (lf 101165808427158) (lf 8264898033328603856920) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416622761) (lf 9445471633052583362572) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 140750776959046) (lf 139103322218653) (lf 139103322218653)) (lf 3326217)) (node (node (lf 122608365609119) (lf 8412490009113151242280) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808193998979228) (lf 96767761055776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 134706081079461) (lf 3244363)) (node (node (lf 8412526040113556504708) (lf 8265006138411358617658) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 8117288053041151606810) (lf 13490512069) (lf 13490512069)) (lf 9372022478413690945710) (lf 1008913529116033048))) (node (node (node (lf 900803497552822404) (lf 105565599039546) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 8707754990291166740488) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211594469526) (lf 8707854084876131860516) (lf 118211594469526) (lf 118211594469526)) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 963880281621315608) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 107761535320076) (lf 16845873339) (lf 16845873339)) (lf 105785658228184424664121374) (lf 3277083)) (node (node (lf 53328528793629) (lf 7896071247040891846696) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 130852890460196) (lf 1581121) (lf 1581121)) (lf 127008761233574) (lf 3342687)) (node (node (lf 10920724715757726105608) (lf 1117009269243183188) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794243) (lf 107762474844186) (lf 1794243) (lf 1794243)) (lf 137455329886418) (lf 1008923977362178134))))) (node (node (node (node (node (lf 155653) (lf 1135032463510175844) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 1135030264822464608) (lf 97318121808009) (lf 97318121808009)) (node (lf 1810637) (lf 108861986488346) (lf 1810637) (lf 1810637)) (lf 8121131061)) (node (node (lf 106507) (lf 123158187999296) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 122054918258696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967255) (lf 130852890460196) (lf 8120967255) (lf 8120967255)) (lf 14093889002893577273406)) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 108861046964236) (lf 35738222026805) (lf 35738222026805)) (lf 140202699612319) (lf 3277089)) (node (node (lf 53328528777241) (lf 1117002670025932840) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862469153) (lf 120958090969136) (lf 70922862469153) (lf 70922862469153)) (lf 7449960547) (lf 3195245))) (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344124076) (lf 5682227753418909384712) (lf 128655344124076) (lf 128655344124076)) (node (lf 1827023) (lf 8191147090228696973344) (lf 1827023) (lf 1827023)) (lf 17181909236)) (node (node (lf 9961593105864873598986) (lf 138552693194836) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 864788446912544936) (lf 1146892) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853147) (lf 8117450201319434911804) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 6862963500321660567580) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810925) (lf 1163278) (lf 68723570810925) (lf 68723570810925)) (lf 8657838113) (lf 3359031)) (node (node (lf 864779649745649816) (lf 9371972902526925963304) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602263833815416992) (lf 122058944790596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1639378441399468076) (lf 3424633))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 120955406614536) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 120957017227296) (lf 14430150867) (lf 14430150867)) (lf 16846250171)) (node (node (lf 10671546515) (lf 6346391613663047041048) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 8117288045344570212364) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 129755526299716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249018081)) (node (node (lf 17044242358287) (lf 9298113862040845713436) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557073053) (lf 96767358402586) (lf 106115557073053) (lf 106115557073053)) (lf 15772475619) (lf 3227973)) (node (node (lf 125905424130211) (lf 9150548925446248644652) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412634141899923931268) (lf 1818718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503584176538181550126) (lf 1638595))) (node (node (node (lf 1188963496369373188) (lf 116559775957036) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8707709976289488437388) (lf 8781388844198808289288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497220) (lf 8781442902787499622436) (lf 134154714497220) (lf 134154714497220)) (lf 141304224719069)) (node (node (lf 85231410240267290920763402) (lf 7822194189957278826520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 96766418878476) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 140752253354076) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3293453)) (node (node (lf 122606218043535) (lf 9297942731852075089960) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1310752) (lf 8523341855) (lf 8523341855)) (lf 1062975421309026468) (lf 3178845)) (node (node (lf 15503532199) (lf 963880284305670208) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 7231916395095520575514) (lf 745551) (lf 745551)) (lf 1941681) (lf 1135014320561684532)))) (node (node (node (node (lf 548871) (lf 92369177608216) (lf 548871) (lf 548871)) (node (lf 828759099802173604) (lf 9150548947436481200212) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906480325) (lf 9445723842328297963546) (lf 15906480325) (lf 15906480325)) (lf 16980582645)) (node (node (lf 1206980094170578948) (lf 139650862661696) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 130851011411976) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510256153) (lf 8191237171017337569328) (lf 6510256153) (lf 6510256153)) (lf 140203773386943)) (node (node (lf 33537051025421) (lf 9150548914451132366872) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 120955675049996) (lf 33539064504365) (lf 33539064504365)) (lf 9371954918371161129118) (lf 3424553)) (node (node (lf 10625756950164884652056) (lf 8265096200508301541416) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744801) (lf 130853695766576) (lf 141300197744801) (lf 141300197744801)) (lf 1941739) (lf 3342701))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 8190984947447971807240) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 103364830920736) (lf 16040714439) (lf 16040714439)) (lf 17181909176)) (node (node (lf 113261375774854) (lf 139652339056726) (lf 113261375774854) (lf 113261375774854)) (node (lf 134702859493557) (lf 5903651734897633214476) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569883) (lf 108864268189756) (lf 14698569883) (lf 14698569883)) (lf 70926620958785)) (node (node (lf 121508719730829) (lf 7822203199355556839452) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 87970459942926) (lf 106115557187765) (lf 106115557187765)) (lf 17248821471) (lf 3359035)) (node (node (lf 1008911880453062808) (lf 9372062974519473537064) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630403) (lf 140750642741316) (lf 1630403) (lf 1630403)) (lf 16980484325) (lf 3375485))) (node (node (node (lf 10134560903) (lf 102265856147496) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 130851011411976) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 8781650066171335786528) (lf 14430134419) (lf 14430134419)) (lf 70926889492541)) (node (node (lf 14429642887) (lf 6346436649659320827928) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 8781370831999322030092) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 8707854103567829532742) (lf 123709890977949) (lf 123709890977949)) (lf 9482770506747171569856)) (node (node (lf 88521357615255) (lf 9371954881531346681884) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 120956614574106) (lf 139100905971885) (lf 139100905971885)) (lf 64328745918533) (lf 3162439)) (node (node (lf 125905424130181) (lf 7084387492795500675124) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 1933420) (lf 127008023060679) (lf 127008023060679)) (lf 17114718439) (lf 15436636262))) (node (node (node (lf 1188972293469052932) (lf 136350985551916) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 61027123585039) (lf 96766150443016) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376054855) (lf 8707709969688055742500) (lf 6376054855) (lf 6376054855)) (lf 139104664527037)) (node (node (lf 87421711769747) (lf 9150359763266782461976) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 7231970430594467725324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 140752387571806) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 9297969753449839362088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 96768029491236) (lf 17114341567) (lf 17114341567)) (lf 61029808365639) (lf 3293533)) (node (node (lf 15503581351) (lf 8412670166292385923136) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 8781442897289941483546) (lf 1695949) (lf 1695949)) (lf 1666398940121808978) (lf 1116999922857476160)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (node (lf 11745468579) (lf 9298185950421209350228) (lf 11745468579) (lf 11745468579)) (node (lf 15906480269) (lf 140747824168986) (lf 15906480269) (lf 15906480269)) (lf 16980549861)) (node (node (lf 112160656171140) (lf 16644636792) (lf 112160656171140) (lf 112160656171140)) (node (lf 1369129474381430824) (lf 87970325725196) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 120958090969136) (lf 1794139) (lf 1794139)) (lf 1153061708313116862)) (node (node (lf 51129505521677) (lf 9371954879332323426328) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 122055186694156) (lf 68723570860077) (lf 68723570860077)) (lf 6510338141) (lf 3211569)) (node (node (lf 88521357631641) (lf 9150548923247225389096) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728417) (lf 120958896275516) (lf 141300197728417) (lf 141300197728417)) (lf 1925347) (lf 3285391))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 59927477755949) (lf 78074452492296) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040714383) (lf 8191237162221244547104) (lf 16040714383) (lf 16040714383)) (lf 8523833403)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (node (lf 134153036562613) (lf 8117261023746805940236) (lf 134153036562613) (lf 134153036562613)) (node (lf 53332555816989) (lf 130854501072956) (lf 53332555816989) (lf 53332555816989)) (lf 17249067257)) (node (node (lf 8117414157133615939724) (lf 7084387479601361141788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665325) (lf 107761669537806) (lf 103916399665325) (lf 103916399665325)) (lf 15101304993) (lf 3309885)) (node (node (lf 1368227) (lf 9297969755648862617644) (lf 1368227) (lf 1368227)) (node (lf 1459221260487139394) (lf 129755660517446) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 8781343808202534502408) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933445) (lf 8781713116566119088160) (lf 5704933445) (lf 5704933445)) (lf 114852675792889672658419772)) (node (node (lf 88520954929289) (lf 900812294651707416) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 8117306059743079727116) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928845) (lf 8707863110767084290118) (lf 123709890928845) (lf 123709890928845)) (lf 3211529)) (node (node (lf 122606352326807) (lf 8265006123018195828766) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 130852219371546) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307497681061) (lf 3342663)) (node (node (lf 8412526040113757855906) (lf 9298023803242437673012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 140753327095916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040714415) (lf 878307490654584856))) (node (node (node (lf 110511187370117) (lf 102266661453876) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702671) (lf 8781532959386884407304) (lf 11879702671) (lf 11879702671)) (node (lf 122609976533143) (lf 9445615761434799013924) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131196)) (node (node (lf 102815008776339) (lf 9298023787849274884120) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751533025091610) (lf 7305793435686459179020) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825364418591) (lf 140753461313646) (lf 69825364418591) (lf 69825364418591)) (lf 3162395)) (node (node (lf 1318945) (lf 9150422822457658785832) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 122056797306916) (lf 12819226783) (lf 12819226783)) (lf 131407143297191) (lf 3244383)) (node (node (lf 26940786647049) (lf 963886881912307796) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695939) (lf 7305793443383040573466) (lf 1695939) (lf 1695939)) (lf 2056419) (lf 138551888470140)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (node (lf 15772016803) (lf 9298276029010826690656) (lf 15772016803) (lf 15772016803)) (node (lf 7449862223) (lf 90170691190816) (lf 7449862223) (lf 7449862223)) (lf 16443547829)) (node (node (lf 1171471) (lf 123159530176596) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 107761535320076) (lf 12953460911) (lf 12953460911)) (node (lf 6376087579) (lf 8707863098672456384560) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 103914654638235) (lf 8264898035527627112476) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 130851279847436) (lf 35738221912093) (lf 35738221912093)) (lf 6510338081) (lf 3391797)) (node (node (lf 123708011454623) (lf 9150593959243499175976) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 130854501072956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1639378441399517284) (lf 3391859))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 96766150443016) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 9445615759235775758368) (lf 1679561) (lf 1679561)) (lf 16980598971)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 6051252709085342334988) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 120959433146436) (lf 68725987057693) (lf 68725987057693)) (lf 141304224751809)) (node (node (lf 18144022454287) (lf 954873082634993692) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 129751902421006) (lf 139100906021037) (lf 139100906021037)) (lf 6913040483) (lf 3522881)) (node (node (lf 55528894308389) (lf 7896161321232462676012) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 1802332) (lf 125908377215173) (lf 125908377215173)) (lf 69826438291503) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 8117306057544056471560) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 7305703376888051138596) (lf 134705007206597) (lf 134705007206597)) (lf 141304224768221)) (node (node (lf 101165338640520) (lf 8412471985918548705304) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 7231916387398939181068) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 122060555403356) (lf 139103053717661) (lf 139103053717661)) (lf 3178765)) (node (node (lf 87421577519247) (lf 9297933724652820332584) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 103364830920736) (lf 4362592315) (lf 4362592315)) (lf 130307497435301) (lf 3260747)) (node (node (lf 8412526040113757855876) (lf 9298023806540972556346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 110514274869385) (lf 87971265249306) (lf 110514274869385) (lf 110514274869385)) (lf 1958125) (lf 1116999920173121560))) (node (node (node (lf 900812293645844612) (lf 138550948364346) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 8781541966586139164680) (lf 131403519221903) (lf 131403519221903)) (node (lf 122060220711062) (lf 8781641061171104284708) (lf 122060220711062) (lf 122060220711062)) (lf 9445872510601273245884)) (node (node (lf 981871590655615122) (lf 1008916277895102488) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325083) (lf 8707745985290935238668) (lf 12819325083) (lf 12819325083)) (lf 123710025195679) (lf 3440927)) (node (node (lf 35736342749209) (lf 8265006128515753967656) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 140748495257636) (lf 35738221944865) (lf 35738221944865)) (lf 130857387475110) (lf 3457381)) (node (node (lf 10920724719606218145800) (lf 1008923977697722454) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925315) (lf 8707745992987516633114) (lf 1925315) (lf 1925315)) (lf 2007157) (lf 1117010368419266646))))) (node (node (node (node (node (lf 548869) (lf 1135043458626453624) (lf 548869) (lf 548869)) (node (lf 101716168319113) (lf 1144037464077221984) (lf 101716168319113) (lf 101716168319113)) (node (lf 1941709) (lf 120956614574106) (lf 1941709) (lf 1941709)) (lf 8389566517)) (node (node (lf 122891) (lf 125357211287616) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 8707863076682223829000) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 140748495257636) (lf 6510272537) (lf 6510272537)) (lf 141304358985951)) (node (node (lf 18143888236557) (lf 9150539907251877609496) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026797) (lf 8707754992490189996044) (lf 35738222026797) (lf 35738222026797)) (lf 9371954918371161194702) (lf 3227941)) (node (node (lf 53330676293661) (lf 1135017068535447592) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 122057602613296) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8255299691) (lf 3244397))) (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (node (lf 128655344107682) (lf 6051162634893771505672) (lf 128655344107682) (lf 128655344107682)) (node (lf 1958095) (lf 96767761055776) (lf 1958095) (lf 1958095)) (lf 140754200461496)) (node (node (lf 81605370723245044522893318) (lf 139652204838996) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11363716799950966136868) (lf 129751768203276) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070931) (lf 107764756545596) (lf 14967070931) (lf 14967070931)) (lf 70926889590881)) (node (node (lf 103914654638221) (lf 7084324429206577840156) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 130851414065166) (lf 68723570810909) (lf 68723570810909)) (lf 15101321437) (lf 3408183)) (node (node (lf 1008894837821505688) (lf 9150620980841263448104) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 565315) (lf 1605700) (lf 565315) (lf 565315)) (lf 15906726117) (lf 3449251))) (node (node (node (lf 1543626759) (lf 125354929586206) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 122054918258696) (lf 15906250925) (lf 15906250925)) (node (lf 14698586323) (lf 8707854082677108604960) (lf 14698586323) (lf 14698586323)) (lf 16846119099)) (node (node (lf 14429642899) (lf 7084261376612771282968) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 8191075021639542636556) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 130855037943876) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249018049)) (node (node (lf 52228882915343) (lf 8265105201110486532124) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 103364428267546) (lf 139101174472877) (lf 139101174472877)) (lf 15504007331) (lf 3260741)) (node (node (lf 99517413499043) (lf 8412724198492798189612) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 129757271130206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943847) (lf 14228676692))) (node (node (node (lf 1188972292462395396) (lf 117659287601196) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 7305703361494888349704) (lf 1433647) (lf 1433647)) (node (lf 134155184283844) (lf 7231970443788607258660) (lf 134155184283844) (lf 134155184283844)) (lf 141304224653533)) (node (node (lf 85232590831888008332066826) (lf 7895981166252251250712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 8707655913298387664908) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 9445795936206219739228) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326221)) (node (node (lf 122608365592719) (lf 7896017203845363302440) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 129753110380576) (lf 12953575611) (lf 12953575611)) (lf 1099004218327990436) (lf 3195229)) (node (node (lf 11745419427) (lf 1008916280579457088) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 8117360110635189665818) (lf 876623) (lf 876623)) (lf 2105521) (lf 109964250579008)))) (node (node (node (node (lf 548883) (lf 94568200896536) (lf 548883) (lf 548883)) (node (lf 792726454291169416) (lf 8412724220483030745172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758931085) (lf 122056126218266) (lf 13758931085) (lf 13758931085)) (lf 16712114405)) (node (node (lf 1206988890263601156) (lf 14228717652) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416605737) (lf 140746616209416) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120868889) (lf 107763951239216) (lf 8120868889) (lf 8120868889)) (lf 1153061709118554334)) (node (node (lf 51129237069837) (lf 8412724187497681911832) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 8707854071681992327180) (lf 33539064504349) (lf 33539064504349)) (lf 9371954918370892693662) (lf 3457321)) (node (node (lf 10625756967207516225564) (lf 9150539916047970631720) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557171361) (lf 140749300564016) (lf 106115557171361) (lf 106115557171361)) (lf 16040943843) (lf 3162479))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 76974940848136) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165199) (lf 8707709967489032486944) (lf 13893165199) (lf 13893165199)) (lf 8523849851)) (node (node (lf 113261375897743) (lf 125359358771296) (lf 113261375897743) (lf 113261375897743)) (node (lf 134702859460773) (lf 6493947545257412608012) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 120958896275516) (lf 16846119067) (lf 16846119067)) (lf 141304359002361)) (node (node (lf 846764701413228684) (lf 6862999529118679597084) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187757) (lf 90169483231246) (lf 106115557187757) (lf 106115557187757)) (lf 15101321377) (lf 3391803)) (node (node (lf 1335331) (lf 9372080988917983051816) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 120959567364166) (lf 1728707) (lf 1728707)) (lf 15906676909) (lf 3391869))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 140746616209416) (lf 12684992653) (lf 12684992653)) (node (lf 14698569875) (lf 129753110380576) (lf 14698569875) (lf 14698569875)) (lf 70926889361469)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 6493992581253686394892) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 8781641079862801956934) (lf 139103053766869) (lf 139103053766869)) (lf 3252619)) (node (node (lf 88521357615247) (lf 9298275991627431346204) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 122056126218266) (lf 139100905906333) (lf 139100905906333)) (lf 59930162274341) (lf 3211591)) (node (node (lf 99517413499013) (lf 8264979113515059462196) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1949806) (lf 127008023044231) (lf 127008023044231)) (lf 16040911023) (lf 16644595832))) (node (node (node (lf 92919001325703) (lf 138550008840236) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 8781442887394336833544) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839052823) (lf 8781496945983028166692) (lf 5839052823) (lf 5839052823)) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 9297933715856727310360) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 8117414146134136815628) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 8781713150650979549278) (lf 53332690001951) (lf 53332690001951)) (lf 3260687)) (node (node (lf 8191210140627843104910) (lf 7896044225443127574568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 103365099356196) (lf 12819325103) (lf 12819325103)) (lf 1612349146651181094) (lf 3342685)) (node (node (lf 15503515783) (lf 9150593972437638709312) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 8117414153830718210074) (lf 1679555) (lf 1679555)) (lf 2056437) (lf 116561655914580)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (node (lf 12550791341) (lf 8412724221582542372950) (lf 12550791341) (lf 12550791341)) (node (lf 6375989319) (lf 6936714450018637217824) (lf 6375989319) (lf 6375989319)) (lf 16980549845)) (node (node (lf 112161729912964) (lf 16913072252) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879702701) (lf 90169349013516) (lf 11879702701) (lf 11879702701)) (node (lf 6376104027) (lf 8707854091473201627184) (lf 6376104027) (lf 6376104027)) (lf 1148555359906676926)) (node (node (lf 51131384602653) (lf 9372080980121890029592) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977645) (lf 8707863078881247084556) (lf 35738221977645) (lf 35738221977645)) (lf 70925010329693) (lf 3309873)) (node (node (lf 106113677910173) (lf 9371909852132142661672) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 122058407919676) (lf 106115288670369) (lf 106115288670369)) (lf 2056427) (lf 3309935))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 84671522357256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695945) (lf 107762877497376) (lf 1695945) (lf 1695945)) (lf 17114833147)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (node (lf 134152768102564) (lf 8191048000041778364428) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725718605853) (lf 8117459212916736180292) (lf 68725718605853) (lf 68725718605853)) (lf 17249067201)) (node (node (lf 990895282651873420) (lf 9297996768450533867548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665309) (lf 8117459183229922230286) (lf 103916399665309) (lf 103916399665309)) (lf 141302345474209) (lf 3350935)) (node (node (lf 1859747) (lf 7084387488397454164012) (lf 1859747) (lf 1859747)) (node (lf 1459212463387459588) (lf 130855172161606) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1957999) (lf 3359103))) (node (node (node (lf 13355835527) (lf 123156577386536) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 6493992579054663139336) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820741) (lf 9445804910420125663264) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672658288700)) (node (node (lf 101715631349897) (lf 7822176175558769311768) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 90169349013516) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 129755660517446) (lf 139103322218709) (lf 139103322218709)) (lf 3227913)) (node (node (lf 105014166282383) (lf 900814494748737576) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401632412) (lf 140747824168986) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 125909316706469) (lf 3162443)) (node (node (lf 8412490009117514285188) (lf 8265105214304626065460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 140753461313646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407411994799) (lf 954870333587488792))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 8117459179931387346952) (lf 16040468655) (lf 16040468655)) (node (lf 122060220809414) (lf 108862657576996) (lf 122060220809414) (lf 122060220809414)) (lf 9445872513900345000124)) (node (node (lf 120407194820755) (lf 9371810764144247308312) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819341499) (lf 8117450174931155845132) (lf 12819341499) (lf 12819341499)) (lf 105785658228184424664186958) (lf 3195163)) (node (node (lf 18144022470681) (lf 9297996775047603634216) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 1343524) (lf 17114325167) (lf 17114325167)) (lf 130857387704518) (lf 3277151)) (node (node (lf 31338833158153) (lf 1008922878186094676) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 8117450182627737239578) (lf 1794255) (lf 1794255)) (lf 2056403) (lf 963886881576763476)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 15772115119) (lf 9372063005305799114848) (lf 15772115119) (lf 15772115119)) (node (lf 6375989263) (lf 9445471644047699640352) (lf 6375989263) (lf 6375989263)) (lf 16443416757)) (node (node (lf 9961448981879698046982) (lf 125358553464916) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751766697) (lf 108861046964236) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 8781650074967428808752) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 121506840682651) (lf 8412471988117571960860) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 140746884644876) (lf 68723839311917) (lf 68723839311917)) (lf 8657838173) (lf 3424565)) (node (node (lf 106113677893785) (lf 9298167911833444024360) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545760) (lf 140750105870396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1639370194860933164) (lf 3473779))) (node (node (node (lf 13221798021) (lf 105563719991326) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 103363220307976) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843405) (lf 108862389141536) (lf 1843405) (lf 1843405)) (lf 17114816747)) (node (node (lf 10671562903) (lf 5829873772398985314328) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 6493974566855176880140) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 8707854102468317904964) (lf 68725718556701) (lf 68725718556701)) (lf 17249050849)) (node (node (lf 52229017165851) (lf 963880281889751068) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021021) (lf 140747018862606) (lf 139100906021021) (lf 139100906021021)) (lf 15504023779) (lf 3547567)) (node (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 129757136912476) (lf 125908377247941) (lf 125908377247941)) (lf 13503584176538450182222) (lf 13087473688))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 8191093033839028895752) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364932) (lf 8117360116132747804708) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139105067180253)) (node (node (lf 828750302635278472) (lf 9297915701458217795608) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 7305703363693911605260) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 8707863122861712195676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3195149)) (node (node (lf 105014032031887) (lf 7895990182247599030312) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 107762877497376) (lf 8523358271) (lf 8523358271)) (lf 134705543946405) (lf 3293515)) (node (node (lf 3154452519) (lf 8265105217603160948794) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 7231862351899992031258) (lf 13490512009) (lf 13490512009)) (lf 2105583) (lf 1008913530189774888))) (node (node (node (lf 7379454317793297612932) (lf 13423345728) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419407) (lf 8191345235418162102280) (lf 11745419407) (lf 11745419407)) (node (lf 6510272597) (lf 9445723847825856102436) (lf 6510272597) (lf 6510272597)) (lf 2089087)) (node (node (lf 981886983952629915) (lf 1117002668952191000) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 8781532961585907662860) (lf 16845856923) (lf 16845856923)) (lf 123710025162911) (lf 3178785)) (node (node (lf 53328528793625) (lf 8412580081105698816040) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567473) (lf 103365904662576) (lf 70922862567473) (lf 70922862567473)) (lf 1925227) (lf 3408231)) (node (node (lf 97318121824421) (lf 1117010368754810966) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925339) (lf 8781532969282489057306) (lf 1925339) (lf 1925339)) (lf 8389599349) (lf 1026943873429831776))))) (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 8265105231896812109908) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679501) (lf 8707854079378573721626) (lf 1679501) (lf 1679501)) (lf 7852564533)) (node (node (lf 221195) (lf 136352327729216) (lf 221195) (lf 221195)) (node (lf 8781505959783715618958) (lf 8781650052977196253192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120885273) (lf 7231970450385677025328) (lf 8120885273) (lf 8120885273)) (lf 141304358887647)) (node (node (lf 33537319477275) (lf 8265105198911463276568) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 8781541968785162420236) (lf 35738222026781) (lf 35738222026781)) (lf 8265145767599913156766) (lf 3309861)) (node (node (lf 53330676293657) (lf 1144024267790204968) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421873) (lf 1441840) (lf 106115691421873) (lf 106115691421873)) (lf 15906726115) (lf 3260781))) (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 128655344124066) (lf 6936606350433440595976) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695887) (lf 7231970441589584003104) (lf 1695887) (lf 1695887)) (lf 140754200461496)) (node (node (lf 96217938911367) (lf 123159664394326) (lf 96217938911367) (lf 96217938911367)) (node (lf 1387172460931514421) (lf 130851279847436) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16846151899) (lf 8707746011679214305340) (lf 16846151899) (lf 16846151899)) (lf 70926889590849)) (node (node (lf 121506840682637) (lf 7822194192156302082076) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570745373) (lf 7231817309306648477710) (lf 68723570745373) (lf 68723570745373)) (lf 141302345490653) (lf 3424567)) (node (node (lf 1008911880453079196) (lf 9298194933431208296488) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 581699) (lf 129755526299716) (lf 581699) (lf 581699)) (lf 16980484331) (lf 3187075))) (node (node (node (lf 4764852231) (lf 139648580960286) (lf 4764852231) (lf 4764852231)) (node (lf 12684992677) (lf 1114120) (lf 12684992677) (lf 12684992677)) (node (lf 14295916691) (lf 122056528871456) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 10671546503) (lf 8264852997332330070040) (lf 10671546503) (lf 10671546503)) (node (lf 104465954029718) (lf 87970325725196) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441811996) (lf 140750642741316) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303956119745)) (node (node (lf 52228882882575) (lf 9150593952646429409308) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 107762474844186) (lf 139101174472861) (lf 139101174472861)) (lf 8634112179769926238370) (lf 3293509)) (node (node (lf 125906229436579) (lf 9150593961442522431532) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 130856782774366) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 17114718443) (lf 14362894422))) (node (node (node (lf 9740061028098481635332) (lf 123156845821996) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 8117360100739585015816) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8117414159328276348964) (lf 1761367) (lf 1761367)) (lf 141304224522429)) (node (node (lf 85232590957989897477251082) (lf 8264916047727113371672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 8781442889593360089100) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 129757271130206) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 8264952085320225423400) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 130852622024736) (lf 12953575599) (lf 12953575599)) (lf 1099008066820014244) (lf 3244381)) (node (node (lf 15503515811) (lf 1117002671636545600) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8191147086930162090010) (lf 876635) (lf 876635)) (lf 140753462198448) (lf 954870336271843392)))) (node (node (node (node (lf 1106053) (lf 95667712540696) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 9150593983432754987092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906611405) (lf 8781650062872800903194) (lf 15906611405) (lf 15906611405)) (lf 16712114389)) (node (node (lf 1206988891270258698) (lf 14362935382) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369121227842879528) (lf 8781713103371979554824) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120967193) (lf 8117459201921619902512) (lf 8120967193) (lf 8120967193)) (lf 1153061709118554302)) (node (node (lf 51131384569883) (lf 9150593950447406153752) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 8781641047976964751372) (lf 68723570860085) (lf 68723570860085)) (lf 9371950412022486253726) (lf 3440943)) (node (node (lf 10625756967207516225560) (lf 8265105207707556298792) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728441) (lf 107764756545596) (lf 141300197728441) (lf 141300197728441)) (lf 16846282987) (lf 3211631))) (node (node (node (lf 4630618117) (lf 13423050780) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8707493781512778776584) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845519) (lf 7305793446681575456800) (lf 16040845519) (lf 16040845519)) (lf 8389615675)) (node (node (lf 927837191354310790) (lf 136354475212896) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103366442524836) (lf 6936669403027247153164) (lf 103366442524836) (lf 103366442524836)) (node (lf 9224371956933029675162) (lf 8707854098070271393852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249067261)) (node (node (lf 990879889489084556) (lf 7084360458003596869660) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187741) (lf 96766553096206) (lf 106115557187741) (lf 106115557187741)) (lf 141302345490593) (lf 3440955)) (node (node (lf 1351843) (lf 6862999537914772619308) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 122059079008326) (lf 1859779) (lf 1859779)) (lf 16980484301) (lf 3416479))) (node (node (node (lf 13355786375) (lf 13423149096) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 6493947543058389352456) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 130852622024736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329235005)) (node (node (lf 1677910025) (lf 6862945483724127797272) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 6936714439023520940044) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 9445723866517553774662) (lf 121510733455517) (lf 121510733455517)) (lf 3547567)) (node (node (lf 122606352326811) (lf 9372062967922403770396) (lf 122606352326811) (lf 122606352326811)) (node (lf 7084401006900703232156) (lf 1261594) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13134604257418382426148) (lf 3227975)) (node (node (lf 125906229436549) (lf 9297996781644673400884) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 2097280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 17114718415) (lf 16913031292))) (node (node (node (lf 110511187370119) (lf 139649520484396) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702695) (lf 103363220307976) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 8117450188125295378468) (lf 122609976631495) (lf 122609976631495)) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 8264952076524132401176) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371881811994) (lf 103363488743436) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 69825498701855) (lf 130857722298476) (lf 69825498701855) (lf 69825498701855)) (lf 3293455)) (node (node (lf 8191210140627843072142) (lf 8264979106917989695528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 107763145932836) (lf 12819325087) (lf 12819325087)) (lf 1612345298024710182) (lf 3162463)) (node (node (lf 1384489) (lf 9298167925027583557696) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 103364428267546) (lf 1794253) (lf 1794253)) (lf 2007267) (lf 117661167542358)))) (node (node (node (node (lf 1204359) (lf 13423018008) (lf 1204359) (lf 1204359)) (node (lf 15772016813) (lf 9150593984532266614870) (lf 15772016813) (lf 15772016813)) (node (lf 7449731143) (lf 8117306070738196004896) (lf 7449731143) (lf 7449731143)) (lf 16980549813)) (node (node (lf 112161730035853) (lf 17047289982) (lf 112161730035853) (lf 112161730035853)) (node (lf 106114751783081) (lf 96766418878476) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 8781641067768174051376) (lf 8255152219) (lf 8255152219)) (lf 2105473)) (node (node (lf 51131384569869) (lf 7084261378811794538524) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 8781650055176219508748) (lf 35738221977629) (lf 35738221977629)) (lf 53332690051105) (lf 3326257)) (node (node (lf 106113677910169) (lf 8412724196293774934056) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 1540156) (lf 141300197695649) (lf 141300197695649)) (lf 1941613) (lf 3342703))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 87970057289736) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843407) (lf 8707745996286051516448) (lf 1843407) (lf 1843407)) (lf 16980599019)) (node (node (lf 115459056910483) (lf 138555109113976) (lf 115459056910483) (lf 115459056910483)) (node (lf 134153036538020) (lf 84671790792716) (lf 134153036538020) (lf 134153036538020)) (node (lf 68725987057749) (lf 108864805060676) (lf 68725987057749) (lf 68725987057749)) (lf 17249050873)) (node (node (lf 990895282853224588) (lf 8265006121918684200988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100906021045) (lf 108861181181966) (lf 139100906021045) (lf 139100906021045)) (lf 17248821409) (lf 3375425)) (node (node (lf 1351717) (lf 9297996777246626889772) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 140750776959046) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 69826438324327) (lf 3383707))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 6936714436824497684488) (lf 103915728511117) (lf 103915728511117)) (node (lf 7852433477) (lf 6936768495413189017636) (lf 7852433477) (lf 7852433477)) (lf 114852675792889672121417788)) (node (node (lf 87971199107208) (lf 7895963151853741735960) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953526453) (lf 8707601870102859120652) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 130855172161606) (lf 123709890928797) (lf 123709890928797)) (lf 3293449)) (node (node (lf 122606352326799) (lf 7895981175048344272936) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298010295745849426076) (lf 90170691190816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 134706081079493) (lf 3195211)) (node (node (lf 8412526037914533249156) (lf 9298167918430513791028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 6936696432321592819738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773485231) (lf 963877532842246168))) (node (node (node (lf 756688309476966532) (lf 138550545711156) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 108860778528776) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220809366) (lf 8191345250811324891172) (lf 122060220809366) (lf 122060220809366)) (lf 9445872513899808129212)) (node (node (lf 120409073901723) (lf 954873082366558232) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 8191237151226128269324) (lf 12685107355) (lf 12685107355)) (lf 105784551419033653416149022) (lf 3244315)) (node (node (lf 35736342749213) (lf 900825489865179176) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 129753378816036) (lf 17114325151) (lf 17114325151)) (lf 130857387704486) (lf 3318163)) (node (node (lf 10920724719606218145828) (lf 1026937276695609428) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 8191237158922709663770) (lf 1925327) (lf 1925327)) (lf 1859795) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (node (lf 102266259734690) (lf 9372081019704308629600) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 7231916398394055458848) (lf 7449731087) (lf 7449731087)) (lf 1693423836756607032)) (node (node (lf 9961593097067773902854) (lf 126458065109076) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879686313) (lf 120955675049996) (lf 11879686313) (lf 11879686313)) (node (lf 14832853203) (lf 129754184122416) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 103914386186381) (lf 9150341751067296202780) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 96766553096206) (lf 68723839311901) (lf 68723839311901)) (lf 6510321697) (lf 3473717)) (node (node (lf 123705863938201) (lf 9371954888128416448552) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595480224) (lf 108864805060676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1639378441399517228) (lf 3252619))) (node (node (node (lf 1105927) (lf 13423067166) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 107761266884616) (lf 11879686309) (lf 11879686309)) (node (lf 1843401) (lf 8707755003485306273824) (lf 1843401) (lf 1843401)) (lf 17114816731)) (node (node (lf 10268893319) (lf 7084252369413516525592) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 6936696424625011425292) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 9445723865418042146884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050817)) (node (node (lf 18144022421519) (lf 1008916278163537948) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138605) (lf 87971265249306) (lf 106115557138605) (lf 106115557138605)) (lf 15772459235) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 9150539918246993887276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 130856648556636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503516619794991923246) (lf 11543085067))) (node (node (node (lf 22541666164743) (lf 105564659515436) (lf 22541666164743) (lf 22541666164743)) (node (lf 130303739076749) (lf 90169080578056) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963908) (lf 8191147092427720228900) (lf 120960574963908) (lf 120960574963908)) (lf 139105067180221)) (node (node (lf 101165808427144) (lf 9371702677753190219800) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953526441) (lf 8117360102938608271372) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 129757136912476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244301)) (node (node (lf 122606218076303) (lf 8264925063722461151272) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 120957017227296) (lf 8523341883) (lf 8523341883)) (lf 1099008066820260036) (lf 3342667)) (node (node (lf 6912548903) (lf 9298167921729048674362) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 8191093043734633545754) (lf 13490495625) (lf 13490495625)) (lf 1958065) (lf 1135014319756378152))) (node (node (node (lf 900812294652502150) (lf 116561118134336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819226767) (lf 120955406614536) (lf 12819226767) (lf 12819226767)) (node (lf 8120885333) (lf 122056797306916) (lf 8120885333) (lf 8120885333)) (lf 70927023726687)) (node (node (lf 981886983818403986) (lf 7896161310237346398232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004373065261210) (lf 9445615748240659480588) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 140202833862815) (lf 3211553)) (node (node (lf 53330676293663) (lf 9298023796645367906344) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 107763951239216) (lf 70922862567457) (lf 70922862567457)) (lf 7449976939) (lf 3457383)) (node (node (lf 97318121824393) (lf 1144031966519083094) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173398220994) (lf 9445615755937240875034) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8121131109) (lf 1117015865977405536))))))
set_option maxRecDepth 524288 in
private def p26293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea420083c097af12a40af8e52955f2f5c55f8aaf02122bb25ebcbd7020a044c5f64bd7985204345eb4e59846a3962731c6d31cc31ea436e4e5f8392083272ec3831739389e71388829cb70ea401e83c29953328c3248ca89cb308a41178dd7159d1da63b487930e89395e24e84de9cab0b7c0d54e5381f6394600b80a89c9f18fc3484e4d8ca2167a4d4c9a9133a1a7c4d64e4b842e0ffa389c7130521392613f82c697b31b4c0314ab380a211ea555c36f05fd163e2c78111020e0454559458f8b1e045c0878aaa8b1f2b0c0858bd88af317cc2c785790bb1391e44588830d3e221a722c5210985390e14085910441062638181889c830dec1484e3f8dba1ea43698e3d81a2018a71dc5950bf138e610c83fe9c6f06bc11247178e6a1c5a71ac4430bf138ce2c88dbe8f371e6c2f54e31815e005c0804e2f80320752716ce150bf138ae28f84c09c5302f46d34e27887e21f2034c0d100d1389609e851b1c3703440c546d58812386a035c79f0daa01a6035800100d1388e06681a89c4311546c74e1b8752386c26e4e1f88b611647064e1d8dc21c0c0c84e1b88b611647074e198a0a032423c4de58a0e02a42218de49c2f06bc0eb4e15875e164c1ff4e138b2a164c2fc4e11809202aa6cec49d1b39383e1ff8e0d8b1e16342fc4e0b86f60632508c51d1421382628e84be9c0f100c29984409c0b12a407e4e03836a089a700c68b0a1537fe01a80d5040a02026fec4071bcf00e46f34dfb875e17e26fcc5910492356a6fbc1af043d37d628d80d1032137ce0d781d09bdf04646f780929be314542614def87de03ea6f6c01101fd37ae1248d429bd3012468246e58e6a1b926f3c24901311c0e3c987029b8316441138dc104451d963d487649bcb014423c4de3801e02a26f0c7871bbf34bc2614ddd8b220ffa6edc49d0a15376624e86870a4e142a6ebc2811bab16446ad4dd38c2a19ca6e8c0490151373e2c882269b9b104409380929b97009c0464dc982ca0dd40574dc7825206aa6e2c02700c9370e17b80fc8df31e4c37c4dc1835e098a6dfc1af044d36f602783db07a536ee01e8db9848e06bc0ea4db79b5e02326dac253054536ce328823d022e167c684808e9b6314343b5438b87160e5c1634daf9a12167a6d6c28101551c563bb87149b57104c04c4da9881e34a26d3c07b00f20b9406c478982a20554163456d83be15b2286c7770f11142628683f50a11173e1fb83fd0a0d171e2e785c707fd369606284769ad70dc46b54da385b60aca6d0c0630dcf1b9c3d386d098432af40868c209b3f0afc15d81709b3b14a4271475f8ebe0fa26cdc79f0da935b637487838f521e0a5f2cd6d054d1ede17486268f6b044c5f24167857e0aec0b347378e6e1edc3da4d99893605140724d9785860e826cacd8d01191d063d487409b1f0e940178d8f0115364e0648d91888611e26c7c3b51b1b1b9439a87488e771cec39e87b28e3b1e9438e472b8f6e1caa6c5c10d168d078e0f185789b132d7454d8105168d35f60b682a68e47184c2d586708e430b9c31346758bea19d2384c6131af907de0fb82b90e461c22367c6cf0e41361e0828b4c9b0b185c1594d83828a2cfa386c7990e1936062d886768f471e943d14d7f8c2619d26bec5ab0ce505b638d87a082d305a4161816c9af7062c6bcc6dd0f521bfa6bbc6130b56157c2f986709aeb185c33a4d738d9e1cea6b0cc051ac22c2a3bfc7990efd35c630882dd0c4935be29e85789adb1ce438dc7af0e3535ae32086908e171e943854d6983d617342bd4d6782262cfa6b2c61b0569358e0868d61820a2d7a6afc6350d1d35762c58d5b835e08826acc8eb0912238a6abc44308c519ee25180fa8cef19ec2f686769aab03046a9c44308ed241e30689068acf184c33c85638be615822a2c6150cf1079e0f385450aed0e8e2f685f508c1037e2b185ef0acd035e06f82bf01ad0e7e1d182bb073d35461738d4f8c1e18a26a6c1271a9700ec0494d499382120c4e24d478c32157a6a2c2e5041d350e01c8d069a83097c2098039012934fe3c287438f3e1d0a69ec2e30c5533f601d8cfc87a70eac1e94d3b8076103404a490f85ce18aa108c21105861a4a232c2df05ca06a222fc45f0be21192485c5ed0bea117212ac2550129084623b85f50d19083610682bd0421241e1738628920b241c482890b08fa243a4cdc2e90c55264e1748628931b34ec4c9899b08fa263269dcd3b131e11fc4c54d3b890612244c4490791fe241c23f890091ff120c24488fe9a7314f42bb4d378c1a188a69ac28f0e271b743d487128d9b023436f86cd0e860eda699c2d7073934c63708d2f8f261da2696c3a50a9a00c41db4d2b888a17e2694c58b07fd349e3a387078eee1c1a692c2670141348e25483fe8e0b00b4382808d81060232690c0131a31347e01881f300860192313c60b0c4d34761288d06814302140504d1b884e345a68cc2431a0d345e13980aa8e971e9c3a547238f6e1c8a68ac20300f5344e02380a09a231b6c687c7a70dcd343606982c68de71e9c3794d0b8dea1ea43744d098f121ddc3714d07880e0252382c1bf0dbe1e7c3824d05884e02aa681c3f107ee1102680c1e3058d33fe1b8864105fd072e0e181cb004533f620683c299f7078c2bb4cf9859606f418a82a499ef030423b4cf580ae0f5a2b6c53b0ad9) (q (ReplayFast.packedGroup 6 0x1bc479f4f7181a23dc27c4c26701453e167c283b49edf00cc7b74d25883e34927c3c4110242024a7c2c7691ddd3e0e3248521098d3e06167861e9eff1d6c3b14f7d89c6137c30a86370bf1190622883b486e319041b8868e8ec31d843a84f7b9a5e0fa27bcceef1e7e3dde378876c9eeb16541ff4e299c5201e27b9c47d078d3dc60208f449edf090c04a4e2b88aa38aa7b6c54d1e713dae2bf84930e513da6064847a9ecf012468b4f658c2615827b1c49d1b513d8620d872884ef02a413b80aa9ebf3c8c0484e4984fa39227aec48103153d6e0b18165058d09de1b982769eb3112c23c4eef8a2e3bba7abcea503b53b060ed8043082a3b027aac49d09b93a963698e611d4911c6238844e9ea7071c0114f51857605aa7a7c13d093603927a6c1e707ad3d2e0288053058d399e0ae8e669c7f010471f46f9893204ec37c80e49e9300640eb4f479cc6076a7a2c1410a363cfc0c58f438e061bb27a0c6d11a1e3cfe20e8141013d3cf602384190276041479dc09f1a22022a79cc57f0b392f660d78bd89e6f0b6c06e4f3581a23a72799cf230115348e2c88d229e63088411281e11e5f0db41434f2d8a2a12fa795c41304be00e404c46e78dce019212cc41304b2025a794c22d01193c9e0da85469e433c846894f25883a05140514dd182ae10c46e84dad886636b2791cd8d076d3c863748e6101193c7e2c485870bf13b9e3a08ee69e3b06d42b24f1b83a207542ac82b29e331d3c3b34f179cca17e42c483fe9e2b0a041134f138752102c1ff4f11895a0bf407f4f0f8e723c3637380609dfb107477e4f0b803a0752784cee501413c1e25084a305fd3c1611681f31b96398c6e242458b1609141104f03895617e2780ce6301193bfe7318dca9dfb051404f4edf84963b7a77dce6101213be63748e61011d3bde16c8ef58c3a0aca779c04100c91dfe0f98e6c8ef700f42ad83c48bd70dc432086948a9f153c3bd85ea85731dfc15c4ef1815201441634739883e1ce276fc03d0ab6162c0d78edf03b2075416c82b29ddf12542604d0d81aa3432763c4951d8d3bb6372808a9dd71b6c0454ee98e961cfa773c549076d3b961328d5c9dc70db417f4ee189ee1dd43a84edf8816155c2d9861507893b763a68e6101153b6e3a586d09db300ac3a18eb29daf16743c28743076d3b5622380b69da7013c03c46878d0e1412768c64515553b3e16380c78186031c0114ecd9a1e027a37cc6f90dda027a738c2431ce1348e2178d229d970f04764c6190ac13b1e28984c09d8b19242cf4e2386f2388a761c02903e60192760c46b0da21d2c1e34ebf9cfa01da6a5c40d1a953af61218d3a8e730104692472d870a1cb439c4ebb84e602b275cc4950ebd3ade216805504ca02ba75ac02f1d6711541da47b98932039a398c7310f713ac61f384c29d5f004c1104ead8aaa15742fc40d381a607fa754c6f309323aa40724eab892a1d5a754c00d0e513a9e0f780649d4b009c0454ea3805e0ed2750c041013d3a7e11a8dca9d3b01040314e938082028272cc3f70441388621680551b59380624f84a10aaa17e26f2c0471bb311ac1e34d9984ce344a6c7c1450f322f5e003809e840f15fc13385c083ff07fc10382c691ff011c1e347af885a015405447ad80821b6c68780a08edf1df43b7865483ef009c0fb47a9886237923d3c2331cb11e960418e208f3f020c6c7479d847e3a4a366c3a50d991e6e2178e008f33021c6cc47938c3a118a3c6c48f11fd0ed61d283b487730e941dc43b3874a0eca1dbc3a5076d038e04380e281d3021c07440e7810e039a1e4c3a70791039604380e481470214051409d810a0272052c0850149027e042809e878f0e9c1e3408b8106022a047c083011d024604180908e7b10c45eb4735885e3762398c73d0e611c9e3d287268de31cd437847578f521d5a3bdc7990ef51dde3d7879a8edf1ebc3d6472d8f5e1cb2399c7770e651d863c987608e9f1e7c3a747298f4e1ca23aec7a70f191d6e3d3876e8bd71e742f543e98eb60fa23acc75907d11d5e3ab83e88eab1d741f447298eaa0fa215cc72905711c9e39382b88e4b1c9415c4d13883202146894e9b806e0f0a74cc6c51a7936962258da49d2f0b9c31243d787560f5a1e7c3ab079d33d61d58cf4889f0eb422743c187520f0267cc60719f10f561d583d487a30eac1e84547875e151a1dfc3a9077d0f161d483c487870ea41e14e8987523a22141c43305053a562138dd08e431adc3904d5d8496357267ec3a919f93a4e139814d015a0fdc6ad4e9188a2137a747c055085a345a3c8c5c109f21e443bac7930ee93a3611f8d5a9d171d043694bd9847e075236ec08d0dba1ea45ec4e89807a102422d855d078939962508e649d0f0fac1fa84de84ef09dc16347958eee1e52742c23f04e606bc10f8d5b07ee165455580ac9d07104473f46cd805e08ec2a686cc9d0318ec1124e7d809639f273fc243012d39f602682c69cf715fc2e041f79b8a018c16a81f69cf310440938e778066024a73ac48100c51b6639a86d89a9b10246a64081823a19ea03fc07f001e0202739c6130ce539c62c88275044139be32884c29cdb010c6e24e6b81a2147c0c841db808638f20e9c1db0026074a141c053050602aa734c445095d399e0ad82c69ccb127c2fc4e53805e1b3237ac7a90de9380e2c98e0297db) (ReplayFast.packedGroup 6 0x42ae292850aa1531ce413390a69d43107475050a78e220a3a852c24d012d428e01c90a284b700e412d80949cd70dec73550a384b60262850cd9b00d1427e2968440a13b1afc0d545d98b22176284ad0950141426e027807aa1330bec10f509787e208921fdc3fb004509ee13d8fe09cb3090c72c413f808a04fc04f4ecd9d9a018a4f3c6a313cd38be0078e2ea12b1bbc3ca85c0a12700640f383d2a12300d45ec508f80663462846c42107ba013c1e9508b843e007407f50899ad61762843c0331a0d4216080801d043d371e1c88dc6a10710440908e76a103001c072507f8162052c07d507d848e356a83dcd31011d41e612e858b20c141de2ac85530bf11e4605480ab027209943c8507588420f82839c6510afe36ba838c2db01b515be0ef853b0add41be1a28676a0db040c5784f9785ee088a47fc41911fd3abe1258e369cb7100472d45858afe16142a74e5984e63abc04a800f002639640554eaf84e60fac1f88eaf1f2d3e2e2098261012d38a60248e291d291d4e6f280471f161d4a835c40704a941a6021846b1dc20f1a833c49902120392832c033049a341a831c40107b20efa47fc74b1a1e011c47f809f08ce406a830c1af05ee08921e4c04307913fb606484770bee3fb282fc235011906461c181909d23040c748505d80ba0f8282dc5250881416601381131ead415e1da8769097d41560688816a0a702a40d4805100a60e2a828c443209f032423b504d88020f641e0504b880e401a824c3dd00f20f440608da69ddb130c776876c889f02d4227504782ae1eba3b3c7670e860eca80cd019011d41162038e76a08710341e04fc182423f02820cc570db540fe0858c56a07b00ec1e249c78086018a4dec9c7091a26f281dc02b1e6940e62918519189106462918190a06f04147f9503580aa10b41e85033818211e2818c2c305760372194c1b903760ca27a4c00f1e911b7602086dca05f10241e2502d9e9201da815c4672053106447f406b80d61b7a750c1451d41409e1248094a04b08dc0485023884e02a27d0c411024e025a05dc0bb016d13fe27f8f8186ee1a4a4dcc411025602624dbc4791f4211da4dac4770f1926c675689af807a0f1218dc31b06420c444e54925935e0c1c490830312490c1e4d78307061a26c24d7c923135e0c5c4da49b39f0226e44d98303136d3e067c089b5061e26c27c0c309063226ba36ec0270db92cde59b81451805278e4f289e70906278a799ccff0bb102fe05f80bb00453bee01580629b4300bc0464d95808236840504d8f8b9a0f4a644c1290cce1382635c863101a12344354c578de6343c20e8d8e8f333c943cc86e900063bea578c02f1e652b560628022959f187415a49fd93fa2b54567823d0476315a56acad5191208dc6304ad5846208b463549fd952e2b3c578822b15ad27ee4338865090621aa47ecad50a9a2c6204ec041013923ee1b9836f1b9d23e647c89fb11f6120c47e49fb890e121450048f993f623e424789fc959f08d41178233159d342e5c38aa3174a08d45074a178c063e02367c6cf0f651eae39587aa941f00bc6ca83b49417011c0208a64940f0ff41f7809900260892482c10b011d015e02b83d28f333c9468587988f1b24143c68a07090a12045074a079416122c50b478d891a1e342438a06a043046c7fd501f82be3a5280ec2350b3d406e09c850697af2f5c07250199a62130280bc0470791139e7ff8dca89c313841f784e6a02b101c049501387fa03dc1135011805e3ee2807c427088113e633f84f8a01b04ac12b8096a0171d6c39f4daf9b5e0242804c4a9029e141a803c3dd0881401622a9003876a1da42605001829a02a27ffc02700823a4c04f8dc500c60d8405c828b03ba07da7fec6e30dde0234000809e9ff70fc41f782f71ff303fc7fbc01d04493fd602183c69fe700bc0454ff185ee03fa7f7cd7103a13fb62e6863983d615da0f2c02303ca0b1a31bc6370c720ffa7f5c00f00320762142c2851fd305540564fe7875210241ff4fe58822049c26f4e53874a394a7f1c5911d190bce31982f29fc3015421680aa9fbf1abc1ba85d11abd3f7630b863b05fe0aec1b68d5d05613f6e34e8fd986ba0e127ebc5c70d1d3f562008e9a9fa703b45554fd18c6a1a427e7c00f07a537c624a8df09f9b127421783fe9d0b00b411d808c8f3b1e747424fcb86ee1a527e4c4df09ce124c3238fc78e521e042cf42558072095238fc3f70b9e14141bb868e8e1b1c3438f4fc5893a3eb27e1c11d1f83128c26f4fbf84ca344a7dec5270d0d3eee0138fb98226022a12cc12704b11a1e21786869d9b3b343684fb7821a12642604fb58862055c0544f7b9d8e12547bd4fb38b12161c7d8c45b08b217e27d7c13b013d3eb621885069f5712643ab4fa982ee0a42388cd0f0e213e9e1d585410a7a008c1ea83d3085236927d2c52709c53e8e2148d549f4310a41e94eb380563aca78ac5911e293e7e00480649a3f00ac68f4f9d8c760bfa7c2c4551f09349e1178d269f3700a47604d278afe1d547b641bf9a4e06fa7ccc02b08aa38ac3b483b49f2f090c7cb416382c602a27cbc273012a02ac1f88f8d8032088268fcf8d1a3d3dd62538f748eab14343aa4f95806215341dc4f93808e106404f4f918e9e1d627c7ce2b0ec61d9c379874301ca000c1da4f8d8da615343a083b69f17))) (q (q (ReplayFast.packedGroup 6 0x7cc0358f289ceb453c0218e749ebb11f47ae51c78916283a8e2c2351ca5470e1168b76a29b10548a651c183d615ea8dfc4a3020134d669a905e8b0b04a427045838b0616128dec595044146ee0a680fca37308a46d682810b223e328dbc2d7058d46d63a08d2ca367152472950f9a3621cfa6f7d0f91bdd46c620d914ca35f106c69340fda0c20bdc08d83fd01f943e60078011029a046487c51ab9a5a153411c91aaa35b08cc32885a2a35719448c351a9801e36b28d3c28122713cce14081af1e66375a6afc651021e130a358c6b11abd02060a68080a34b0d6410a8352a347111c2315145806a03548a251a183c2082a8cfc367073546761db919b9a7e16828ccc74b21d9465e2bf8f609f3f15fc20b8728837f00ac696854d045e07cc3a481bf0db23e7a7e3c2330ca23f1a799c2471e66373a8caceb31705464e3a08eb2a3231d2436c8068a31f281c5a841b18362151a7d2c49d1f4946362bf859ea317149c26e477d87ee02aa2b6c7770efa15b28c4c1af048e0aa40ec45d9850217628bec57f22f9419e00186f320cd461e3a3850d0b4546162fb855ea307153460d51818162008a8bfc2bb01b145f6018854d045e3b5a8bdc0bd058d39061198e40a2f315fc76b4f8f88aa12640848f8ea2ef00740e85175820e382a8b9c37506ce1b2a726c2331c993946218815f1ca204028b8ced1044d45be24c916e9f8f15fc7e3516f82121302858c0b1058d3fee20890b09a4f0e946934ded835e0bdc123821e89ef04f424d84f6940f093404cc2f7023e3fec5038ded01314536043914ca2db0bdc1aa516b8a9a08bc2ce51699efa0ffa8b3c369073145963318e64a2c704440c65161809201541f04d639ac6359c5a54f53839e3d4a785c0111e153a9e01f8ea71c5d457e28083d6a2bb34c4048416380a2058a8adc499021a130a8acc39106b109de0298276a2af09e40565155829a03f28a9c111172545465af811716b536360488d8d07693c5e2078f169ddf044c777514f882e3fd28a6c49b0e51452e14c80aaa26f080489b5149823a0534728867aa28f06bc7715145840a01da781c4ad1e053b8e1128ee30441450e0ec8fdd0b65444e2c59112a283007407c513f8b1616ca89ec3ef07fa16ca89dcd2f08aa131a89cc43102ae02b289bc2a903a544d62f685f30ac93bc63c48ef0a2670324163513186a203b41ac4f1d8b1608947578f1ca25f109c7b35073817a03620dfc031037d41a611e90728df3042437c4ea9810e3aa23d4c7af0f510e1635383848ea71054834431b88321d4a183c31b060d44160158e3c9b67020c6d9416d859e05b285fc52f217d379620c8de4920b08f44825103849e4412341c41322050d761ae8682a02f106480b50cf86be433a825c421209541861239060991314d4644500d88224032896c407012d3f7619b8fdc85e70d7c179428588660a126e4c4311b9142ce20890b29d5f162c75750438076410a81ec40d20793c9e2c98f26959f0b6c567512b8182364274bc60d1d2d44a645c888b0d4e22ea893c2b303a544961d583fe9a2b013c1ee8d14a1cf128c1d590e6a2471b847f9512187060a4288fc367050d447616b83a0a23717c431251198dca3fca88bc49509ed44562bf85be9a530eac21084051a51444e17b8ff701f113e628a84f8a223186c2af510f84ea3e5a86cc03521b1443621083dd1c0d442e29e8cfaa213127429484de9d233a8c7488ff2a20f0f6c74d4fd587be3f5277dc0431df53db61178f6c83ff128c09184e481a707fc03c80d300f507fe026804b1a1a07fc03f42f584820bd4138821ea20b162c17a8222a207098404a4d15806a3452880c137104d43fe21083d0a09300cc0278421209143f61289086a1f710a41ff50f981f60fd405450f79cea0f1a87ac4551d8d3b6676c86de9e7f010479f50f387fe37ee1d68dfaa143428436f4f4180823d0471e4e398242128c2038427202a025c00880151c7203fa12fc25f0b6543c6247881e8c1f183c3114e0f875211642648e0ea1df035c40550ed80863762875c0430db61d2c6ec50e98b160882873c4211b511dee205877aa1cb00dc1ed83c09f8310447e04ed181ee3b420dfc1bf076d438e20e809ea1c3110c23a4e958802012474a803707be403c0cc80789ec312547b050dd8af20bfa84fc423213d1a061af863305e21cc4340416da1ba05b450b4de3a02a109c6f14dd9882a37627f1c0c101b12abe13a8fe28b1f163c557472b8c3a368a38cc72b0e31437e5a1810d152d1cee30282a6870b0b4c2fe83090c5e0e1439d8652a1bb180c15250db8d760b8c31350d98406075286bc60b0c4543561ba86928d071a743168682a12b107c84a50d386ea3f42868c66709c5433e31986829d4b009c0208ea500c9433630882dd0c510ac616e86110561432e6cd8060a1931d0c3ac50c787560eb481950c58f92008a6f7c14d023237bc049801707d602a2861c60f132543060f58286a17f1a240ac850aa17b266c487807e8ef31bc43bc50bb86860e7a85cc113011d038e09d810501461ba473086f50116000c07150b7806a0aa410281d0a16b0a3c1688290994f329c1188afa937309344dc50b38256428a858c12101313ca60168f289fe3128c7f8466d8cda17e2373c6e70e7142ae24e84232155370e25181231b8542be1638e4905ea087a856c1390139) (ReplayFast.packedGroup 6 0x199c87b466d8cc219b28f5c241044147a61fa83eb1d0e374c27151e382262ef26a4cd470bee118a4e4cd49139128463268a10a3c311545de509996ca04445cc4e9188063fc429286db0e7e3a42657c41f1d9907f610081fd058d31161389098985b30b40888117188930b66168113195d474621f878ca367283c8bcc455177545662f19158a1ff013c1ee90fea2b302ec5e55125858a0af406c50b1800e3762856c1e503d20b1a84dc1131725422e17b908aa0eb03445b24e819d023b8a7ffd075224a0f827f8c4230a4a478a785c7b721b606aa773c64d1be1286623585190cfe2862753c64d098d395e20e8ecc9ca7149472b4da382261e923c4c6d91c790ace0bc81831d99052e337840f0b6502ee159814b017600bc85691f7172e044404886df0e860edc2a48640856708a40a580bb076247a468a8203006a165c32081af03a2186c2af8da3056617dc03f82bf05ba10fc23c87889a3721ac24488668177346c0a580bb2366190268dc0bb23e931d6218815f01510e1e138838705450ab61ee909a817708a40a58597076247bc10180350c8206bc17a90b703a20ab42af85f7075e14fc75f8e7d0046418405d4c1b822228f2596c1231fe11df6520831b1489052e5238c1b165a00bc0a5808d0dbe366c72985490efa00fc68d477d9b8a07bc3be4c1b829642b4017808d0dbe366c81d8b22965b00bc0a5808d0dbe366c366809d18363a9c5968e8f03b631d2753c6cd013a306c36f8d9b2075320e6cd9104829747dc856823d045200bc0a582731a0a320c0458af10dbe15246cd8ea6990709cc0828b971bda2d3a0a5caaf0512320c591814b1799320e0d78aaf215a08f4081810502262c8c5a78bbb179a2e5c6f682f70946320c17a826f01fe08048584c83883e08a4856810502061b3404e8289005e3b9c05c8c829dcf00bc6f682f70946099407f8e931e163b9c3744c838806107c2bf82290d9a00bc04183a51ffe1d043ab83b7076a124c2a484511d22074c64185250a6209945a68b550cfe47420a5c6cd005e052a856c09d16c53d9e0f781d29c5f199c0964cb181a2148c0828c85831635e4045477d847e09cc7468e2f0ef9320e08191eb1bda358a63fc69902d9297e33e8e470d421a8c457478988c61e3204ec5df14be02742f28cf2813b027463f84271a0a02b40298c83190a08043c44c85a3c20272641ca5f005e320c2bf85e5226e3b5a641c23b14be027463f8c850452320a642c5e51909297e04e84271ece177c52f809d084e31fc68280ad00a61e2410091e099073414028805300321e748ac8201215d31fe139809c94bf297c04e8427005e31fc85683b71dae1d1c3a4857d0a1a1b942d180910c8e192c324810304e6341405680190442089c1208ed123f232c263fc02f18d347c48bc4be18c8e472a52fc09d1d1e08f411d8229013a109c1d28c8318ea297c634857f04e60e4489c80ad054631fc0a681ef17c239b48d886d0a3fb192c8c65199a3323aca8cec54d233947863ce8db5872236d28acc79d072209cc15151378a9a321286cc24123f942b62a68c82a123186c6d143e987d241b669784c487ab013c1ea4e638bea19c2129c6130ce103f619b8224813b177c04e80fd0bca2c8c1298bce8c83080c8484253805e2f345cb841f0c9641a43208bba813b47dc129839101fa00bc0d782f5164647fc86c809d0206291c04886db1a1e094c1c88e631d4a218406681ef054610fc856409da3ee094c0d7802f01fa2c8c17a839123fe43645238dcb0db61b7c6878d9b013903f607e823d172d03f61c88b23045247dc0db85e5005e06bc55782f501fa0edc3a091ff20da33cc20f90d91ffe2a3286cc03504064782836d1f7164603f483691f704520e4459191ff005e03f41db87490db21cfc68787470a1a06bc17a8aaf013a436489b91ed179944de323864922b229fc15480350406475286cc5332402371c32391ed1a1a2a2a07ecaaf035e08a40db8549226e436407e8103240903f6114839123fe06bc17a8aaf036e480c07e9205979a107c017808b1cc23ffc523414b8172022a07ecbbb021a2d3c163814b01f9480e1c8853323b6036c6e35201872214cc0d3840306aa43dc1b785330806476c0d38d9d02e147fe0fe91fd84de0a8a8fdc8b103422222320c533080619028fcc5330806138a8fbd1ef23eb47c472951f38c96168a8f8c54d16e902760208e9d1b8a03340f781a3013a0a8a8f7c23b16e93b360208ecca3db15fc2cd4fff8da61ba47ff51eb835e356c10f83f1066e13928f4c23d04762db27e4c3e7097d1e1612082a28c8300bc04183a50afe167c6d7878502061d0c3208fc8a3cf11545d651e5847e08928f1c49d11fd461e2a691871a59398e6e58e631d39478685b91d4a3bf053c08d82f71c0947766e391db20e102e620f80410db61b7c6878d9b013e028405c8062a3b706ac05e81a6896b020c3a3873f0e92143439486e50b4212d404851d99e0604028ebc6eb0e9e37928e9c02f23a547566868ebea3a7115408b8d8ca0d3045c83451d1808215fc84a41f788aa283a04ec13904ca027205cc0b906c209a40fb5199a3321cfa8e7ce610e823a42856c265215a06a28e6c1131c8b192472251cb805e13742718451020636328e4c45516bd43de251812309c538ee02190f69c07089c7018e3a9eab100c2928f5480d7)) (q (ReplayFast.packedGroup 6 0x3ba66f28ee91a5913de20a84f693df0eac1d483e08ac717b42b149d793ae0c0c4f744fd89fa3da28c1c5f70be612ba2d0c7650f061682836d06d0f0d377e8c18c4c8ecf11543b384c687cf34b48ce874507ce377a8cec0312339451e20a920ea1e70eac8795137828204ec60650f388420ffa1e6cda500460f34065847aa06306ec5ba465d8bca18aa32cc65d0b4e19a48794657884614b40ab8163015a195c32c84789dbb009c76e90169d8304147604fd9a06202f2760cc570db640da701c0271d8135f624e86329aaf09340984be58c2a355a4e7c407213d272e11d918a926b162c8a34931803a0402496c447088a03fa32cc5f5094a496428546578a0e142425392588bd333c489b8cc6864f195c2f4865886470b64163432185962f947ec431186220c2c191832112690c46188892d064e273a188c313062224c2301c3230626272a17ec2fd1c050c563018d7d142d0c16182831d062a273a940c3a90aa23c5a91dc037247549ce209927280fb00dc1ed804f00f949d6537926583e62dd291fd1f1194947962009264a33f1a848cf514d881248fa1c3c241070d444e1d3914ca21f093c889438586b60e12103c41f040d3f962948fe48c67109493a462585c618921afc35f0c65416e201905a8ee300bc3b84f59835e4792707c591221d03160628f588f23106c3c844d389a6383a7bec3fd1ef9432e31e83fe8e0b046480a400983e6009c79487050dbe0024865506783aa3bdc0ec4e2b8276147c22a84991c56400c8338762a0171054805527f9c7e3eea93ec4511ef149ee30c84609fcb12747f252798a32126c27a428585060a1477852778a562e527cfc3a71f3d49d61d484011bb9490e2009242a4d310cc934527384a2162c04a83ff00263b441124e819d0216ca3aac57f0eaa3ce22b0c5f70ac149c62d68cfca3271ce48c986e8a4df0924843501d8afe4072909c4550226404428f9212a4db17dc2f784608e6b08ec2bf8734a4d710841ec8e06a4d336b42c882810032006c1ff80ad1da2373a933c99313193e2620f8f88a4cb0f7c220418983121bb2931c4d7208540a62d58f649aa70f3c02b8d52834b069481481a6a4c3109c8a4510f8482443a92fc6490ca22e7271bc2471c6d409608b9024a4bb04345a4525b9a8e18642fb845ca4af117c92b52598ba20dd43474d8b9b162e8292bd20101be23f44fb41f9859a07e292ac011002e01ea929c019002601ea63cc22d046a31e2928c47b11f1316662c8ba6a49f480454d524d86da0892925d1e1174d46862fb8cf6a33f1a6434f89ee852f0a5c16f919ea31700bc8c5809098b308ec11a8c58a14f2e9c56d822f15a1028685380a09fdb0a648d04c8399061baa2eac45f1119150e81a8055084e0f4c3d78fed1a0907ae2ea81eb0a85402e23585131d6a402c88b4f799dde044c7bc876d00023ee63728fb8a477441c1ed804f1f4e48c273bc1191ced425601b8e9b0782186491d502ba12a1bac33e874f20561412924c1371c0943ee25483ab21f5491e6878d24a48b04443cf524387be427a920c00f00b234e41e1523f87be416a05cc6db1a1e02e291ec58b2477164c2b040b98e7202e291cc12b214948de09290a49c9b15fc726505b8846416a91ac15f0a151e26759802b00821e243a44e1f9c3e48a2919c0330d0542e611a90b90dc61b842868d2f1d8a0f9c8e65231a20e3b24872522f8f5e403c27e9034a0530b8406d4f479e8e417a770c11f2145277609d8f9293ab023c37186e10a1a34bc2d0ceb10b411c3620e846b1dc240a2312c6c50c4907e6152870d03f12516311862b0bde0af42bb456d8a7615b2499c933046208b46324933990e08dc62c492f8ab63f52492c94513ba0c344ea4307924a0c1c499892d060a24ba499c315061624ca916c699111148ae52f88b29e130b1415e80da9dab030c0758ed49b27010478447358c9236da343c49d0d0e364c39a5229875210247e6522781560dcc054522596c6488e5dd8113154518ce31982f0a4430434045521f808204ec37c80031d99112e22580c5016d3a0e0908e82a1c70104871493780aa10b41e948bf8d1e142a2c2c66f0b0901c60928f8a80db01c4036802282fb03444054175917e05f40ba8936917f23c40bc88bea43b21d443c830f11111c463888e40a43734447f9521984ca087a7b7c4111edd39462548e509b5709846d5400d820a00327a7c6fd0315003637991b1001a3d3a90bc23d23f9150e2a18576a42b090484552139a62131a908c10517e9037617080dca407057c057518ba4061b7a7d6c4a902be3eb2789c49d23151dd6139824105ee087a3a8c58b1e2513d620b846b21da19fc3a8877509e9391624c81091c89483e1d384951f233e44876520d82723aea780c0291e0147b632491ec8133095c04c520b85ee04da845c4a30246422a904c4950ea53c7e30b82b69e03076c11d8f009d2b3c7c0a54e299d2a38a2903c10b204b00b481252058b62138a754cea90ec538a601b83df1c5142c62fa86728ee708f411d8c648ee300b45b744f788d604f427b849b020e1dc43b986f50e9e42c407241638862058a122c2730489480e3a183b8a403115454f51e9a26204ba3c2c2730f093a1e8f48e870bea17b423146758be219d28ffc67f116547de0828b50a3eb35941a851538226454a2dec7950b7902f605e816aa3df) (ReplayFast.packedGroup 6 0xbdc1278ff89c173d0c70544f78a3613da7a9c47721f611e228ac4950a2a415a1b4cf5306d2044408a8a9e9a6b337c65d8f6d19c1028611a80a104ce000469a509b9f923b12838c2e525a91ab631a860b0d5a19ca7ebc1af048e42da7a9d15115253d2e306855e9ab33564245848f137d2bb6102803500fe494c16d81d086d30da484d92df15d90da68a88abe8097012c8c04367895210c491a432786d20d9c05642a5864e1b3c15247b1a4da3b2239dc4db0a8901b617280bf00da036a14ec2df053a0e6a38ec7b10e3a1cea1ccc2d7067e0e62312c60d0c491e4e24e84e2839f432c7eb41c79e9602ba037c3bb159e1e4c0e381cf088e02fc7a9806f20e1459e0b39166a5bf045454c52dd805a08dc0464e2d9eea38b2753c5211d4d467665e919d18dd24861878920a5b700dc5f650dd87ea0fbc2204dcf8b22373c8f58cff21b94b6622a9056a5af12bc31952d583c22b52969c43f07854346017905e9d2b097474a45358a6a4342968c6950d953e9e20490e508b2116c883804f07b600dc2508fa70bf14b3e69b860f205d002e687857f0e52002c69241ed8af635a40f68d04a59709941238dd4a2d3116450fce6522d11e1606d82e50f09287633786670bcd0026116800893e3287450f86a713e1383673284591c1a3f9a95bc24d0129117630a845c9e5b12543248f2ca4bf06cc13e90e8a28707cc01486e6a09f162c83091429ba718dc6e942c185820aec10745018a02413a8bdc11b221d44fe20083be9fbb0ce489f4295801e0a540554a13a4be284a71bc40107b2150a6adc235256d33e61178b7c95e3162c20983fe929f0e8c81e494b83c24b2c1074437846a10dc5b2471b8b2a0be471b44378e3608b421b8b750ab630d24a3c423094a0ffa21bc58b0e3608c48bd843720c230aa21bcb5b0a922bc475785530ab20be408184051ac619bc7328dfb1b5210dc2714829887e22ba38dc71b22f51c8624c851d1dd91c6e1148231259e2d6c2c580890512356c0d78eaf20f2358c0978fdd03a607640f0803525a20cc47ef8721041e0b2438d47a18f42253c35189468f431a84355894a8e3720d44168837105220ec67c86a10e361e842ff52d183c20d6416f820e9fbb08a41188b5b20f23abc2c58fdd080a16ca967c58b02962d6a8a1c58b08163abc0d7855b007a450a2e1c41d04ce19fc2e152cda44e05aa940c45925013c668768f191d8d4b2e15d82868ae701642b983d2a593094487452c588664b12963c44508c11b9e02086e681b302fc06c52c589ae133c26d86d4a58708ec6e544d388b6134a918c4011faa14f49184e719a4239c2122c24504e60064682522f805e043424c9002a2f708b45ab4543a45e150a839c19720e53b3e1b98ece95ab0dcc8bd46118c0a0c6415242b58c220b7415a40cb81962b524dbc443136d3e7619e8f9c84bf3cac208855b0ef63ecc26d825ea58304ac7c544f58a3213d23afc57f083e1d7a95fc54d11391d9e3288766a57b08ec80c52bba2b22e9a3d6c7ad1b9525562d68954a573145c88b52b78afe16743c0878b1a1e1b946928001011934266e58d091e71491e203825a8143099c20f80a08f57011c92343158f561952167c2cf06294ad61ec8cfca56716742a48fd4a4c741148f283df24c521ee0928d4a90ef21dc181887aa56322bc45886991165088e91e8222a55f0f7c06f52ad86ce0a6c1d052ab8b761a02908d21115e94aa61b58690a54f0fec54d4ae995d2192457243fb9742044c5ae41e987f606cc0f4821e98f331e4586822f15a50fee0d983fb0449359e251849f016d35866b092a71ace2ada953d2a71ac148469088c30a54f04240868ac6914712e445148ab97820434554484789121f32421c83910761a6441b48418d4a1a6c4a744ef84662bba25dc4a309b912e608184bb097113b642184ed108e13ac42044ed89da13bc45552a586d205aa951c36703d246da4a8c69f12a125264a389490d32252a950c8fd15f1210e45988a709e6210a94fc23f1bed32a61ea83d10856079a5f7cbef19522e625f7c64d0c9632f25edcbdb18562fbc0848cac97b74a7c5ed810f18854a7e08a8107180946fe09b91bf025912f605d8b9887cf045411c865107cd12ee25e84bb1135275611e865113a94a7633f8a1ea047014c811529b88fa1f1a451c4b9106612dc41844b99072228c25c88b08aeb17742ba4ca7994e08cc11a8aeaa5334a64118823d19354a66570823316291eae3d5835ea52f43d478c8dd8a52b18e41eb4f4f8c92461a47fc8ff0da1315e09d8c571e9d49fe013927ea527050428b84950e19175e1fe850f0b9e175c1ba852b0d1d3ee67dc876ca2b71474324915aa52319246f84d8f80aa10846c78fe0a03702146878729013e124c80d4e578282395a7c2cff10da11ea6292849d02ae44e485587a91fbe3d52748c49d1d213c8e25190f29c3b00bc0898f84942f00ac7918dca8c3f3eec0898e1c8c3700cc04a460182823e222ffc8370c0220d42ff861e8c0320dc3008a171051180630d88370c3e17f43008839106216ac4178d4987763522947c43f10654a3631e868c939715344e5528b83c20a1a8dec03d035e3a3411f91bd07e2164c944cead136217e430e81d8a50f1a241b9850a95671ebc55980a8a50b162c111406180520182941c6451dc5483e5ba8c9303e629fa8cec54d1975)))) (q (q (q (ReplayFast.packedGroup 6 0x1afe08b8e6e8d77126459f46a59d963a6a0a2c145083a043479d417b886e36820bac17502fe05ec0bb88c08d23186471a4653a1fe42347ea86b12216355403e4611849a34ea2b8ce8b1a590d865c1845516fd0b4634e86a1116d000e02384190df2000c79e42cd802a393c865869084db1024218905683f7051428c870c83e3127485841ad820a06b20eecfd50f621ac20e0c0150806108c29283ff1c2a1f7a0d6cef913b9050e0a181050f69050e6108b3e827f04fc1208a6b028632841278241193e15fc1268ae3048e2dd40168229011a1b8c28686cd256632320a1c24d04822b8c1238b75027e29ac1278c9f035a2cbc0a186db1d0906b61408de8828709341208ae3027e29ac1278c9f048e2dd40a18c91009e10ac1e883db0ca5050e68785b5049a0904571824716ea00b409f8a6b045202346898f930dc609940ee83610e0e09b4387870b03f60b441668142828f0bdc08d9141044d050e2c8824f048208a40a182270c220cb443a4143835a07042a48fd50fa904fe1268247048208a49328ae316ea07c40fa86a50b6a1aec5978dcb0db6343c2b88c911a263e4c20c836104da1c3c3938147028604fc64c8be923be30922b8c24d0482091c9328ae3049e327c1148dcb0dbe1d0c35284250ae22dd235dc6a5084a0934120824724ca2b8c1278c9f16ea009c114808d0dbe1d0c35d8c910ae315c46968c8c8d770934120824724ca2b8c1278c9f0d4a2dd435d8229049a0904123926515c6009c04686db0e960a0489c90ed0c5d1aee7808c248d4b09041239265049e093457186a5192208a49328ca1082e010c1d38c9f0afe2dd401380831e02309404686db0e963e7c87684931932108c296901b0a0e055c59746a5848e49941278241193e09345718b75079e194e3668c8c879f108420083d907a249041e7457188020f641e883cf001e15c48268ec9078518d620187e50846415a317d26519311846113833304410eae18c83aa846708cc6324575847233e21fcc113216d0ebe38e8654875b2d445cc810f17790eae30286110d9e194a1d4c11f1b55075e6688ce919ce326459c8b13046a0086133802f1e41007e7ca8d3f22d500563e1843f002a2f3c0eb86b70c5d005600a80210f82007c3e4402183ae182c01041f9869a3602010c0210f9107361198b64804300543e081d70d462b6c3e8401f8d561f3200ac1d70d7e075c00a861515b607e43e8401b8d7e316200ac7c50042005400d801f039a40cc86281d70c6a0ebc1d685f90c161ef20e6c7d1039a07e60fc90330f9107e65e781d70d3e436c3e641cd83ae008400a801b003e1b0435d81cc83af1f3c35281d7002a006c1fc807700ba431c1d585750d861b141d490cd132617ec3e3929b0fba1ff43f087e903be06ec0fc47c783ae005400d83f900ee15d486187c483f30c640fc45758f8e1f321d5c6a50f960ebc1d585748f8f1f5c0eb83f90042007c00a801b218a01dc86384830f8d1f5e0eb801500360fe421f807a8fab3234396c54d193d0fe64f787c287db00bc7af43a98c1a005400d899300ed0bc61ad872d05e1075e3e783ab075a075c1f6843f0a6214ac23a81d70d861f341d487ef08fe117c3f643f3857e0b1410743ed83ae0fb41fc8dfb07e50fe61fc8d510fb21f5c72987d48fb31f6472984850fed1f663fc848b0fe90fe61fc87ff0ff2123c3fd43f98fb21f6c24187d687e70fe41d683f3075611d4064c4790192142a1f6c3ed07e6362c22047ff890e12143ff4e53890211f43ec4e2b86da3aba6fdc6b30c5f008400a801b003e37ea178c62f06b60c241784dfb8f7a43126c5c07513dd1c7e1fe871e9a67162c7a14535825214d2654c11325bd0a9e30482a6928f0eb44a34803809e32a2301c31d0c05200601783b68fe7097482747f1882248e23f5c2e120e51f9e21390008fcb100c72946b187be4b6a280c4490a0115ce215857286d70dac35841d78c8e075a3f1c0131a3902e601380b88fbf0fc47be47d3821238aa343d2711a75149e29386868d4b1f3c0ebcbcf03ae40cc01080150036007c3e686a52189075e74c81d70fbe1f4c0eb87e48fbf2f3c0eb87ea8fa71fa44cd87d30c1e122c3f346a789ba04d21b2c36505ae0cac1cd439d85ae0d94195839c83af2f3c1bc81d70fe2075c5e7843f1001075e3f986a71ae2243c3f18803004200543ef81d720611a9e3538bcf0d5240cc4878d8b0ffa1fce69987f29b1715243ee8021002a35c40eb90310fc11fce74b87f29a6716b469946a7979e1a9c3e6463b971e2d1c0858a9a866f185c31d83370ce534ce1d783a91e951fae3f586a50fd21f9621f87e4990f18542314341868234ca62cc2a1073d2bae62c90a6900b362c54d480195d62014355880081fb0d2c07e4c279bf6321c1c18c269bf70df41bf8c1e95d71a9c35487fe95b718d46fd461185961842499c93315d62b6c1158ad08fe70ebc1d48021002a3fbc30685648fe31f943f886a70fe543ee8ae84c2a16f050479d5033887e1f0a3dec3ad07561f3424784830f7a40cc3e34d95804e36526cbc61d056d211e09290148abf184c2af41cd908e43120e2c1c5039a008a3b0c2bf1b2d12463b08490a16300dc1f784a51d3649ec1e0509587e2425282bc49d0752116c22c8e2c9b9f17c4858427584ea373a498c58b05ee093c49882249ff3046c0a6910e9e87) (ReplayFast.packedGroup 6 0xac615b82b1055e0b5c2f692d09e233fdc78840459996417c36d8d0f0dc61e5438a804519953bb611a8905011934466888f889dbf1af484e4e7da3e22272482c6e3120a1b6a389c2310e26023a723c99b1ae2243c69b902c88bb117430a8e629c6b129423c4ccd8f8e32ea425ce2b21810e261c68389058d01160228ccc87a30f44849884a9bbf1eac39f4da9874a11541f4475f8ca20e9c24c87e10e521d343b1875e9b1b046c0d34c01893212546004d839c6a2e82568c02b1e8100060009296920b1c543ca8d0f00891da6117823515a11bd681f86db12091bc620e849b020e1bd48ba401f8afe007a20ac4151f2112fe22a8f950ed212fa302c6f11b3113c6278800a87f3107401383f8875f18141d744f1840e13c47c44d59857a0a1a6a4cf69156534c69328a2c9a47013c22384431006008a1f5c3eb21c91afe08b86be99f3103401b904324da1a9235fd07b0d7d15862f885608ef3034436e431d863a04da25fc4950a26194425f43638ef2445a15cc4591c25077e1d18690808b08d42bf8267083e356c0508d25040e36647c490b50b7e077c2b7804506c60ae262bc23503ed1d7e67c8f7309891bc6378875e97df00b47764a1b94362a9a5aac49916992cc6946868d0c7e0ffa594c2310e263682593d2dd1a6236a24d9cd591365286e5df810d16a52816715928a93b327645d6428588660a12501cefd1e2d08ce1448232838312740e041438112050a500c10518ad0bf62fa82fc8fe734dc4a6470b87fa1c2a3edc5950fb5006e1a2801a8aa71fcc76f40b3894a02ca0d8c553036127c601e92888017021400549ed8812415a152c6050549279e69182fe93cb1a5c5f7475f810a1d7a4efd231211909de1628276844737dc11145d79bbe30d21fbc3f70bad195e823865693b718646a44471833e01fa0b8c0c702e102ce059847093b3497454e49d794022794350889693a700d403d8aed1cf927460858b48939b0b5c0e949bd912e26f48cf89e69247248c44a49bd940a280c34c8a00936726f4473495192a22cc4619813b17ed25466c18b29027a2c9a4a6cd71121e074a45cc02b005e28821c2c38510b11aae7238a5f24561aac45c48ab9a6e0b4243cc8ab16a90c76830812e86270c4c18e8878910f00448bb41a38736068a42dc82d106e1a8441d4385870a216a425c44b00450e16425838510990b4689482d1245a221a4a4c377059924a60178d8c908325244208951129921de18888769247224c34c8896924327c48cf8a1b0d3a27b243bcb9d10e7297c89446038c06275c4ef46038c060c6418789d88c07273418489d08623487443b8309063221ca185c311125224844914305860a26cc30189d30616276a182c379060a26ca7bac35706aa0b5c6b2494f929e39a481e4f63822a28da7afd26518493b0e1bb8fd09d173acc7458ec29e9741040474f21845a471c03543f980820fe25ebd2cd01511bf63708d2f0e061b6c3ad8113028210747908eee8deb1bfc37e86f51a1e2f5a5efc13b02822f7a706c45b1c193d0e1bd91629e673d7488b4f219eba4ae278bcb6b04622db26aac2651aa93bf611b822d16f91f6e12787da83f7126c0fd4d838282360a773c0471dcd1e6e065847a82b305643cd4ef9870614840c64d33823634ca773d1d71df93b860168f3c9db704e420a846b0a26445a2e9c5d30e160ffa767d135230612bc2f885649d970e0c4264ec9a4ea2df2226c44d016d3a9e00b80f89d37117c92788309d2f49944c64e81a312392483e4e6f847a08d45be4e6b821a28d272ec111172d394e1018db49c9f41e46514e4b82222e6a71ac117171d38b6062878c9c2306bc0634d5f8b22357a6fdc4871125357e2198f3299f312646af477b88b21dea2c3c58919f106c62c381b09bd3162c1278f969bbb12841ff42f186120bc26e9cedb229d36ae4dc8ae09b53045c77347f98ff206aa2bac0b5020108ce2ba82329b171f546ce4d5585da4a12695c2bb055d348e19e8fdc9a2709442c587e31d0108ae117822b173133e625383fe98cb0e7c1bf887c98b310c49014c218b22418259ccdb90e56385a597c1151cd52bc651a8ee114792b6e21987c493df128c4f74a1f89461ed20a5c58b049e052a4f7c1231a65277625187c4937312743e248c1882221d62c887c08a8f151c732437f8fd22e341bf8b7c8fff127421883fe8ffb0c6c58947fb84820bdc84247f985ae0aba3fbc0c502011fd65ee8a0718c91fbe21787c50f7a34aa388cd9904ce1c423f6c1151d4d1fa61bd8e5c8fc3021c7d547dd885e1ef23edc2f90449071631b84ae802b00540e2404b802a012a037c01500dd1f6600a8e2c8faf005450f41cf802a073a036c01500d91f5600a8dd2818f005406347d1802a3b3a3e7c0152159032e00a80ca81b3005406c47cd802a2bc205fc015017d0f3600a83cc8f97005493947c9802a3c5a3e3c0151ec51f1600a8ddc8f8700546914637802a18da3e0c0151f99079600a81e48f7b00547ba47b5802a36a22e3c0150b8d072e00a81ca87ff00541ff4023802a008a38ec10d167d1c3e24f84a120ee44f2386c0ad00a20ddc0b5470ba5060892383c03b1371186e00a84110c3610c424e8e4b1c211aee08f86ba89a70054744840908660f0c1e08555258a134c8b446f9849a49a2367c2810fc64b22361c49f08b2113a360c49d1f79)) (q (ReplayFast.packedGroup 6 0x42541b9854123d51c26258825916c61c244ded15917491c2688685330b6a0f7c7ea86b1229a1c242f290bd21c2136c47c85e3033a158c34689bd179d2cce01b83df01a51c2629983df1faa43742f291f90e1217cc81447c784b20624551436b81a210442da8b7f15a22e1465784230a4a1e4c09c8ddb06d605d2343c029008207cc78742a185422f7c40442a181a228e212fc13b107d06266f582a0820f0dec09d810703123e220b3c1730b6a49bc83581670d0e099c3e387390dde1c5459990b31956097c7208cd4966742cc12f8bcb0e222e5a3e3d0b314de29dc12f871115111a1e8358b8685432c8c5ee82a116662dd459d8a6b191a1a1c0208ad1220a108464c86d30f8e1d046968c9e966700cc68e803317ba0a842da9045210630540958b7516662f2c6a98cb71ada300a6a9d17d0e223292599cc8d193e2ccc5be42a182e616d4150816716ea1a1c59dcb3b148d1a1e5358c9101a200a47cd8e9d1f0a3262150c6871f220a848224bdd8bc62c8c7b78ebd201a05cc06b841f17ba037c1218bcb148e034440f880d047248fa5eec17301ae2f7268cc0df1472034440f8b7723e22dba5eec0df048634648968025024228e4068881f1d9a04ec5ee91f116ed320e0208c8287a710841e98d53001e41322bbc1392155015e21083d91cb600f41e7904d0aaa110c23b82c50aee015a1dec3d91cb600f41e7904d0aaa0ef2641cc830e711f6686689071be502ce2928423093a00f47448403047e06bc3ec89ed0c6a02cc4d78f551ce609c413781fd00b637cc01190cd1e6e38b2739c42308061ef494f833d0bca39ca7b6c53123dd3d060d78df322220752786c3df00fe494c06c8fd707d5030611f80c09c57148c42a45718ae244123fbc3710fed35b609d8d6c99f714943c94cf9a34233ea60ac42121fe42341ee909320b60f3259dc0410e72034401481f31e192cce11c854d1a5a1d1c2868f388d0b14943f287d50f25196e0e691fc8a7b475c6cc44d78afe099c023902b1b3109665dd825916c5059e2108403256a00ec1e783d9209a18648498459019611dc29284290b4a48f429f85e721663ab43ef86850cb60484855816722ce18a436542a18d62135c7a040c19c2a3c4203ed08d08064394883910b0a7a030403e42599546049c6fe8e791f4208a46e680251a9a2dd412c82a118d20944544914316750a86599914314e1096612c8d4d054232347158cf884b335341448259054230527a0c6b1229a0f7c8708891111e121424188172186224a214c429093a0ffa78dd2430ca50f4620384210066013c1ee8e7707a13a1e0199087053e0ab26cfd2b5079e00ec82681dfa4da077a6c5c3dd1a2a178c92b42a1884244346a68dcd1f4200e41508251045200945bf8c6917110a8629981271f42100c80682590bca3a0c15081ab034e476c06d8d9f1b163f92343c3df0d0d38ae6a68e8680df00d46ae81af049638ac50282871be6274c0ea82bd1e363afc03785849d0f103c73c8fa1024e14cc1f090dd240937e624e84230f6933e65c383b1201a41ac60a8c2b16ea3134018823918d1305673c83e1182932561ef8cf8982b381c0938d4d0a6640342f28e8682a714942018423093a42ac28281531b2211e47b68dcf1ea92b4e24e85250846100c3de863513da0ffc38f81291eaa373c23c82c302a6073c85543d587aa2e02401c335140a07422e9cb7d192a2e321d9cd2d076611545694249a166104412481af1bf216447fd85d28e632e5c5038b4e89ef07341178c1484ab104412a43eb840600d4320823f212237ca15bc239056d0f6e39890ce87ab2e1427b8b4281830f6c01b880307aa3f8c06082bd0aee0faa1eacf4107a9200e8498fa310053e46204923a9e8334e415e80d8877b0ef47a086909aaf477c73544f19a1e13c23bbcd3b1aae352a327c64f0eed3df625483fe9ee7092c2c5840f029616cc33491269e5f35846acc12f100d344e0688b669a23356478d4b2986f62ca23abd03702763442318c24f0296497c69c40598b16006402c82251e5e43a22c1c4131a25153e7578d5d0f6a0db478341c783c2071a29dc5830eae17042df86310a76153a513c1290722477213ac8fb04e912f625e8a269b3b192c360495b8c96256a360c239230d14a68ac8a2c8a4f09e47f4442f8822049c6ce8fe5085e1f5429384110f82163421581271fca14a46ce87df0faa11bc3604f6d825244227b1c66d06a93d365578ad29e232f648888df2892343b423584909c17053475d4de981a22a4a636c23b047a31b208acdc3165a09c4061816e821f04540878b3e944b03445ac494b849e34ca335c03d1aba156c12581af12960752321caaf14490d3e7b18a3c8237046c1c8824105ee19ac1a786170c8534ce17b858b1a6645ec11283f50a0200647a646438ce2165478841b58c8606d26dec4430e3d24c613291bc8d7f00f42ad8d5d05322f62335c11b22d9159e20686370e76159c81e4645847a1afa0dac64507fd06ce127858b1bd20bdc112801d036606d4143911f05760dcc49891d907de19ac8fa85b29adb3db46b68f88908b47c406f8844966b3934133878b0e2e39024dbc1150a2e05047058600808b011459a43eb87b6013c6de83d5136e0faa7a0c4290f793256325864d192912d625a8f948edb115428e84c722321db278bc231046a2e6215bc54d23e5) (ReplayFast.packedGroup 6 0x2e920d4c173013606a46f58173013606a44e78033248639e422f808904b216dc22a8d1d255e39f45e545b782e6026c0d48033202a040c92188470e0a14b4825808904b216bc68e8ba68b5f107c042857f194a32dc5fc80470ebd15ae8f88a12882b108c34241b3a0f206ca1d3c3a7082914ee01687348a5341d452444e7806a391a1e9c3d907a5092601c824889a7092c49a4277857a09da227c4ab089d12ce365887684df00f4269400b883e002a0fac5af0cb102e65d281b7083e14b48ac8a6b1926100c24e91cf01721b4c37484e683532a8c02d80e703520a2413385b5174a09bc0fa84b108aa117c25944b99bbe3ad2259c3a50a5a107c04285b510e2226c8e0889f1d461e7c39f84b909663f7c39485b7114907d62da828903ea09be211852d006a09ba0fac52909ae108c29685b5176617840fa8df923ce27643cf45299d222eea26bc02f1dd912d61d386050926135a1e0d159170d09be027826e8353016c07384230a5a00d42da81a9009e0f020d4c5b503522e1a239c3a50e521cfc759852887833454137c3dd21fe42341569145213e43742398d01080a42fc2f341a98406178c211852d006a08fc0d786411e2217942f9853f03ea06a4771405b81ce2a8c02d826e855339bc6e5426f8b6a09bc29d82a9170e16d402b83c1004e3bb45e543c1948214f454142a99faa15240e18b86853314dc2f3426f8b6a490c3358a47083e2e1c13382018f5a07a611a8bca8387356c5e540db9fe22e02069c8b521e222b202dcaa300b6039a05fc6370ce1016e0d7823f01b6100401e85b500b6015c3cd80d3038626bc1e087d903d202fc8e841c3807a06bc2da823f0d7e12c420083a324da27c42f881c30fb20eec2f2868d0ce2248c5e741c3807a06bc11f8e5b05322f6202dc1af047e1afc06d84b1080200f42da852d0846490c84f850b0f7a179425a805b0fe60e4417a868f038626bc391820110f22a3475281ef1be615ac6da82a9018a032c3e742018a3a24820e1d09f035e08fc4ed8bd904de076205fc201038602fa1f5c0470082290206dc0d3007a16d411f81af0b72015c3cd80db1cb62fb43ec85c304020faa2e1c1af047e37cc2e182a907d702fc1f545c38e560fae47c85331775036e2da823f007a015c0d7879b07d61f641dd81e90402036a0f4c56b03d10fae0d7823f080200f45ec89af0533076477b829907d516e635f84010b6a427c2f283d915a62eea2b5c1af047e37cc15480db887e1e3405fc0bf01b507a611f8df32122474202dcee3026a1c7c06280cb0046069402d8aab03d10fae0d782f507224a7c6f6833502e20e1e21f81a684df3bdc38d861d0a5a289c2f2829908c236f474640d3807a0f7c101807f07d60e1c06941a99ca63f5c1c88203035e43643e8820304de09c48ea8d0d01a60e5421f81a88a7724bc335450b807a0f641e7904d1cb611bc2ae846083eb053c25481f4896b053c2548c45117d125e1d2841f010a15fc29d43c980ca2a4a11bc43703ed047622a83c881cf2d8c032c11d00ca039c24b823687930e94016857f0476153425a4237883e02142da8b870a162a8c2b583c9046e08b437387252286125428984551a4e406454481171cd6252c53742378b6a08dc52c802f08aa1e9452a8a0f022e39ac1148d3314ad0f261e4914314fd142e5c38aa30a162dd411681f71749142e65d8b71045a3ca40108cdb19921b8c482908d0f2a337c2b485e10b86338a24bc0e7023a125c2858aa314c216e2392c22d04ce107c3d68a708a172a8c211852d0b6a2dd41168ba51b420084371850d03ee34d46648405200d039e551841f092e099c28585b9045a039a373c22d04ce107c327c7ad150516e611b8a388ad7099c20f8b75045a3ca43d686db0f5629da285c5b51e362dd479486db1a1e36645d8449780ca2e1a236c5e117190f2662e8a5b046f009c373421194ce3bb45404065954626f4551811d17760f2420085b500ca0f641e785e5213e084444b8bc30cfe2f3a073c7ad148d01962f2806517622f3c5238237178501965ba8bb1005a291c0738065169e477c5cb43c98bc6077211bc49509e907d680487f70a15039e1d3841f010a126408692211dba1b6c68787290b723a4a032c02d204a1b6c02386e11a5e1b7c6cd874b1a1e08dc08b841f1d26453c1e480651cea018c134826b08d211b4242856b03ea40642638725092e193a052cd0f0de602946aa80e68a7743247ca44578a3a48ba229c45308ae14ea5eecc4d1dda309259dcc9919223b9c5f44577804e3b32278d05f0dc61b6c3ca8d0f083e081c2788f890cfa15dc52242fb84761b7208ec11d05f62dd45c38a61a286291a373d2650dcd295652a8eed14c10bee2f182fa8e1319fc41242fb823a2dd4258825916c6291c5e580bb25862e9436d926b0e962ec48768ff11785047625882590e122dd408e8b63221a2e1c1168bb100422e92110ceed1985047625882590e122dd45b185b50a660f7c86e811d02522cea08ecefd0d6244348a690e11faa14cc01b811d0b5a178496789fa823b14cc1ef84090b6a3f5468190dd006e098c35285630a823b8c11282211e62047483f82fb00fe495406a87ce967728748fc4b33823a128c299840323f23f0c30a84630bca373a384c709166612c44de82589667178c5b181290722102401b853307be3f5459981a70d4a))) (q (q (ReplayFast.packedGroup 6 0x13e2da80b902e6026c12c808900ca178c037809f006a013c0a4406f813e336c29981d7017205cc04d8259011201942da806e83af178c05c411b8b6a026c05c817304b2022402d8065013e046c2f18cbb0a6606c6202858b04963abc6ae81af1e620db4425828703620b1415e8f091ee615643148e6521e63ffc928411b817205cc04d82590112019404f811b0bc616d40eb804f84ba013c01a858b03663abc6ae81af1e6217ac1b6879b02e213b421f89d283af16d404d80b902e6096404480650bc606a601a81498b16092c7578d5d035e3cc41b68d10823705cc04d8259011206a205cc1d7029202e404d81730236022412c82ad1492464c5c442ad813605cc08d808904b20ab4289849503ae052405c8455080e2a240159003020639fa156c4b503af02e404d81730236022412c8455074a107c042857f03ae12547bd8497020637f45ba41d7823637ac0a480b9013605cc08d808904b2115404f81d72326007c52e42218762037c25882d483af027c5c280b9013e046c04d81730112096420381d7023239fa0ebc45516e62d5424b41498172026c0b9811b01120964203809f0b6a00cc8228e77108e040c0a48bc507a2069687a87630e9637945d94149a08a040c22a83a5083e02142bf8f7b172a2d540a4411b8172046c0eb8221034a464c52441a5823606945c44221817205cc04d8065036e046c0eb82590442033c5244221a2b22e22027c035009d075e0d2811b02e6026c032809f0b6a12d45c4853d006a013c5d941a5823602e48ac8aa4823702e41d2809f010a15fc08d81a504420ab401781d71ec21b6c39f905f1d6628ea156c0b902360694110857f074a027c04282ad1ec21cfc7598a2c855b28ac8c98ae0844302e404d817304b200bc20f8b8704ce08d43d684f114fd075e20f8b8504ce08d432741a5813605cc05c809d04b2046c2bf809f083e021423984951625046e05c81730136019404f80350236075c2bf83a5083e02142da804f034a12543ac874f1bca2c0c26b8c9083af046c05c809b02e6096426b8b86834b026c2da81d6823702e42bf8173013601941d2809f083e021468a809d04b22c4c24a87590e9e379458140b997962e9405c8d3b0452352c081803b0e0a21ec04d81730112096425882ad0b6a367c08d8221034a42a41aecdeb24c906960d28b7c84430884535411b9d7a02e60b9809b00b62e9c0b9809b00b60ab408d80b915f1046e1ae84b102e6026c02d82ad013e15ac2c385e5198229c40208027028a046c5a345878ad60d740b9809b00b6027c2c384950a26191465245878afe36cc5ca456b82e6026c02d8af886bb0ab40b9809b00b609641ae80b9947e02e45bf435d813605cc12c805b055a0d7465d8391083e14cc0948dc7034e033409c857714e10d761ae809b02e6016c04d817304b215ac37a8b8e8ad72d1c5998ba0896b027c5e242ad855a16dc5d38e7908a737ac0ee42ad813605cc2db808904b2421c82281030066211c2038e771cf216d41e8908f0b5e15fc1148103013e16d47ea86b107be07742a4855d039211441d18dff08e218a433c807f033a179c2ce86cb0f021e1c33e875d1a5e081c7638c98809f0f7402790ff211a0ab467c807886bb05cc04d81a980b6027c6604149883e02142bf86511b5103f62a68f950472466a04fc1a9013e03f420984230292161c03882698b1609443f18ee281fb026c0b9809f011209640d480fd08aa052413491931492007c1ae924714710d7651a83a5083e021424c8fc7147909a604f81a90292101c07e809b02e6022412c8269246e0e945248eb30e7e2d442038423083e021424c8729171215f41218d210f7a3b8a134c09f080e03f41349247024a211c04b8025045231a2134c57f013e03f41d8809b02e6022412c84b108be06a40a48455074a107c04282691d661cfc394849916860ec4258906b0bca037c16ac6770ad509a651a8499092e28ec8358a3881fb03f45e5809f0352026c0b9808904b209a451f873922861ba45b78783248e39345c7426b9c9a19448364269813e273c296842307b212d45d8422194de021472687810402126452842019f3e29020a7c2670afe081c2cf90b505223f6c39b835c81fb027c0d480fd080e052491b809b02e6022412c814f16fa2dfc25885b51b3e352c0818b89034b010420f80850afe2e043af8be8829f3af45d241498a5a053c254811920fe069207ec09f035229ac75e8a70819f00bc1d28267083e021439c86e90dde1d043ca83b708a63a8a04fc0cf080a027c0b9809b0512108c07385b5029209742c581af0f7a251c79883ff20ee074c07e913c8293162c3de8f7d09a5033e04f80cf0292464c55181a903ee3c5c6ab87a482932a8c04f8267083e080404f8aa3019e00bc14481a90422100c24e8aa3019e00bc04f852d084606a41ff857d0292417c544414984ce107c37186db0f2a343c05181391bb619f42e040cf82e6026c551809f04ce016c0d4841f019e29c439c80270f5a1ba41188e61194a48848ef8bf8819f033c0b9809b0846016c66640cf82e6026c551809f00b606a451f80b9804e088204fc173154606a42db91590172115401784e9083e3a8c39f87491a1e1b9436c8a6b00823a4c04f80631b8a4884134826b05aa033c0a487270df502e604d81731546016c0d480b901cd16de0b9809b00b6) (ReplayFast.packedGroup 6 0x47402d8b7e823b026c06d81db02ce04745dd873901a21bb4381841f243e2cbc398411d8136059c08e41db81a201bc060811d0d0e2dd208ec0d100ba016c0278c930a3e0b5206dc06f1545030604d84b10f8d01be1c3806f00b6009c20f80d11e6a395c6ca8ecd0da61b441338139027639840608c8b17c637e46e182a9174d030620f8d9504ce016c06083d901b63262060c05b20b63262037c05b009e107c060811d00de307a08ec0890136039c02e805b0b6a19ac013805b009e2f72060c05b083e034493f8d9504ce2e0a059c383019d01be1338065886e1eb202dc06500b6291a032c38701a201bc013841f00ca3b3409d9159168e0304037838701a2107c6ca82651aba45640138f350da639841018065242a2e9c6e5823d171d01962da809b009e0194060805b0d7e090c059838701a201bc20f811d226e15da08ec5b50182019412181af007a026c027805b0d7e02cc3cd838701a201bc20f86c312623652032c11d009e01bc0448d61083e0e1c0138041018216d40458f3b0dbe04ec6cd81db00ca300a08ec0c10d7e0e1c037841f023a49fc66f411d81a249fc6ca86dd04ca08f46f68cac819f034428f861e818304740378271047e033c0609159070e03440378027009e107c04d8ecd027625446fc8bfa819f08fc1c3811d01a201bc20f8337058a033c90a4337a2b201ba162c2c5047e09c41c3811d00de329466181111bf23dc466042c584e20b1219ac08902264842162c387023a034403780bb0ee61b72138c387023a0344037841f0182100411f8337058a178c12091f704e2127421189ed1eaa18d470a833d1eca40bc00992191b290b16027811d018208fc1c3806f066a12742f182c4866f08fc027809b09460cd408ac123165a045405a81c0866b013c08e80c1047e0e1c03785e30802009c16284230a4a27b47aa8e151eca418c5d988ff1e69045608a9214858b4264138cf71178908fe08e8203870e01bc93f8bba819710841ec909301960f247e740cb880210841ec83cf209a424c1e180cb0886186416240e38da61b447308d0f25863cfc5b940cf84ca3652060c06f070e047406882fb16e9016e02e805b0239015e200805707b20f3c04f846f06d9016e067805b00de178c95d405b80de0e1c02780c10226147c02d84b10b2e080c01a823f0c8237cc2a490cd13aa3c442f9853f0bca35dc7468f5904e20a6c92c89d305a210fc5ce8335106503060378387009e107c02d8597040600d411f86411be643347a085f30a7e17947468f59073a0994138925905da0cdc4e982d101c610d421d9159018232fc2518bfe81b3080c929807f006a08fc57680d887a3192c6d7411d823a178c5e5411d87a2047403783d116ea29fc29d85e515190476037841f08e62dd408e853b0816125e2f28cc688e7102c8ac8cba8817165c0ee43d18bc601bc8ac85b5083e013c037838716ea0f44523841f07ba277c84685e51986416c2b48cc70afe3a14660867f0b7a1b8a1e8d159005a102c5238ba5005a100c04d80371faa1ac41ef914d0d4a0f442a08e5d0096369c01f90b71785102e239840b14a23cf453b447397f23cf465b440b81360f7c8a6913702d220fa1e8c24105ee370c596908b02463dd400e80b1018a09c433084d50cce089438f816e877f0f6420583bf1f66132487943c9844a07ac10f41df87b2100482681df07850e1e0278b62848700f4210805713da4132067c03d009e080c786406f8bc6033c02e804f070e035c0379075048612c4925845f1031090e04d87c7197a117c8f0881880df013c067805d1546035c83583870082107c2bf83c901a21eec1e8878900de2dbc5a38243140e203411c8b8e87a3033c1e48aa320d60e1c020809b0f8e2dc42b88ba0879315fc0278aa3070e026c12c83c920d6013c5ae8b5b16ae115412b84970d7644b21e4d06b01fb19445ae8b5708aa03f21c3cebd15450db67568e5a85ff147c068805d009e0b5606b81d6858b384c7a942ad8a3e03440ebc817087e20720d8c13706d2201a0b8c54d23d9046e93b8b9c814b1bcc84080a4819f2a8c8478a46817347c43b3409f88461ef2038c10902763aa48b7406f8fc21ba47d740658a16015a02dc203006a3c32027c41f013605cc05c804f00de022403280cf00b63acc39f8d0f1b25016e067806f009e046c28981730136022402d84b108be11540eb80650172027c2da8eaf0bd6226c03888a50a6e19fc526411b82e6026c037808903ae019405c809f0b6a01c454140cf83ae05cc04d806f0112019402d804f096202e420f8ee5019e009c74986e91cc2022c044809b0b6a360c0d98804819f033c0b9809b00de022402d8a3e819f02e40b9809b00de0224067806480df01bc05c804f02e6026c6a0805b0236075c54b919315f1046e05c806f1a8201bc510809b0172033e0eb809f0b6a01c601a824b1d5e35740d7814906da281417b817103a20cd4195838713a501be05c817301360f2402cc071080a162c12887e31a76025c87482250232493417f91350b05013e05c859702e6026c12c808900ca06dc08d81d700de013c0678b82809f01bc05c840503ae013c0b9809b04b20224032809f0b6a299c53e853d14ea162c1258eaf1aba108402c90f306da212c1eb828708920b1423b406f8a66075c027817301360964044806500b602e404f85b50361)) (q (ReplayFast.packedGroup 6 0x2e06882fa800b026c2da804f00b6008400282590112039c005823f04e200d4026817b0db6343c692803f0b16092c6ae81af1e62076c03b404d8016008404d800504b202240738271125e013c61a400b81360084002825900b6013c0058b5d005e2f72005c04f00ca008404d800504b228dc7ea8549047e356c6264005800a09c487e800a808b3abc6ae81af10060522005c00504e249bc0278021000a09c4832800b16ca013c010857f01fa2d6a005c00504e212c464a40058042026c073805b009e16d40d780050b16092c6ae924d1e62076c14382bd04e200d475f40058042026c07384b1009e107c042823f000a2cfc0978d610932002c22f8b5d08aa01145ad8247124e012e21b8a92808b0e940e68fc70095002e027800500422cfc11f809b01ce0ec40058ac6800b013c0328021047e28dc04d80e70962016c002845f16ba1154022804d159212e461f404d809e008411f800516ba135c549404ba3a62b22022c03504ce06bc2da809b211a43fc1e6804b16b6091c17b804480970c040e6813706d2249c49582152182058492440058042026c073804f00ca08fc51b8035035e12c47ea86b10aba15542308447004600fc026804b000a0bdc7eb8ded0fa24762002c005157d012e010804f060200145634045835e0f24846400b8932099c2da8437021a023c3cc86db1a1e002c6cc8c3718920ef461f40058962107c04284371a4a1ba43778e610f061c543ca808f011a045c6168005029e15fc7554021809602240518021008a019412890871485012e025804500420474032805b0b6a026c5518757014a2d2c51a8df9169a146c0a086010a7a1bb45a4870301423d0c5a240a580960114551811d0042019402d804f0b6a026c2c581b3080a030405284a31a52036c3748e611fe6368460d81a91405036e3008d99175d02965dc836924361802051c04501361f1a025c0450136012c551802104a2019402d90870241012e02d804b00e2008408e83b105660d846fc8b431d822e12038c1051685012e010840500b604741d885b50136162c0d980c116fa04447f986db0e96012c1b084a3170a34a46f28b808097047402d8021013616d40d9924516f90116010811d00ca147c22a804501b601c40258251210e28d2025c02100e2104c0228267023a019402d804f083e16d404d858b036609440609087069e012c5224071823a11541d884b108be013c038812f1ac220c2038c0210136013c02d811d08aa0ec4258845f0b6a06cc09b836910610116010804504a2016c03290871475011608e84550a3e008402d80a3008a070c0384045808a028e010858b00b6047422a84050182080a050c24f0b1642340f390e9249a4302038c41f155a042409d849922de1d8c12780a4808b047422a802100b601143e98aac8097050487a8f77014501165be90110dc234bc3f6846c8043026c0108189008a2ef4022811d23c2008411f851f01b6463c28f8045023a47841d8845f047e016c0278b9906f626dc44d887f00e22f12010c045047e0474032804f01360284551875714922d44251802116ee00d40d7804b020e2cb46e181231bda02d41b981c102dd041e1338b291731008620180651492099c20f822d1e5200843718bb30f2a423487985690afa16fa050c045177a01140e18aa480e314ac1cf4045813601140c48045047e013c03880a12092090a050c16700e3011408e823f0afe019420f851f08aa2cd4038801f014241946f58b6c8143101c5788a38808b047411f857f04ce107c02284b1154600bc8688d5b046a02845948db70042041c371854b222a081c38a856f0c5a44843b74045823a08fc133806500b6107c2da809b066e2a8c01782350042041c0228210866f04741d8845f05ff147c22a82c5913610fc4464045808a44542b4908c85671e7c08e41c39b4604765d2811d038643f413841c3823a026c0e1827084872eb45de871120ca2e4a0e1c18908a504860c48a66823b070c08e842304e20f7c0f88750823b2a8c04d85b500b6070c08e892f0ca604845d88d9916ea1ba4016822d1cc2024472e810503662d3a090c5b5023a194c02d8242823b013c0e182b3058a048428d81410c02047437486ed02ce39843818f431e522dd42ad8e890ef63a5418d8b90858b019402d8a6906362992159c40108420f6422085e10a720efc2ab85510b4a399487941c384e23f542a4823f03862a8a138c065148d090e5c2831b170108fe02d8b8684072b8c7bc8b8483b7449414382c322fd059e0328a7e82430194541411d8226147c0a086011ef2047437687031eb9047620f814106c61802083c78f0f2e1e5473087171ffa3ea404740db827645bc7bb8f888183108c7be406f8dc21c0c36d875b0226147c0a08f331ef1019602d804f01822d64037804f083e026c133919300ca0962060c06f00b6320c3c480c115462e0c027805d01ae01bc015841f01a23b3409d8c830762016c5a1812106d50306027805d01ae01bc02091050da6398420f80d100563fcc15981d680df0e1c20f80d1023a036c0b387390dd61bb46cd87031e6a009403781db1e5603045d090b302422e3c0838b468183034490f8b2f171e0ea45a3406f82ce1ce4377871504ce036c08e806f05fe2e9c5d090b31c822e3a037c16701a21a1c06d811d00de107c63880c118de2cd490f87f482cf) (ReplayFast.packedGroup 6 0x26c20083d9022a3c8c0b4825f01472a440518a348317059c00180370d620f7c22c85dd02de11d4027863309924b3c47c80cd03161ff411a81ad06362d320c5ca9d175e2d2428d8a0082df3e9c31941678042000c5d38a9b174608d40b3804f254e2e8437e808e82cf2a6c6c48f4b168d0586200828907be17740ee825b18c9053e29181d682930f7c0f88632801703640058aa4814300ec95a80a120990366200842507b20362090cfd50d62028630c80a080b7387c36a903d0c26100c3e0858d0fba127402d85dd0ce5047620187e517ca33ea08ac5c507a5041e292849d1c3242aa037c70303210086083802100de1e245dd406f8762117c17f8a42804310940108407137201bc083c021209241140838115023741940984115880e1f0c5dd8bb125262f0a083c0210822000c04d904521064124095811510ea2f140b48106822b146c0a0831b16921bc45c8410787622d3409d82491089029649684628043000c01080a5020e2eec85c81118bba2f3a083cda31779036e11a91b2814b0ec422f9201153e147c162402181c6008403740a3846a1de2037ca4715a22f0a010c09b009e05a45e1814100420c6c54e83dd107d00867608b4e800700140018b8b00de041c010406f8222000c01080db00de0294051870716fd028e04d816901ae028c5c28141022a14c41bf839f1189045628d8141118d044600180db14762b445c240db80de008420884251372000c0378021208a04ac5be904921060f5202dc411025642cc7b284e48043036c001c06f000a177c0018411004212747b7906b201a108c06b83ff0afa016c75e8ba880b700141d8805b1a322f4411c8b9a80b700145e891f11dae00c45bc40218006177c0378005013600847b780d71d0605a402d8a7312a2039a02dc0051a96040c02d8f7101ce04ec607405b800a292a010c0030bbe01bc002809b004241ac741805b01ae05a41508111151e2b4467641118a9a00c483583b1000a34b43a486d901be3cd4464813b14a5008600282551d0e2f440028bb5178e3ba45bc40038bbe000c0104107918201ba073c0d11011038e2018874814b013c037409981a22882037cb8700de000c0528099211e2a7a052c00300de02648478003014a008205ccb011e5a2c22052c0a5000601bc04c83b115424a4c6c58a9c814b000c55284e900de0ec422f84550a3e02e409b8ca9128214ac0528677128502e603780030fa6383c5484099813202e406b906b14860ec422f804101a2441440c86d323c246d45b840b9800a2c345878a290082441436987411a5a3d3204cc0e30f121f4c51a8099069e29243c487d3146a0264835851f017228f2071c789000a28c428f87d31446190c51783e71c1e12f2037c0e300de2e0a071c06f01c6039c5bf8005020e2e2c065c42501964792083c6b11faa186423084510a92421c11490450206101c211894723ca15f42958b8d193e16746d88f8281cf01bc07340fd80764ad43d8904c81cf035c28f80a303ad038e03780db80062a5a050c461088a18ca037c0a10bbe01ba050c0030bbe0282052c6510c92046a050cebd0043001455340038042000c5c440218006177c0028cee8017002c18d8cdd24fe2a12005cccb14f20fe46694003800a000c017800b0042028420180a51d823cf464c8ca119221f042e2908c814b000c01080a1000a2e2c0278b428017000c00590370dbe366c010903b14d5002e001800b084a029420191590b221f143e084a317ce2b44527404f884a013a052c003004202866d18b8280434564001400b80060014005840322b22fac53684a30082441456886d3239e149464e400b800a45645368789192d000e00180850bbe2dfa001c085084a008400580371faa1ac41ef85df0c32028405285551c1a11845c18d2300062e02052c021010a002c050813b020a177c1ef86b1084a026c05285dd171a148c84a92291fce05a426484cf1231029635884510bbe277c06d851f0149036e62e8ee1191d0296082800309324af462d40a18bbe2d0a005c0850042002c05080a5147502862ef80848017002c03880a1149d002e51a8aaf00162d0206cc4410197177429c40a5820a02860138e3f011501f65d1831b173d0086010807d01422dfc2ef807c8143028405280c58bbe2e0a052cfd50d621864258926d1e0618ca03ec021000a2ea41ef807d000a03645c5407d814a00145df807d229a2ed418d8bc6814b12c40ee4021804202140528aaf16fd02960528aaf1475029693f8aaf170602862518632810b00145e64021804228fc0058b6e80df00145d44021804201bc52380d1004e395a037c06f010a100431987c3094629f2042c401004e3cd43e180e280df100406b806f010a0284051ca2514750286106880b0f8618bc51d4085810a01be089841d00de3dc47428a38810b383c28f84010c661f0c2498645172900860028b8b000a016c04d80210142045404240a1800a392c63680a10a36050403240a1800a31b4725808f010a1b6c05083d90dba29ec7f88a868143001482d8bc6810b001467040659af6023a010c00500b6100406b84b10a3e044c01086e10dfa1c0c0c5813900ca02840428423018212a417b87bd0ff6040406283f6814300145e3408585ee09040654065896202240d8405b9a26292a027c40313b9013620087c280433a145318fbb18f5))))) (q (q (q (ReplayFast.packedGroup 6 0x2df42ee8b8d0c962dfc3608b748137101c91b404d9bd6011e023809b009a027c0888121028e009c0a28cd51822337c20c85dd021a12649108cf10db61b7c370874b1b3634bc28e8e3b0981051e04f8aa48223011c04d800307b2100484f409f808e026c02685df028a027c5518111004e17740a38bbb1d3e1b8469786df1b361b6c3a582350dba059c8ad8b4e82cf009c66c8c1308323fd471d810d0932121480c4147828e2e32088c09b028a011c00192430bbe01345518a6b02222eec11a8e6b0c92147404786e30dc214346978eb11d890446001924302cd036e42a88590912120c247885110a644ac405409f828a011c04d804d0802177c1ec8aa302d20104088818b1d3e1b7c6cd8591013e251c1b680da8317009c0a3cbe9028e324a0b4caa30136000c023840107b20514026924302ce1644319809f128e124c1b68a5114fe2dd408686490a3a2fba0b3c5dd151905262f88e62828f04343248720828b011c6be809b81362f2a08ace890d8617e204dc1671546177c04d8b85022a3a7c36d86df19a21094687874b1b3610642c88e93202e39b413285690c5e17748448e32822b026c5228169008d026e0b38aa3008e000c04d841d028a08d40908e9f0f5a1b6c1328d0f0e96438c8768139166e04542c886331992051c24985130c8a32aa090c04700060484523414582ce2a8c2ef8047031601040138191092a144c0a2864516fa32445f490ed184205243a641918006324c08a8b3a831705a45354115884a14cc08a41698006048621281690241059e5e18003008e059c551841d0bba062c24a8513032208d43228a470082009c74f87ad028a1b8c36d82650a1a343c8718139179e3b145cb8b4f0afa051a0c8c5df170d062e02383d90bba107400185df02ce2a8c5c3823503163a7c3d686db04ca343c75090e3027206440d48c050b2218cc25584ad028e0db41318677195a0834932895a835310ac2998115169d0646671804f1825062e0018a4702cf44340b3416987be381a0b3c03703be43fa0a4ce6125862dd208ac4091f8603642c68e0c808f011c5d240dba4ca3712023caa3022a011c5e58235141e038c8bc4047822a011c55191591712456436680e301b62daa08ac0471546052408a4159a4ca3bca0a9cbbd1d162dda0a4cbcb005608d482f8a0f0db611446879179000614cc2018fc317863a845a7411587822a8a06dc0db0e92465206dc6e505523fcc5c18c2121bd026609f8262808f02640238a890132036c02391f1238a177c51d40db813228b4023cbcb022a036c0a991f100060274017842510021cfc3a287490e9634bc372905f029214b42ee8b8d02b2106402383c708ce4024649915b17d1056601791f102b10526001802f23e220043a486e520be1cfc3a5809d029200bc0acc8010e921b9482f8003013a2e020a9d1f10006027401785dd02a620043a486e520be2dd46488ee9193105266f28b8481b70454001910d07ba037c8f8845f01b627da08acb190006052408a81590bba054c5ba8b0b163a08bc7a741618c9238220a9c40302a50566001814916ea2c0c7748b12822b000c0a4815911fa0ecc3a387450a1a34bc0b084550bba177c5c68ae90a3a3f2408a41618bbe2b7a0acc4250bbe100c5668add1dd236aa0a4d10d07ba495a04cc09914920264551816102b208d40b4814902cd05a60ac82350b2205a40b3416f8c92147484d4169880610a20b0c02f02b2417c36d8d0f046a05840b3c1f714fd05860278a5115061bd479292cb14dd0566001809d147505267488a4081332a8c0b08149000600d40d7809923c205620b0caa30292058411a80db141d05865578b868293000c01a81af01322abc2c885330806013c2ee87c109ce1e6c0a48bb316a23b9c5e241599d46283c39f82291a1e37547df8bb282932e1c11a89fb048e2e5c5a786f51785036e001809d01b60d8204cc3dd010a15cc04c81491a19054e0a9849d0b8d052629690dd02b105062d0874c8277456c59f41158c92166a073d1c916b9036625183fe8007000c5b140cb884a10143e24003800a000c5e6407d82ea22f403e8916814707141ff4099a1fe0f3484640038bb6000a042c3dd1da50196089806480fb03340c3800a8007000c042406188063db202dc1330b1e20b2010d1f11981002e463895303022462001c00300160184010805b02c2035c52380d103ae148c28f85dd1781016e212849d0a4a016a010c00b0042000c03e8ba10a3e026406b82ad147d02661449045210e17745d590bb0706389a03ec0611182002a030c00b00060084030807d01ae02642ee877d01a2053c5e4831b176d02661ec9055148d01f62129263019501862038ba30a36050403e8a3f0082034479f8f710dd61bb40818d9b0e06063c1bd8b8f21462dbc0f9806080fb412403e400b8006002c0518099154a03645de814914921774067838317a50266051800b000603640a480d70bba2eec28f8099217249fc52640998132075a06cc0a31afa002a051c00b0042000c5d38a9b01c62e8485c85dd1755002e0b380a3154a2f1406c800b177a49f435840d981462f140b380d906362eca06cc3d902de035c29488168147059c051812101b22eec07387fd252649fc52240e787d62a745d78a41022603447a240a382ce000c04d818b01ae04540278169014604ec073877c822b) (q (ReplayFast.packedGroup 6 0x28fc5758af9056e323215ecb7511720af417d92011632007c58d42fb96ea3c141168a8b18d22a2215ec361193e272c57141d188760f141f0413582ae14bc21882bd208e408c0b190530716069c71a90bf1f6a006400780172272058c3d487cf00da37ac16d81d1042a091c7288134857b055c2978dd10862141c1f784a7094a0af44d88fb500aa0f8480742bd9f6a14bc0ab84310a0e0fbc28482bd094a129c2e78fc52012014400c800f05f63b8c74090771d5a496a17dc2470d6a04d40d342bd801e409a15bc0271b961b8c36f87151b360a447118062856703445b442ad8b5a037a150c51320090a2675980bb0e922e343728e9e8407080c35486a313590a1e21383fd07ee068c28742759d1e0f82138c25b15b509be1d18e6884d31464130422788b611641138f270f91099e2138e0684c319fc108425f8a321e420b2c16522ad0976203842702be3944060821d0159096e1408dad015a006402888fb202605aa0c4c68f02ca0622108c8b3087e225a0efc26f03bd054e09484030a66179c50e85351f4a0e4c250821102a6069a108c1291d3206ac4cd90c31911051e33f8146840f2f0c6ec8bb083f72c4c93c8b02807300e40e2c03b1a3901161ba82cc807300e420980450b1207ec21383ff095a160c0e2804483f7162420982610cbe16cc0e2cd412269011601c8045258238e413441c39f961a540c4c375015901665c78455172501162c580390826109c1ff80450be217dc25581890072350420982611f161a0c0078013084e489c2b289e7044901162098039084e0ffc02280590313104c01c842707fe09443f1822504d203c404b40598072109c20992331f161a0c08f800f095e02a427d900f07c200e46a084270826070a022c6cf007300e42ed82108073178c12885b5082601646f380390089016610381c503120164503804704a2421c932820d0bc21fa41cf884c8313011c0fd405980b20622101c9810d3625fa02cc58b040e071412884070b6a12c46a180970fc60164798822502620cbc2f081fb24ca3b2c101420784a2421c10341ad8a460b520c4c1ad0112062212cd17d16e9095630a80be849317c48c24243a1ae183c7aa41719a7e05c2000c4950002400a11fcfb91ddd089e30c9280844310cc13982771d1e345c056801904e9000e0018b228423000c5924207800628ca101c003167907ee0018b2a83e307c447289c3091a26ea0f8c1f111c6121c4df41f1890211fc47541dd85c61e320edc66703fe3c4c0b541219f761b8438181208393006478a41c580062c7a0e1c055244e1ebc7f08d1d0b1609443e687e304fa1f2c01d8225012e03bc3ed89e71a72457c76741c1887e27fa0d9c5e119c506c66f5920e835b000c59041a5834a0ffa0d4d18d1a7e0ed20c4c18904b1069638f81a30a09046e08d9044819317d425381a3019214120d1c4a70c7a0ffa0cfcf7f031506467278c6e8317125427c4169880613720b3c5ed05f905663ef80d882a73f2c36541478f4224e20a2c49b074d048628f8e1a81d30ce4728812e81cb042c07480e5061204e475b87128223021c3af40fd885a01548238fe10f5e460c2809294818b40440bd40a18112484419a871c813f34c45714085874a3ae2026cdfb111d011e6a080588083118c30c814a800b19bc12e81290e1e47e2001c00500062f32012c6af0a09000e2ed8003008e009421285dd008235340508085013e013429685df1bd608345c48a4924ca036a026c003008e01042ee8d4d014221ec33b8025173200ec3828d4b009a39c40628b88813f353404f81dc818b000c5e9864d0a3a0df48fd409f9a76352c7ea83df23ca072423840858c1e34dc81e404d99ba339460381fb1995010602380030bba009402680850a5a177c5d3809f0962492c22f8041173219dc5088bd2808312c40018125208a010204fc025008e000c0428111085e337a042c04d008e009404f80c5174e12c4042804194922e240208152810b41140818003010a06945e2409f804a2ef40128003008e026c20384250f8a164406285dd024e39e42998dcd1c0e027c007801307c20f5c2e685cb178a089c76884ec818b39c40234025808e000c21284070bba01340128d4d1a76352c43d81dd0ace03f41148103018a048429685df041a18cc24981470ca20514228926d0fde13142fd876b0ec61434399874b0b46167c1f2858102b22dd45e7851d06fa0ca44ce4159800a2e345058c910a3a0f1c80b899d08d215b20a2c1470ca240f42a48145235a1e1c69784c30a3a2f3a0a3cb9d1d92192428e899c828b174c5c685a30a3a3782062c047000600940268d4d01fa07742ee80c50512083490781210a5a051430780da828b40f469b80da8243009400180470c6600ec3828d4d0242253a062c047004a000c6a680c48243011c00180251a9a013401d87050ac2158c96b409f8a02112423b8cf7057e0b0c0d140258bba013401284b108be04445d284550441009602685dd022200945d08b71172634b43a3850d056e2f02042c033208a02140cf904a804b044404f8289009a011c20380030bba049c73c8533082a37347d0802501be08341148121147e499442a8857198214642f44121851247c41db87470e92143436c85a30242192c0ac8a4c824308345ce8b951d9214644cb4111808e026c001409f809a011c0018e710136) (ReplayFast.packedGroup 6 0x109c0ae834f0762352409081ad0d260ea48978e5904e6345c056800f003205343ba85390cee07441b481371081074669b860f03a20da409b893b127a11f449f41b98c9a19245cc412180063a3c00181211cb22c72090c003035a0d3c2138d4902ba1a4c8978a4702420e2c6284121979205cc7018539199e13b40898139024106b60d6800324c23144001834f179249848978a4701a2146c16a41ad80063a0c930815d069e1a4c8978a47035a38dc1948269188e148c0dc41c18cfe11ac0e08a18865333a458d8c4f1c06335a130c5190a462d820dcc003148e498419441ad800649840ae834f0d260ea40d6903919de098467341ad800606b428c8e8324c20ea48978a4704d20ca40dc41ad80063a0c930834f1542000c8978a47017606b461943b9958a02ec61941b983722b2a1dbccb901762c221dac00300a2056c05443b387620f820cfc41b033e37c21d8ce8f000509e622a8af882bb000c213827902ba02b21d4c24500050e7608b802721f50e2e00184271c150d9e2ad820c865b46748f88cde852b000c2039015052a025a12ec91312221a7447841b9987202ec629411b800600a408d825d248e04c208dc029070e04ba07dc0b1065600a407d811a821f10fc087882908fa2282087c47f0906226a058ca47065603ec01480b101a21ddc22f80e716ba043c923803916ae41d406f92be821f00a4073845f16be04c45ad810f106102c60dc80b1005203ec5ed832b080e42940dcc029065603ec09886110371095e23e88d6837306e401480d7087e205a0dcc00308be0cac07d8029026200e492380d7080e10c480780df065a2404481836711aa06e42eb851f241d06e601c92470052179412b88e30bae06e428f852318f90d9e001820d22c2452a196c0030656491c0148e5901ae291c1b0820d24ca202a058c02901610cae01480fb025e35840058367065637a41968a4686cf035c196c2fd1d350cae0148f2f01f70e1c035c25d0005002e0148b6300520224035812f01f6002a17ece29000503ee089851f251e20ba058c0d7100d01ae0448386801702241c380030052002c5d08e2901ae0e2c523400b8006022401483b108be002c523901f1ac604bc8bc88308017002c033c02f005247241da87490dca1e7c0bd8d63069e2d62005c02900ba035c0688da30716053c1a78bc1170614ac0358b7105fa000c1b386890952057c218810322a603ec702800b01620cb4195838f00ce221a1c5c0d10112358c6ac406f81a201ba143c00309520adc0af84311f5a143c143852b06e238c21c3c00300523944905873c86eb08d48f0436f80060a041b7437382c611e21b7c0030862057c056417f91ce230c0bf88e086db2b6c001434f8006057c2188eba85f70bec2288029069e14947e08a92869f00a48e442fb88a200a48e48003203e291c015843108063d543f280d90c8e040c2be8dae84e3000c21884e9096237e4138905b00060ec417d427184e20d3c1b68a1d00520dbc549843716b10dbe2928403093a00a48e58ac686db0ec42018029025a009420a436b800614942019161201d0d8e2af8d471ea900960018525080610c424e8029025a33ec08e8024869f000c20187ff00520ec430d905b1bd61fc406f820d07c2175c7f0821716b2291c06b926511b614a427b8958834b000c29284030862127467d811d0cce0692138c003069e09c424e840315b509c60018363080610cc1384363800636b400184331c0e0ec48b0434f977200a45af43379cca1d420bac2351a11055e1ee8a4680fb07cc0ab400b80fa05d40058183030a2312006c00d1dd50cd62018d6709bd0cbe2fb85ef08c506b606881ac80db15fc036432981a20b520f2d22703ca341218dc1ff024619b436180b51ed219ea184c14d1b190a8624a82a086070a046e084271c420a0c056814d19fe15e45554085892a106c2bf8083074a00bc042919707d21b9439f80910b320ee207bc36f01ee05aa17fc15f0ae909064198883068e22c2111c4271a2e006413980ad056e47ac8b841078802108c13980ad02be345c0078e8f02ca00a44f681070fca3d541e2812d0be23e74120822285fb1e945dd42b19a560ac217dd1611a2d062e20d818a856f109c1ff41e780aa096c0548bd70a0233d431881e70e15080620681a6838f396400141a7850236b42c886f91f19055e8c88eb2826b3b6406240298052000a088c7e508861f7a036c23517c236da014c0290cad019e0e382c6805b374c736402982ae14bc218904702c644e4014928706ea38d428440298a5e055c0b190230716069c2189053019a44e41328fb5007e006400780170f5217848238135234e37443e7806d05d20adc80485070a12179424990dd0cfa019c4ed8103040200b409281110052291a100ca891d2e327a033c10304ca0744228806716ea00b45448c9f1e0a2c62016cb7505f6020c016823b01221b6c17e820115150bf60148bcd1f3e324217dcae3005228b2033c103024a019a15ec97d13420bc44b8426b92ea25ac181897e80cf019c088cc9f1942324c6488be916fa15fc20b811080cf00a45458bbb14de09ac544402996ea00a493280670dae1e545e68bcb1cf6105c5d842b79f6a003c2978157034e040c0b187a90bc2411c09a8dd1225611e42f2856103a22fb44e7913904ca3ed401f81350a5e469c6e88157057a))) (q (q (ReplayFast.packedGroup 6 0xc20092691b76000c8dc800301c6109c0ae8e37080217740b28fd5000635242ed8a47013205ac00140998016036c4fd9265013108065858ac716262c0c28f80d1092107f628d8513158507ee46a825711b1071e0058a4724ca027c317813b1c063242022c00312920114056419f800610042ee819f02d7183c0b5419f80063f54523815d1c6e06b406b80e3084e35240ccc821103a120c40d416ba3520f120b2c201000505762ee800301c6100421f83c3227e003c68285c9056e13241d185390fce39a20a3c0030b1a0ee2071c147207a038c19541479c3e03ea0a2c0031ad2341209fce43000504f6932813e8277002c7af412180160d5488e8356820b002c54b40bb8016307c21b8ac08017000c122800a813b132c0c9878c801b150c001400b80062f2c09e8121225e002c1c5809d001a02ec082813b092a2fd41d982668277000c090813d013a2ff42bf80bb010644bc52383a717e6097c2f28bfe820b000c5e5800b0716003405d813d013a020c8978a4709362ea42bf8145173e097c24b40bb805204f404e8ba2801b000c082800d00160e2c0148401084e17945988199027a2f2c0418121225e291c05d857f02762f245db9147028d04ee0148bc3000615fc288842703323524200813d0112048433f81c113b22eb460092910f221dac007850d23da1524969410588020034005819907162f2c05d857f0bca00a45e18003084e2cc46a4813d010604848978a47020a04ec50c8147828a302a09dc003084e2cc41348cce820b000c598813d010644bc5238513228e47fc5db40bb801a002c2008199071600a45da8003044615f45e38003027a020c090912f148e451c0a28c08801b000c082800b08020e2c5e5800d07fa088a006c003080217940cc8029027a44bc523802701060adc2be8bb50176003411e813b028a042c1e88bc8827704845a9400d800604f40418121225e291c0068bf0817714cc1c8812923b602ea082c003001614cc1c580290802109c2f28b31033235245e5812104e6345c1118595015a006402880bb0f3a2aac10f8229020a2e745ca8107943232aa082c0030802088c1fe857f033244bc523813d004e048408289d11b5e191c15c8168820b000c09e912f148e2dd408286e30db614343a5921721da2f22082c13d0242481c5a740bb800644bc1c887851b8d00360a28b948017000c08280bb001a06642008427024244bc1398d17044602b4007801900a2002c6a482bf1fb205ac1df92a505ea179432e8107057247445f64107827a0224090853918a2311c099858f028d002e001800d0802088c2ca8427071604f42f281890016000c09e8089020d0416001812101762cfc006838b03321004213813d0112020c8978a471882088c2be8595028a312c2f28189020e002a05dc003084e345c01f912f148e04f401381211c7a1b4c730808b020a2d3a006c5e5000604f45e58089024244bc523800d017602841d8815d02760edc82c8c3a82bb000c090813d014244bc523802718623d5c65a413b800604f48978a47010604840ae8fbb167e30bc09d849904421d8c7cf8c3882bb000c8978a47027a009c09086db0dbe1b843a58d9b1a5e04ec8e68e451f060f8c71d8bf2827704f4090813a817702ec09e400d979604f405d80030806109c09e8121225e291c0068bff167e03440ae8bf71c062fcc13d87af17fa2cc47ec8708801b000c213920d001905760018403084e44bc24e816520b6149412181cf07c20a6c355400d80062f2c897800d02ba09d482d415d800604f48978a47004e02245e48cb102b90036006819f0a36177c61c419f8006126c8978a47027a009c3a9819f020a0344642419f800630bc13d8c38801b000c24d813d010644bc523857f028a0034617825f18750036001912f148e04f4013800c833338dc001400d820a00320cbc83305aa201a09ec0031cb204f41d48aa4827b000c09e81970bca0f240e3838b1c6e00a4090912f148e2c6c0fd8ab6832f000c1398003027a0f1c2f28597071600a421382771a0a02b400780510272065c14a8279053e341c0cc81fd0646037c5ba92a1162608e457782a3020604a41de8b0b0c92067a151c1ab06b210fc299845d249e27da14ac003084e04f41e38277072a3bc213cc003054608a472c81998006065c7f0813d0bca06640d5810304f2371c5778b1d027a0e2c014864b163615fc8c683c10f0109e6001813d071600a421380ad02720ef458586491626067e0cf8b1a8333000c8978a47027a00a457c802b0a660ef45858649162609e428a41978006109c0568d05027a00a41e3838b0bca1a4c13b81990326065c14a8ef105d245841de89d70a322c4a1e3c003084e149a1c5c38b00050efe001842702421c34682413d8006177c09e84030bca109c1df8b31038e0f1a1e4c1c716390f0609083c0878f2c4c58d826916390f065898ab722262c0a1dfc003084e059409e849d0bca100c0e781c7020e000c09e905b225e09d209ec1c7065604f21dec5e5163904f62ef85e5038e04845898ac716362c7455b8b0b1ac215fc20d813d1d524a421dcd183056d0e2e0908220857f0afc7a8425f800615fc02a842d0cfe097a1a7c6950c7a377214dc00305363f8215cc45b05710ca6403881d030a205216ac1871059074652381ad81a22d8a0aec3b9189104862f285df0006) (ReplayFast.packedGroup 6 0x266c23e88d481bb002c5239265041a178408a802916ea03747158ac6822b002c523820d0006109c6a492650bc22dd406e8b1b1606070458940dd827a215406d85b11a7a080a053c0030016109c2008099201e0f6402f85e100d63f545c68ca11922029c6a481c11931029e001800b171a291c0148163184a0344291881d0422266c06e8a5e80d7000c59880c90311017e001800b0802403c04c842707b23f54053805f00d634ec08a811b193e002c1068b75163204f611688488237002c001842708023f5404c900f07b2029c02f806b1a760454106811b16ea08bc424411b8006002c08d842708023f5404c900f07b2029c02f81b500d634ec08a820d16ea32445718c9908d608ec4ab411b8006109c2008fd50132403c1ec80a700be01ac69d81150052059208cc00b170904560058a47013e038c0058083148e49946508b75192215fc780813b005218bc1d391470926483c15c83fe81c7002c9328c9e80d7000c005805f08a2100480783d9014e3f5407182631a96040c03581150232000c20082b9099e0ada08cc00b148e4994317920f1e32324208ac00b0006100480783d9084e026402f80e3014e098c6a5806b036a3f5410685e70d2e04540b981191a9a09bc2b383a305620ffc0e18219042e02ac056805302aa064c0ca8ef1027a0b2415e81bb023612141358965063225e208ac0030802403c1ec809903da3c9c02f819f0bda165408a82b6833f002c0018401201e0f64213809903da3c9c02f80e3014e098c6a5806b036a3f5410685e70d2e070c39d80d705623ec4098819f056e03c40e8813c833f002c06b820d148e086410b813d20ea344c0e3819f01a22d6a0e3c9ad134e16ec4b1419f8ca22eea09ec19f11ba233c18788cc80d7000c014826d00d604c2071c0030802403c1ec805f036a029c7ea8a47027a038a0dac0031b22058c87040e381c605920cfc8df11b2235c46784eb07b60d7a0b2c00b1faa029c1068a47035a43ba071c00b0006017c04c8401084e179c014815307260c240718219036a39a415b40e38006002c04c84270bce0e4c0a9802902e60c0402f8fd5014e083434b80e303560d241a683a303861b2c6a782c9057a06ec0b2811b823612144b289790c0e0c820b2c8cf11a20bc446e411b932a121446f40e38016000c04c8401201e109c2f383930612054c014805f1faa029c10683d903da430c5678165069a046c07141658006093418086970132100421383530c6e1abc73483ff042e071c0b2891b12be26640cf899e82cb0594241899513224aac4ae41c7923e26944d58961033f16ec50d416592da120c4b9405f8016000c2008fd5014e083404c84270bce291c81e83c5001e489c0548d0504fa017c1318217056e140409e81651de2054c0cf82e91319067e0058397005205cc180820d0d2e06ac1a482eb0d66067a0ddc96f133a0bc44bd419f801608340fd81e303c90596005820d148e06b406b81fa80bf002c001842708020f1400780a9244e40f47ea80a70132179c02f81650052058c06b89b30162076c0b541658016000c02f842708020f1400780a9201e02641ec81ed1e4e3f5405385e71a92002c09c820d148e1e344c680d703264994317819f241e071c0b2419f89c2459426f416580164824648405f8016000c20083c5001e341413e8427015204e49138013207a403c04c83d903da3c9c7ea80a7041a179c34b8a47219a3a6435986b702ce05940b58301234a0d4408182ed043a067c89881b5056e0b2431085f90a023994252812f02e606ec0de8b4f0f721bdc3a781e303ca017c10341e592ce267c4c5897b0c120c820f1c00b041a071c0f0c48b090a26220dec00b18f2324a0ddc00b041a06ec0e388d5119a236c46e81bd096e166415241c78016291c3178513241d06ee477890d11b223c448889130376166431683aa833f002c001820d148e3bc48998f5b035a067c0e388d8833f067c12b88d4833f002c09d851b0c5d05ae00589fc82cf0ba456a41658016179c35b8e99148e059c0b28003029a06ac38586a682cf002c00185e70d6e433474c8351043a0adc280816702a605ac431848b10cd05ae005820d1196239c47688e3096e483a0b3ca47035a2394473847d11c505960d6880c8237000c1938164814f00f40538db9023505968b986cb06ee02b20aec003084e079208dc00b0006029c20089af007a026480784270bce0f640f68fd51c2e3c9c866861d1dea0b5c08a83ff0b2a0ae433c86cb0162070a08ac4451cca1182053c00b0006109c05380ad02ba00642008fd50132403c1ec803d135e051c107918905be35141f98d911aa20b042f381ed1bd63c9c08d81ab02ca0afc0b381150d2a1514365411b8016000c2138401135e029c04c80ad1faa00f40a3820f23120b7c6a882c10bce03e46df859505721cec08d92d081f306d47e940a78016000c7ea840107e60b040a3832302ba3fac00b803d135e083c8c480a7042a085c6f58465056e46fc00184450802403c04c842707b207b479380f902ca09bc22d87d682cb18d4195415d8016000c7ea8401028e0fcc1608323135e00f421380a91a0a06bc0ec8023042e111c15b80f5016d051e001805303c23412071c3a325a10266001800b1faa1004071815d033e0a0c71b8099041a351410789af08ca0b7c0a681ab258a051c0f18d5e8133)) (q (ReplayFast.packedGroup 6 0x2417e8a4701a202c20e1c00905fa291c5dd9059176102c6004817305fa035c01680b11b4a234c0e581c48017002c1b340038386000a12dc25b000506260c48002856f0adc00141538016054a133c267000507260e4800285ff0bfc00143038006002c18143618ffe000a0f3c1e700050d7e6a4800281cb039400140fd81fa000a074c0e900050aa600582a880e3002c038435d9c42000a1accc5900050d5e318800286ab3fe4001434980162892142c28500050cae5eb8002864f002c1bf41438016050a0d3c1a700050c8e005872c8643002c613431980160d92187c00b12650c26005876085eb002c50e42f180160e62176c32700050ba63f3800285ab2acc00142c9a046000a160c00b25310af60058b8c8573498400142a580162baa151c00b06c10a7e49b80028537489c001429998ea000a14acf5b00050a0e8dd8002850340d400140818102000a13fcdad000509f6728800284f73bc400142799cce000a13bd161000509d68aa800284e74524001426f9b92000a136cde3000509ae6f7800284c7403c001425d9fc2000a12bd0af000509566eb8002848b002c85d42438016342a11ecfc5000508e63d78002844f1cf400142238f4e000a055c0ab0005088600585e6815f02bc001405380a6000a028c0510005087e0058ae48423002c64d420f8016308a106c00b15bd082e0058b7e841309f400142078502000a101c00b073d07ee00583a083db002c1cd41e58016098a0f1c27f000507860058c9083bf002c10541db8016083a0e8c00b041101260248002838b002c10641bb80162b320dac00b18c106c60058c5e82bf002c63140ad815a000a054c0a90005056e682800282ab057c001414d829a000a0a8c151000505060ad8002827b0554001413b80162b9a08dc00b157904562188002821710b400140dd884e000a02ac0550005027e0058e8516d500ee0688814801300ec0048d3b04520bf408a80030016027c01d8e370012352c0818d3b0452353443d802905fa291c016854901ba2df40d8800b0ca22e145c090ed0a26050206ec00905fa0d74523409f801207145e5403d80162e22004c003080200ec014802d084e00f48078537008a00241418d8f0279002600580030012100401d803d0532403a004c00b0006109c200803b005200f48078537008a00b469b82fd148e00242cb83670b56027c4c18987130a1a6458e403d8016000c01682fd148e002401e809f007600a421383d91a920eec58c836701b9027e005809f0ab62c6201ec43f000600f401d802d1a6e0f6401484271a920eec087403d80160bf4523800915c6000c01d85370bba00b417e8a47001200f41ec8b030052109c6a483bb0a922c6c589846b21da1d343c18f39051a043c3128880807b00ec17e811a80770bf45238009158e37ac0058003007600b41dd82fd148e04ec106842707b200f40e285610216037621f898d0c1a264c0fd81e101ba262a085c00306e6352201dc2fd148e0024085803b158d042e0858deb0079042e5f680030802403c0168619247a0adc2648003080200b430c923d258e0ada01ec2fd148e2b1c004c10b0012017401681b5007a156c932811a836b000c01484271c6e352402e802d0802099c29983bb021e046c69b860d0d6e499470084dc807b000c01484271c6e352402e802d0236499401e855d036a0eec0dd810f1326071c44d8819090a22620e3c1c708fa120440e41c7914e122c40d410f821e229c44c8489115106ee02e811b24ca00f421f81b5800600a42138e371a9200b4200900f17da144429b845104aa34dc0228923009a33ac2488cd88237000c0058029084e38dc6a4802d0236213c0a389071a8a013440b411b8006002c01484271c6e352401683bb033e051c4838d4523a104560018029084e38dc6a4802d022a0eec08d819f90a6214423e848108fe215440588590a6e266a08dc00b028e397c4838d4503e10456005884f1cbe2182004c009189a002c085802d0ab6499402e8367022a10dc01683d912a904560858089005a046c2ad92650229046e5b280098236042c016854916ea06b4004411b8236042c74f86df1b36009c0ba81ad138e30f20bac003007a0f640ef9034823700b42a4810b02ea313a085c10b02ca000c2138e37005a0a0c6b78401023505960058c248217002c612810b001605942f08c9e82cb000c0058029084e38dc6a4816308023264001800b084e00a40228b8d1922002c27a8a19092a14cc649410b8216058e0058b8a8217000c0058597004e00b42a4857f02c6054c9308b7d1cde16743c586e50122042c5f441638006002c71b8c93001615fc01480830232451c5c0411b80521774022811a827b35bc08dc5d9000504560058c25187a2b1c73684371dfd0376240898e81b708a4898816a814f097405389150d5223d2053c69b0d4623ca02fce49000500b602f8e5b087e00b202dc00b073e1fa402d409980162e1a02fc0030016017c7ea80991c6e01ac0168401084e10fc67e83c3227e003c05484fd014e2e342f384ff194232440e0822706563262053c00b148e14dc2f08b5916ea324464f8f0115c501ae0f6800280bf002c0168fd5148e0834932843f109d00b60018401201e026421383d91faa017c0e285e100d6029c2a9800b0bc2291c106926501ba2c7466c8cf310aa036c01684850c1e) (ReplayFast.packedGroup 6 0x4dc015800901ba368450b86e30dbe152438a8d9b02aa07bc0038055007e09dc7a4835f00c6433402640079b421b7c6cd82210a6e00ac06e815b01520ba40038063019a122c0e3889110ce0d7c1e582170385001e6d08007008645e40a986db0de61b8c2868bcb17622f345e18b4f172e407424d80e482ab0a3c6e28265007e056a09bd265038a2dd4790885481fb002c03380990bb6023406e8137141e114409e80fd24ca07140cf40fd811a092c07e413d8a020b5209bc08d045208b45ba80fd8bc21fcc09e8055026e0ba407e413d8012037482e835f04ce224c447847f0ba9002e04c80671526002c0048b13160641748cc82671615027e5868b0523322c52013c1e3027a02b2005c09f154a009c02a82e9001615fc1d28b0b16262adc87c8eb2804f027c00585b502a62a942bf84ef0056009c76b409f84ba08e400585b50012178404f8533026e34a493281c507fa14040e18639128a0cbc4c6409f80aa0ba400585b5013d002e553835d00162c2c00480b9a0ba099a005c00b06ba2a9a005c4b101724664759845502aa1d1c3a285db0a1a34bc0b0800a81732c1c75984550e8a176c6978b050bba02e20b7c51d25b1058658a816102de124c24c822904460db48108ab480cf00a40338a9281af035c00b4067834600a404c843700ce283c01482fb16c9019e6fc8066834709c407d405380a608240ad417f85da0e5c13d4027804e47c20b1c14703b505565878b1723322c1a096c035025905062e8834e825b0354088411d838a00f404c4119880e002429b905d04c5044610280768213002413380c920b9040606e84991f1e042409c8f99009202a2065c2df03b503261ae8152816f0adc0468100815f078408c8163087e286203dc04901ba02a4055800906d20cdc01a807b1c2e09240578213042e008c05b80f508760ffa057cdf3066d013e06e8a1e803b00742518403056e02ac00485c900ae02ba00ec4a308060adc055801d0b92088435b80ae803b005c00e80cb0a62013c00b801d019202ba080c5c90441032e05584a308060adc10b84a308060adc06e8049015205040558009019600d410d802320ce03ac19a40cb82d64a844e440c981ba100c31b84a3056e01240548141029a02ac10187d50ce6185c305805f042e086c0648a99060e03ac26c802300e6098a064c2eb03e208140b540af802e00742518403056e037402480a90156002410b821b044214c4131816909c63b544ed8023006a01cc0b592a111d2271424289c0803b100c06e804901520504006847a802f032400b80490531005e06484a902aa0dbc01480af04e6040414f90ab080601746f48011002e00740d1826f0d1e0d8414383590196044408ac6631c2504466fc840306c242ac0d1852500123d541978691042e419c0b586b502fd032e0148a92815f03ec064800902aa04542018361043a0dac05740c9822203ec01480c9023a127429282a901961ab2064c0fb093a149415480c9080604543c6812d01961abc3ea40cb88060d8424e8525055218f406586650e3d04b6014811d825a0bf2088c0fb093a04542018e1506c200a40968110819300a407d805d0156100c292905b06c2055c2e480c908060d842928029025a0474012871e866f05ac0f2882684e7055419b40ab81ba0124055420b80f641c403c400d82ae003209bc0dd04e6176c10540d786de0e1c091813680bb017406b41db80ba076a0e8c05d03a1071602e81c480f301e4523407b80f6291a03bc077148d01fe03f8a4681ab03545234205840a291a03ac075148d01ce0398a46806f00dc52340338066291a01ac035148d01260248a4683cf079c3da40258012009202dc17300b5043e21f810e834b165c32d41378012069204ec4cf01390446292811081d303a409b42b19e3e0ac21b1c00906c50476004811c86cb100c20a435789ee2d9219bc02924910c8e258924a82eb05d4598425b87ea096a064c11501910c6e3b48178846708cc0bc42ff994e05e202bc5a900ad0bf62018cfa80a3014495142a9822a141203cc04900f101ee024807a80ef012403b429f89520bfa0d1c11503450a060f1910284fb00a40aa8b3e8217015408583d68237046c564822f1575095616f81fa847b00243338061034a3d542258ed50479070e02a80dd038506d68f883230369082e694823900aa140425083d706ae134a0e1c29f07ae10ec28090f28313100c02a80dd0896359c1eb81eb21e5000e06e80030b2a18fc15b417583460622060c175018105f67c090d5015905e6004820a82eb055408a827d043a02b2058c7031c49027e07e8d28811b10142c582b68117106c3aa407182e6022c0bc888300e22072045c83d101201c617682e103f5015e29f855e8013002404c400b8bba2f22004c2fd001205cc06b800905fa291c00581c5007b49940be402d82e60c9c101884c804f37ac551400b9bd62a8c016800b0ab6002417e8a4700ae009c04c8bcb1e8e2ec2005c2fd148e002c93280988017002417e8a472142002c0e180b100e200f202bc17500ad01c60e1800905fa291c013802d0802027c154808d01161554114810300e2095438d8fb10fca015c18d400b80120bf452381c3005a002c0b980d70692202a0e1c0b100120bf45238027005a03740e180690da6398482f8bca838715442ab83368163070c1ec828100aa)))) (q (q (q (ReplayFast.packedGroup 6 0x30e02480dd053602a403c804f0186052c05e40c38806098c0398005009209fc11080ab06c2030410d8023047a009202bc0050806012413f822101ba02a402980ab00f2015c1b080c1052a085c10e80c30fd60b6c01282f506a1030e002804f0806015c1b0859306c602ac10e8217009203740548053052a03f413f822100f201ac0ac816b05ea0e3c1a890cd01a5015e07e8005009e100c024827f044202ac00480dd00f2030c251806101b2385410b821b029605846a3805702d1052e05580dd0806036410d84a31c2a013c131815706be0014024827f044202a40298073029604520b0c00502c200d4088906703b236140b4416182d6056640f88ad10d2060c0c381e5106a0d0c44240c38092037405482bf009e0cac0028009053602f4061817b02b2353c0694159809e100c024826301ba02a4195800500120a6c05e8157018605ec1af816081fb00140278403009209fc131822102ae037414d80a9001201e407e815906be045419580bd018605ec0c585d702c5062e01a8e1082f7012406f81cb006a01da0b1c0dd080600141108163022b12ec06c844f0229058e05e816182c228545068481121905860b08903090a28220b0c48b08fa24220acc005080609fc1108f550fca030471740fd8806012413f804f04c6037402980ab0012001407e8c4d02ca30d412c8c4e823710dc08d4145809e100c024826302ae0514004800501ba02ac02980fd01be3c9c14d80a90296086c06c80bd057e3fb403b414b80461f442238ed502b20afa07ec049015200d40d787d1022208144ed8b3880f300cc7c38411012a012406e80ab0152085c1098361018e0caa035c0350221013e024853104fe0884002c009000a01ac01c8aa320ba037482d835f111e103c2f085db02ea225c131804f0b16023406c84c9099622344178079057e20fc2798d8716c101e6315847f112501ae04c80050bc2037402785db0b2e097411c90e70b1637e40f380530496093c10a81c3057e16c40ed9265040625140168384809f001c02780090bb6103c66280dd0bc205d41348cc6809f00240148cc0800b013c002800900522e8c0278029081e003406e835f00920a6c2ed834f000a14cc2f08009173e2ea450c8baa809f103c006804f02960a044f78df90b1619bc024840f01ba178405582b701520cac1af84a1093e0afc03c830920ee10fc6b291a5099e0582027c0490bb6103c2c58df9009e03742f080ab00d60adc029800301520a6c2a782031da20afc05e80790c56077c21f8077002603f415784b280f302f415f807900fe00d47f64161817a0afc315878c82a7002454d410da0a214040b440838112019c0038c4680db100c003817b0dc6143421b918d0c8e15fc50784510db60e948d8806d167e14c40ff8b69034a2d6a036c02f01060e94036841b1ed50396003800b086e0392084c6b721ad041e12d836c815f0bb40fd40a781ba0a6c89980a880830bb412a400780c6001c02380ab040e0102023c0331b9901060318007000a054c0cf804116ea00c45e58c691799010606e8049053605ac029812d04f5001606e8007009202a4014806304ce055c1af80ab0a6600242f0800500ea243c046849f00820a5c04e81aa800b001c02980dd009202ac0548005002601dc06a8ad4800b17845e780dd000e012405480630a66023425082b90b16002424f80411dc616c4014826702ae0a6c20180ab02820d7c2f085db008e00147838151089a008c039810909c2065443980a7056a041c30180af06fa122c24289e88213133c3078d97179e0424083cb95020e32ca084c84117861464492846b13a22c0a020c0410b09001606e800481fb037433485a70b56151c0fa4007800e00e40b980fd000d0016002854e800f018c2018007034e0422003cbcb0056018c0038fa11bd608a46348063000e3e846e6800f02b608542998127080648dc6f5816100120ab401480dd004e058c5e5809903161a5c8f89265021a25a44b8891d13460c34340418b80c6100c0038deb246e2f2c5bc8bd51b3a2e6a003cbcb02e60264003800a8213042418141638806037400185dd0599058615782db0ff104360b182e51ca9018e01480dd00c610142f0810d009202a4174800d0272176c0238bbb02c22a8c22a818b1792115c606418b88aa144c8058c0319b23edc7bf818a82c333a466b900b1635000622a8aa100022a72086c173021a03f4031410d808e018e0318029021a101c1359237075a04dc5de802b05422f1209bc26b080e037402480ab006602a468381510426085c011844d056d04360318aa500c62ef422a806300121e7c0868043111a09dc09b40e381be07140718856826f0ba45a8406381322eec22a817301ba018c6f5813702c1067e06e8161809202a40a8812d00be02aa031c06316e904de005823501c9018e5dd806308aa12fc00f8137080e069c91b8b9a826f2eec03184551f2a1d1469790f50e7e1d6c1178137003e05cc06e80e5009202a476d89d906ba286a031c4550052018c00f81610156081c5e34161803e08bc0b98029141e002c20381a7178d04de0b9826b05d20124072ca0f0015018e0148b72800f08d40318173011203f404c80290606001a031c17303ee022407e8109177501368f0879e8087002422f4007800e07a4507400788aa001c11a8f170212337a003c2210a6e) (ReplayFast.packedGroup 6 0x2d5a00ac0150452100c00480dd0006003400280170042191c31b801b10220d2c30b86730a62177435b8c35189a20746278821005612240d4401b8042201c00a8003003a0c5c00d8814803b008400b8003185600240068817003a0bd2010c807002a100c00480dd0006208c17e802110220c94023853104c6138c2708277094604f405482bf1a9e0662023c40301ba000c0068045104a013c40a80470405013e31684b105961a741d7402185fa208c00b8807002a100c06e80030962013c0108301063e080c40a404f85fa100c00480dd000614c42ee826309c609dc86684a1053602a47e582f10d9500860228d71104a208434c862d0bfa2e7432a833f0f6620546b982d31fb5005e00a800d0132100c06e80030962005c01b8301004220742928045104a011c40a8383009e208c3168055066635c440988210bfa0c5202ac01708060374010881d0a4a0114412804f104618b400680990006005401b8047102a0e041c1830109620ebc408404f809e003404c800301ba005400b80370806008440e8525008a2094023881507060c041a5862710220b3c410404f900e003400180dd002a005c01b8403004220742928045104a011c40a8177101202641c08301057e0384027833b06961354409881110320bcc38c82a6809f03742018021103a1494403800d0006005400b8037008a2094023881502ee202415f80d9001207fc027833305560292027c01708060374010881d0a4a0114412800d0006005401b804704320d4a023c3010132010405782e3067e0d1440588211022208c0f98c7e8043000c00b8037100e005420180dd0a2206141948071003602bc3c990f7057d005e00a840300120374001853104c62074194827700361ad40548793021a209440d84eb178500560068099080600240018005012e0054010880d05fe3c5c0058017006e14c440e851b05822e5201bc203064e2052010c015001a000c04c8403012e00146f48f17006e21744138021008e080c42f83171855011e001840300120374298826310ce09dc054848f10d6042427184e10f26128c15f8d4e806f003400180990806025c0028de91e2e011c2988867219a00da023c00d000602642018097000a37a478b80210012037410183651ae2217c022886b10de1a8461d848d01c9005600a800d000606b201bc48f10d50086068800c802b203402983010806025c006809901ba000c00a828d051620544078047086e00dc01080ae806f0264146881503e600da023c00d013207cc029830100062a4c01092ad006f0b8c16b88211022053c0b6402188060024298838f0d8a098c13b80a70331005640380530806025c00680990006202c00a82351526008429880cb0651008654980dd008220540c281d6802b202c4038403012e00540028aa4802b000c0028b6523ee100c06e80030946018459682f71c2a010405a8f6280070024006826720ba037400280090006001c0138053035e00a40108403056e04f424f800d04ce007429982b900aa032411c825d021609ec1108ed10e16054431c83970bde06245c78463002a00dc2708109021d00de2688310804300240018005000e00a41f883fd004201542998deb02b6032411c81eb05fe085c085810d20a2042426f81931365008600480b90019000e0038009000a2e9c0108b6f001a00a420880dd1f423734007815b042e0adc09e81a7000600dc08c8ba317522e7c0e08baa806f003404c81f30052104400280dd1f423734007815b042e0adc09e812704da05442998027034e014c0e182c7038a088431c83970bde0cbc93381aa80430c6c57c800d01323a7c37186df0e2a366c9328154803b0d7482e400d8156082400e8029008e008401b8011010200140038035009203740548403001a3da40a8826700e60a6c0558533009e06ac74c878d02fe0e248db87d5016e18ec76881e506162e3a027c01d00520084201800d009203740548f6904ce01cc299804f0212136c3c6404f803a011c0108037000a0374299800702522e3c01a81e5009202a420180f9032a00a402783050bba0ac2027c005009209fc1104021803a00a402480dd080614cc05580a9053600347b481410042013c02b80c303561b2c04e80b6818700740278077028e012406e829b00f30b7c13d4057809e00740148403001a012406e80a91ed214cc010878d0156133426d8edf016d013e00e8049001203740548151053602ac29980d50326013c02b833502b9015e30a91a30f9d013e00e8049000a037405487eb01aa0084055840300520a6c0a085330d960a141104021803a012406e80a90a66042401090c303261382010c01d015601dc173819f1fd900760248005009e01e406e8009080602ac02980a904fe088407e8057018600741b080c1052a085c03592a101a600840a2802590ce03fc4064021871e009200ec0c300ae03f4027840304c6055c02480dd015202ac0048079000a0d7c00e832b03164a84069814b022a085c15b8159174e3624010851b038e20cc267889a82b3071c507414b800a051611a91c2822b27ec433880d1d3203fe0c3885e81a706d40bc401d815603741da805f0806013c03c8005009209fc131822100c202ac06e80d9043a007410b84a302ae0d7c00180c300ae0024035811502d611440a2801101fe040c4948ba7004221bc43384eb10c9)) (q (ReplayFast.packedGroup 6 0x10dc1c18229001a350c34b8031040619dc02d882d1d5e03c404640318006026401880451fe61b8c38a8005045210dc1c1800d0d2e1c6c01d8eaf1bee19c413286130c2e3d9c14940318006001404c8231008a10dc1c18235001a06dc0048031194632f40c88eaf014200ee19e8331105900c6002803101320114059843680630014114800d1a860114323800901ba01240548139006205e405d823500ba14840898ef90dfe1d9426184c70926002404683228063017401780dd009202a400280450c8e00c421b84550a3a48bc28a827d041d00c632385210226448c089913a801b000c02280050452037434b80311a0e44b401c800f0066003433b80a90536026407d8a07017a00ec5b2822f16ad00ee04c8383007500c6001800504520154323805700da01bc09d81bb041a00c422a8081043e05c47ca4081811a124c0b7406f8006015c323806f011a124c5ba803102de2eea037c06d152a00141178aa480db015c036806f0c8e1db402e406f8006002434b8149190e0114323800500de046c9098c7880df000c08186970286017411384550a3a14e444d406d80ae0234249802f0c8e05bc02ec0031775015e00180450c8e001400480dd0d2e05e405d82a5061e0e0c0468153045a31bc29180cf02260904024853909f602a2022c003000a002434b8063008a015c57c8179000a08b45ba40578d2e0014022805705061a5c002822900aa088400180dd0d2e0014022805700c600a405280091d5e0cf4198880521ae216a02bc00300c600a4114800901ba19dc18784050c6e35d46bf8feb05d20172022c029045209ac896812500b900de06e8056803b0b8c0574015805201b2002c003000a002406e8697002a00a400e82ed08be00dc1a18195033a06840f682d503b900de00e8015000a00dc00180dd05da018c0bc802900121a5c12684071bce09b404981ed053a01140cd803305c602745b781f304a227944d44037802a00dc001806302a500de0018009002a018c5d080030012005403180291746000c28e8009002a018c0028037174e093c001849501ba0074176801500c6002434b81ed171e19341ce8b27025a2dba01bc003092a1474004801500c6007400286970b2e19248378037071a2e3c0f2839d033d00de00180dd05da018c01480090d2e09ec14282c902fa2ea40cd929c803b00dc21e8015003a00a406e8697015a020a036c28502f900de00e80150052037434b804505a2005400e80370bda17c434b802901ba01140368895112e1a7443e406d800600a4004827702b60ba425780b6806f1a5c311401d802a001434b801d0006182c06e81f90b623c2c21e80be803b000c34b80dd002a00a40528063000a00240fc85b11b020524126833b003a00dc02480ab0152054423b806d087a10ec40287a113c501b600185b10292085c05140378006005434b800503f2360419d801d001209342d88063174e052406e8029014a191c0bc8037014615f42cf87810f161d2c3728e9f15ea2ac457b90ed09322bcc1ae825f15f900de21e86aa802b00140378015000603ec0018407049a037434b8539008a02740414015800601bc0028697006e005429c8261013a01b404c8097110501b60368080813b000c6c040978006002434b8321064e0df4614845501c9005600180150266027200ac015044d00de0378037000901b603680aa806f025c34b80dd0162005419c803702f902c604b80dd0d2e0274056c17d1ad600da04ec003044e358404e40a5a1a63b0c056409d8006002422f882d10620a8c1c180e6812f000c34b8081069a025c07d8538812f000c0048697012e0a8c07383830d5620b444187b70306205204bc0030012117c452887f0d46226a040c0030d2e020429c80838106222c444869b1105020e04188bb0d5222ca041c69d0d4622c2040c003002a089c6b08073907620b434e883880df001406e8697048a080c057834505c601bc03880030012117c34b85392562228c2918b5e80e3000c07d406f800603ec00180dd015e0b841718309001214e495485f5121626d2036c0dd0d2e17440be406780063582030c2030612047c952405d8006037433b8675080a162c0514005800a037434b805d00af015c022405d8876218202bc0dd02ea1a2c0e785d10a0602b2002c005087e218202ac13f003209fa00ec14d1d4e007201bc1c904fd007613a814d07ea02a200ac003005203a2006c34704050016433886f0d3e1a8c34d886b10be436c436400380060074006800501a200da001c015025600740068003000a00840818aa31fe61b840378bce80070034001834900ba001415e814f0039001604c800d0042015400e80150206002400280570246199c1218aa3169e11447f98f550dc202c45e14057803a015c1bd8b9680af008400e800d002a040c0308ff30dc21c0c002823500ae37d45e1406180aa2a8a002c0051795015e010800d002a040c3cf84510056100c1b08f550afa191c6d74037803a000c006805d006d015600e800d0006013e6f5805d0239011e0048ba6804300245d2401d80062d8a00dc2b31df62eda00bc00916b90056001800d00ba005400680d1002e000c54980150806002400d8b5d00ce041c5b3401b813216d40048003001a001483a8d1316ba01b40414017802a003404c84030012000c0028deb034e41d46898b5d22fa) (ReplayFast.packedGroup 6 0x5420381a7044200245d380151bd6071404c9265000e007421f8b650006002400a8deb038a026493280e30082215200ec00d080e098c3648976802b000c0048afb161a087c005801d002a01f456b401d8012000c0068b0d15f6002c58a851701a2027c75982390e8a04e4381818e802b000c0048deb15f6002c58680d702022ae2007c00d038a4994426400d80062eec0078aa3001a368c010400f8006003400a80dd02e603ec04c837b1bd6014c00e824d140e341c007829b01520afc05e81d10079007601c8deb00122e6404c81c501be499491f8856802b00340b98025003a0052012c02b0bc2000c0048037004a0a94013924f06ea0a8a013c003004a00dc004845f00e200340018009054a037c44e80d3065a4a848f88771045a08fc640402580060094004845f006e037402480a90272003401380df0076226c44e80418a3e0cb201dc00d1a36079402088af091a00ea020c00301be00340c28489106e22d41a6832d096e22da013c003004e0374006804901520334288800908be04e4162803b8006493c0328bba804f000c012800908be00340b9803b025e35844038027106100ee00180250012117c055803b042e31aa01dc00d007601044068181104d010601d803700560de40f2843f015601fc35e8fed05b2469201dc0dd009202a4077843d056d0096001803701ba012405480ab00560024006817306f20ad401d80530082009410b81e5008a1ae48d2812f01de09e415b82e7087201fa022c0030156002401580dd009202a401b800d02e600ec15a8041004a085c1bc8045025e35840cb404580a602ac10380dd009202a4004827905ce188406f807f02ae15ec7938f0308760ada020c02b01ba0124054803701560ad435b800302d600340b98379234a036c09740258006117c006817306f2218c151837b101a00940c086b9104e47a402c403ba24a059a01bc003000a00340b980dd00e200dc0708035009202a4055800908be06bc029802301d603cc01d883110560a8c1ad838106f60bbc39787a30bfe059c08882788077000c911800c806f0124054818b065500b60028aa88057000c002802b00520e9400682bd064e2aa45e0840701f60934923803917922dec5e981a7092a08bc2a68bd50f7e022a015c003000a00b4015403180060014015402d80060014014800d1c3a2f02015c0fb179100a600280091755009e2468836801b000c0068063004100360018165001a00240138a93080e00e492380fb020e281c59f8b5d16c2021c24d8b6516ae46bc5b34027802e017411b8164803b101c01992b6801b05940068019800a3142006c00d000617842ee8c431856005c626802b2356313c5ba90691bd6002a006c049001a006404480dd015202ac00e81e5042e084c01a818b0046009c1ff80f50899009e02480dd015200d4055843b041500760018c2b001a006402e81170112073488040199526005600184070066024c09880138092037405480ab080e00cc04a8093042e03bc1ff400d800a17845b44005800600140068013002a08a406e86970032341c8968039001e02a404c80fb00c2007408f80ed06ae08ac193888903720c4c633401d80061a5c002800d002600541148019225a0374683800f015203ec030815b080e04c415f801d056a0d4410e82f9056e446c257401d8006004c00c80050452341c07d80dd001e02a400680150d2e44b40308407006e0b4200cc003000a004c00c800d002a04bc6b08071000a08a402a800d0026005406e869702fa210c00e80728033001400c82290d2e01541104019800a0034009801501ba1a5c2c5801901520a6c01340198452006402482250132071493282f7005a012a013c00d000a08a4202858b0b66030434b8037011a03741da8013002a002407b80ef1e3a04843068203006100560018229001200a40318015054a0c3c202858b011a0d5476785b2802b000c004806302f200e404d8233045631c2009c013002a001411480dd00a6009c01d805704f60b9c0e9403b8d2e001411481af008a00341688015000a08a434b803b1fd60c646fb80050452005401d80511fd500ee34b8005045206bc02280131a8600ea009c015000a08a400680dd0d2e016c0368013008a0b440578041139901b602d8015000a08a400680dd0d2e06bc02281d500820b4202dc015000a08a434b894c802b0014114800d0d2e06bc02280151155015e16e827a802b014c06e869705da005402b80790081015e06e82ed0d2e001411480531be60b5c13d80ae802b1a5c0028229035e0054022c055006e0dc484b4015800600141148d43001e00541718055001a1a5c01d92250442169418e88428077000c06e80a9001a002403182e9033606544028840802b000c06e80a9001a002434b80af00c60ba40cd8195002a201469b884080630b44006c031000a08a400680450076350c549403b8d2e00141148053001a06bc02b80311a8600ec082405780060b0c15d81e304ae43a433b403b80060e0c0028229001a350c02286970076016c10186771d5e023402b80f11059016e002822900aa003434b9079044100ee001800504521a5c1c1800d1a86011406e805b0e3604bc6b0882d007601041a08eaf04a6074a018c003008a001404c8437046a08a40068d430062358400191e300af000c83c83688063000c02280050132))) (q (q (ReplayFast.packedGroup 5 0x2940028015012600640ab8001008600443f580788023001400d802900ee004401a80af11fa2272014c015000a006c0a3827900d60b7c03788fd00e50006003805d00ce000200cc019002a0014005804300b227d436387eb13f201fc47b814705be121c05389f2804f35e4006401b8bc2006600e801b00ba00a4003807d0032044c06286e10e06003428b80308037006c0168deb013d006e013802d00fa08b400d807d00561b8c38a804c805736840144027801e081c01c8220804b147c006401d8272005200dc265001d0056005803a801f0014055400b8092001600a800f0132006c002800b1d3e1b7c6cd801d00c21dfc020401d802a002c00d809b0049002e002801b001e026400a800b008a00dc68f804a8017002c0b9804e8017006c0058407034e009c002801b01320054003804722fa0142002c00f0132005400e8e9f0dbe009c0038d9b00360012013c01b0051007600d8deb0059006e038800f0132005400d801d1d3e018c8758064803b006c0a9800f015a02646f59265038a007200dc02508aa026400a81bf004e001c007801b0141009e0138098801f026401580150b2e006401f8deb00a601bc93281c5001e215c03d8080807f00ac0108025002a2a4c62b80168043001c010400b801600da00cc019000e00a2015c01500561bfc7308e9f0e02366c3a0803f1bd64994034403f804a3acc0a9402b804a147c0688055027208e2012c0250056026402d8027802a08d404a8a0e804b00542cb80991bd601bc0459265038a215a00dcdeb16e9005600a8025007202c401380d10a3e006c75987450e921c0c36c8055220a04e401f803a816300e4005801b8bc200da004c00905490016002801a815f00240bd407b81ba05fa001c00300f502b6004905c8153000c0de40a5800607f2051c0dd076902860018200813f00145bd409d8012000c073409b800a0a2204bc0030012028204ac00322f1024e0019200811b0374195408b8012000c1964087800600241fd4083800631e2040c0090bad01f600282bc8087000c021400d801a063203cc00d10fd01ce00689ea80df002406f406d800631da032c0091981018e0048cb680c300140048cb880b7000c0048cba80b300344f0405780062ef202ac00d031d01460028c54809b0034148404b800a2c22023c005183901160028ad8808300240028c72807b000c60b403b81ba02a201bc009000a2bfa015c0031615009e00180050bc200e45884025802a009400a8099004e04d400a8027001a00240678b5c804f000c00480050bc2018c5d54025800a000c0d9401580060094023804d002900960238007002a000c8f18b64802b) (ReplayFast.packedGroup 3 0x847f986e11a5e006422a90f5231631242a68c18802f008400d80070002007400b8ff30dc21c0c08d80250105005e0008071003600bc00b805d08aa009c1508210804f003c0388001040e017411d81b1010a057a00bc05d0002006c038802f01221b84697845521ea462c0d8854d0421004e05180118042004c02d80070036000400980970022002600480170033000400e851f004e023a009c0070002006c008806700261e9405440138002006c1f6892908aa022a008c00f000a00540c5805f00e204b415f400781120006038800700022a82003c00f000a005400580331a0e084c09b8013018e0232000c153000e)) (q (ReplayFast.packedGroup 2 0xd48928ad505b6082c03a81af1be6008c12380eb00050006000801b0042003c004805d0226003404e816516ae2d9400f820716cd0036010808700010026006805d000e006c0108008801b006c0008ff30dbe1b843a18703002e00346968056801b01c4010801d00da00f428d800c802f005c000801b00e2) (ReplayFast.packedGroup 1 0xa000401a800700060442003c00f0026017a001c00f0016004400a80210036001400980070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26293 : (runProg 6 (evenMask 217) (s26293,get4 s26293 0) p26293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h72 h74 h85 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6217 u10 10) u52 52) u74 74) u116 116)
  have u89 := (R (R (R (R Z6218 u10 10) u52 52) u74 74) u116 116)
  have u59 := (R (R (R (R Z6219 u10 10) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R Z6220 u10 10) u52 52) u74 74) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,(R Z5771 u36 36),Z1026,Z1026⟩,⟨(R u104 (R u101 Z1932 101) 104),Z7365,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z193 u72 72),(R (R Z4851 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1190 85),Z6871,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2227 44),Z7558,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z670 u69 69),Z5022,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1500,Z7004,Z1500,Z1500⟩,Z2421,Z3471⟩,⟨⟨Z789,Z5372,Z789,Z789⟩,⟨Z1623,(R (R Z7229 u10 10) u74 74),Z1623,Z1623⟩,(R u37 Z2708 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4748 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6714 u10 10) u74 74),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7428,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3091⟩,⟨⟨(R Z323 u8 8),(R (R Z4873 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u120 Z1242 120),(R (R Z6912 u10 10) u74 74),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2310 101),(R (R Z7683 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z706,Z5089,Z706,Z706⟩,⟨Z1517,(R (R Z7047 u10 10) u74 74),Z1517,Z1517⟩,Z2451,Z3570⟩,⟨⟨Z819,Z5406,Z819,Z819⟩,⟨Z1657,(R (R Z7251 u10 10) u74 74),Z1657,Z1657⟩,(R Z2778 u38 38),Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4776 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1123 85),(R (R Z6755 u10 10) u74 74),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z7459,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),Z4914,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z6936,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R (R Z7759 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3306⟩,⟨⟨Z733,Z5158,Z733,Z733⟩,⟨Z1539,(R (R Z7174 u10 10) u74 74),Z1539,Z1539⟩,(R u121 Z2523 121),Z3633⟩,⟨⟨Z908,Z5482,Z908,Z908⟩,⟨Z1760,(R (R Z7282 u10 10) u74 74),Z1760,Z1760⟩,(R Z2830 u56 56),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,Z6803,Z1141,Z1141⟩,⟨(R (R Z2166 u74 74) u108 108),Z7509,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3194⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨(R u91 Z1426 91),Z6977,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,(R (R Z7838 u52 52) u116 116),Z2378,Z2378⟩,Z3376⟩,⟨⟨Z766,Z5337,Z766,Z766⟩,⟨(R u27 Z1570 27),(R (R Z7197 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2589 u116 116),Z3729⟩,⟨⟨(R u91 Z967 91),(R Z5708 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7316 u52 52) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u120 (R u104 Z2899 104) 120),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4734 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1036,Z5790,Z1036,Z1036⟩,⟨(R u101 Z1936 101),Z7386,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z247,(R (R Z4857 u8 8) u72 72),Z247,Z247⟩,⟨Z1201,(R (R Z6878 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u44 Z2235 44),Z7640,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3247⟩,⟨⟨Z675,Z5030,Z675,Z675⟩,⟨Z1504,Z7008,Z1504,Z1504⟩,Z2431,Z3508⟩,⟨⟨(R Z798 u8 8),Z5382,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1635,(R (R Z7235 u10 10) u74 74),Z1635,Z1635⟩,(R u101 Z2734 101),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4755 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z6725,Z1095,Z1095⟩,⟨(R u101 Z1995 101),Z7438,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4880 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1344,(R (R Z6916 u10 10) u74 74),Z1344,Z1344⟩,⟨(R u101 Z2317 101),Z7696,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨Z713,Z5100,Z713,Z713⟩,⟨Z1526,Z7072,Z1526,Z1526⟩,Z2465,Z3577⟩,⟨⟨(R Z828 u72 72),Z5415,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7255 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2784,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4784 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1127 85),(R (R Z6761 u10 10) u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2102 121),Z7480,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3172⟩,⟨⟨(R u91 Z557 91),Z4931,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z6943,Z1394,Z1394⟩,⟨Z2356,(R (R Z7783 u52 52) u116 116),Z2356,Z2356⟩,(R u120 Z3310 120)⟩,⟨⟨Z747,Z5176,Z747,Z747⟩,⟨Z1543,(R (R Z7179 u10 10) u74 74),Z1543,Z1543⟩,Z2541,Z3641⟩,⟨⟨Z922,Z5496,Z922,Z922⟩,⟨(R Z1788 u36 36),(R (R Z7286 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u120 Z2836 120),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4807 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1167,Z6824,Z1167,Z1167⟩,⟨(R u44 Z2172 44),(R (R Z7518 u52 52) u116 116),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3201⟩,⟨⟨Z643,Z4960,Z643,Z643⟩,⟨(R u91 Z1430 91),Z6981,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R (R Z7844 u52 52) u116 116),Z2382,Z2382⟩,Z3384⟩,⟨⟨Z772,Z5346,Z772,Z772⟩,⟨(R u91 Z1585 91),(R (R Z7201 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2594,Z3746⟩,⟨⟨(R u91 Z979 91),Z5717,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7339 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2915 57),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4738 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u116 116),Z5800,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1940 101),(R (R Z7392 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6901 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7656 u52 52) u116 116),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3260 u123 123)⟩,⟨⟨Z685,Z5040,Z685,Z685⟩,⟨Z1508,Z7026,Z1508,Z1508⟩,Z2435,Z3545⟩,⟨⟨(R Z803 u8 8),Z5392,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1646,(R (R Z7239 u10 10) u74 74),Z1646,Z1646⟩,(R u101 (R u85 Z2742 85) 101),Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4759 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,Z6729,Z1109,Z1109⟩,⟨(R u101 Z1999 101),Z7447,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4887 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1355 u89 89),Z6922,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2329,Z7721,Z2329,Z2329⟩,Z3294⟩,⟨⟨(R Z720 u74 74),Z5125,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1530,Z7132,Z1530,Z1530⟩,(R u104 Z2475 104),Z3596⟩,⟨⟨(R u65 Z866 65),Z5432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,(R (R (R (R Z7261 u10 10) u52 52) u74 74) u116 116),Z1712,Z1712⟩,(R u120 Z2794 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4790 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1131 85),(R (R Z6775 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2117,(R (R Z7485 u52 52) u116 116),Z2117,Z2117⟩,Z3178⟩,⟨⟨(R u44 Z583 44),Z4941,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1399 27),Z6949,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,(R (R Z7787 u52 52) u116 116),Z2365,Z2365⟩,Z3351⟩,⟨⟨Z755,Z5192,Z755,Z755⟩,⟨Z1548,(R (R Z7185 u10 10) u74 74),Z1548,Z1548⟩,Z2573,Z3647⟩,⟨⟨Z930,Z5601,Z930,Z930⟩,⟨Z1813,(R (R Z7290 u10 10) u74 74),Z1813,Z1813⟩,(R u120 Z2841 120),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4817 u8 8) u72 72),Z181,Z181⟩,⟨(R u85 Z1176 85),(R (R Z6844 u52 52) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2209,Z7528,Z2209,Z2209⟩,Z3205⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨(R (R Z1469 u21 21) u25 25),Z6989,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2398,(R (R Z7850 u52 52) u116 116),Z2398,Z2398⟩,Z3390⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨(R u91 Z1592 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2632,Z3752⟩,⟨⟨Z992,Z5737,Z992,Z992⟩,⟨(R u101 Z1892 101),Z7351,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121),(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4742 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1077 85),Z5822,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1971 37),Z7406,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z298 u69 69),(R (R Z4868 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u120 Z1234 120),(R (R Z6906 u10 10) u74 74),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z2285 37),(R (R Z7678 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3265⟩,⟨⟨Z699,Z5066,Z699,Z699⟩,⟨Z1513,(R (R Z7031 u52 52) u116 116),Z1513,Z1513⟩,(R u44 Z2441 44),Z3563⟩,⟨⟨Z810,Z5398,Z810,Z810⟩,⟨Z1653,(R (R Z7245 u10 10) u74 74),Z1653,Z1653⟩,Z2771,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4766 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z6750 u10 10) u74 74),Z1113,Z1113⟩,⟨(R u104 Z2048 104),Z7451,(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4902 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6929,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2342,Z7740,Z2342,Z2342⟩,Z3302⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨Z1534,(R (R Z7163 u52 52) u116 116),Z1534,Z1534⟩,(R Z2484 u108 108),Z3615⟩,⟨⟨Z896,Z5462,Z896,Z896⟩,⟨(R Z1737 u38 38),(R (R Z7278 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2819,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4796 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z6796,Z1137,Z1137⟩,⟨Z2148,Z7502,Z2148,Z2148⟩,Z3184⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4945,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),Z6958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,(R (R Z7793 u52 52) u116 116),Z2371,Z2371⟩,Z3359⟩,⟨⟨Z760,Z5321,Z760,Z760⟩,⟨Z1552,(R (R Z7190 u10 10) u74 74),Z1552,Z1552⟩,Z2585,Z3665⟩,⟨⟨Z934,Z5656,Z934,Z934⟩,⟨(R u104 Z1845 104),Z7301,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2858,Z4096⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4838 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,Z6853,Z1182,Z1182⟩,⟨(R (R Z2220 u108 108) u123 123),Z7554,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3209⟩,⟨⟨(R Z665 u69 69),(R Z5013 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),(R (R Z6997 u52 52) u116 116),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2406,Z3446⟩,⟨⟨Z781,Z5365,Z781,Z781⟩,⟨Z1606,(R (R Z7213 u10 10) u74 74),Z1606,Z1606⟩,(R (R Z2644 u116 116) u123 123),Z3757⟩,⟨⟨(R Z1013 u52 52),(R Z5758 u36 36),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1898 101),(R (R Z7358 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R Z5772 u36 36),Z1027,Z1027⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z7366 u52 52) u116 116),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4852 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R (R Z6874 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u44 Z2229 44),(R (R Z7562 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3234 u59 59)⟩,⟨⟨Z671,Z5023,Z671,Z671⟩,⟨Z1501,(R (R Z7005 u52 52) u116 116),Z1501,Z1501⟩,Z2424,Z3472⟩,⟨⟨Z790,(R Z5379 u36 36),Z790,Z790⟩,⟨Z1626,(R (R Z7232 u10 10) u74 74),Z1626,Z1626⟩,(R u37 Z2712 37),Z3811⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4749 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6715,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7429,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z324 u8 8),(R (R Z4874 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1248 u72 72),(R (R (R (R Z6913 u10 10) u52 52) u74 74) u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2311 101),Z7691,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨Z707,Z5090,Z707,Z707⟩,⟨Z1518,(R (R (R (R Z7049 u10 10) u52 52) u74 74) u116 116),Z1518,Z1518⟩,(R u44 Z2454 44),Z3572⟩,⟨⟨(R Z824 u72 72),Z5407,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1658,(R (R Z7252 u10 10) u74 74),Z1658,Z1658⟩,(R (R Z2779 u38 38) u56 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4777 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1124 85),(R (R Z6758 u10 10) u74 74),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2093 121),(R (R Z7475 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),Z4922,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z6940,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z7763 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u120 Z3307 120)⟩,⟨⟨Z735,Z5163,Z735,Z735⟩,⟨Z1540,(R (R Z7176 u10 10) u74 74),Z1540,Z1540⟩,(R u121 Z2525 121),Z3635⟩,⟨⟨Z913,Z5485,Z913,Z913⟩,⟨Z1761,(R (R (R (R Z7283 u10 10) u52 52) u74 74) u116 116),Z1761,Z1761⟩,(R Z2831 u56 56),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4804 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1147,Z6804,Z1147,Z1147⟩,⟨(R (R Z2167 u74 74) u108 108),Z7510,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3196⟩,⟨⟨Z639,Z4957,Z639,Z639⟩,⟨(R u91 Z1427 91),(R (R Z6978 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R (R Z7839 u52 52) u116 116),Z2379,Z2379⟩,Z3378⟩,⟨⟨Z768,Z5338,Z768,Z768⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7198 u10 10) u52 52) u74 74) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2590 u116 116),Z3742⟩,⟨⟨(R u91 Z971 91),(R Z5709 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z7333,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 (R u104 Z2901 104) 120),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4735 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u116 116),Z5793,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1937 101),Z7387,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4858 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,(R (R Z6879 u52 52) u116 116),Z1202,Z1202⟩,⟨(R u44 Z2236 44),Z7647,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3257⟩,⟨⟨Z679,Z5033,Z679,Z679⟩,⟨Z1505,(R (R Z7023 u52 52) u116 116),Z1505,Z1505⟩,Z2432,Z3510⟩,⟨⟨(R Z799 u8 8),Z5383,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1642,(R (R Z7236 u10 10) u74 74),Z1642,Z1642⟩,(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4756 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,Z6726,Z1106,Z1106⟩,⟨(R u101 Z1996 101),(R (R Z7440 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4882 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1346,Z6917,Z1346,Z1346⟩,⟨(R u101 Z2320 101),(R (R Z7701 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩,⟨⟨Z717,Z5106,Z717,Z717⟩,⟨Z1527,(R (R Z7078 u52 52) u116 116),Z1527,Z1527⟩,(R u104 Z2469 104),Z3589⟩,⟨⟨(R Z829 u72 72),Z5416,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7256 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2790 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4787 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1128 85),(R (R Z6762 u10 10) u74 74),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2106 121),Z7481,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3173⟩,⟨⟨(R u91 Z558 91),Z4937,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z6944,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,Z7784,Z2359,Z2359⟩,Z3313⟩,⟨⟨Z751,Z5177,Z751,Z751⟩,⟨Z1544,(R (R Z7182 u10 10) u74 74),Z1544,Z1544⟩,Z2558,Z3642⟩,⟨⟨Z925,Z5587,Z925,Z925⟩,⟨Z1799,(R (R (R (R Z7287 u10 10) u52 52) u74 74) u116 116),Z1799,Z1799⟩,(R u120 Z2837 120),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4810 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1168,(R (R Z6825 u52 52) u116 116),Z1168,Z1168⟩,⟨(R u44 Z2175 44),Z7519,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3202⟩,⟨⟨Z645,Z4963,Z645,Z645⟩,⟨Z1446,Z6982,Z1446,Z1446⟩,⟨Z2388,(R (R Z7845 u52 52) u116 116),Z2388,Z2388⟩,Z3385⟩,⟨⟨Z773,Z5350,Z773,Z773⟩,⟨(R u91 Z1586 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2606,Z3747⟩,⟨⟨(R u91 Z980 91),Z5719,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),Z7341,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4739 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1069 85),Z5805,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1941 101),(R (R Z7394 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6902 u10 10) u74 74),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2276,(R (R Z7674 u52 52) u116 116),Z2276,Z2276⟩,(R Z3262 u123 123)⟩,⟨⟨Z686,Z5041,Z686,Z686⟩,⟨Z1509,(R (R Z7027 u52 52) u116 116),Z1509,Z1509⟩,(R u44 Z2436 44),Z3546⟩,⟨⟨Z804,Z5394,Z804,Z804⟩,⟨Z1648,(R (R Z7242 u10 10) u74 74),Z1648,Z1648⟩,(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4761 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,(R (R Z6744 u52 52) u116 116),Z1110,Z1110⟩,⟨(R u101 Z2000 101),Z7448,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z4888 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6926,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2333,(R (R Z7728 u52 52) u116 116),Z2333,Z2333⟩,(R u120 Z3295 120)⟩,⟨⟨Z721,Z5127,Z721,Z721⟩,⟨Z1531,(R (R Z7133 u52 52) u116 116),Z1531,Z1531⟩,(R u104 Z2476 104),Z3603⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5441,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7262 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2804,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4791 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z6777,Z1132,Z1132⟩,⟨(R u44 Z2119 44),Z7486,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3180⟩,⟨⟨Z596,(R Z4942 u36 36),Z596,Z596⟩,⟨(R u27 Z1401 27),Z6953,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2366,Z7788,Z2366,Z2366⟩,Z3352⟩,⟨⟨Z757,Z5261,Z757,Z757⟩,⟨Z1549,(R (R Z7186 u10 10) u74 74),Z1549,Z1549⟩,Z2574,Z3651⟩,⟨⟨Z931,Z5606,Z931,Z931⟩,⟨Z1814,(R (R Z7291 u10 10) u74 74),Z1814,Z1814⟩,(R u120 Z2842 120),Z4080⟩⟩,⟨⟨⟨Z182,(R (R Z4826 u8 8) u72 72),Z182,Z182⟩,⟨(R u85 Z1177 85),Z6846,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2214,Z7530,Z2214,Z2214⟩,Z3206⟩,⟨⟨Z656,Z5010,Z656,Z656⟩,⟨(R Z1470 u25 25),Z6992,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2401,(R (R Z7851 u52 52) u116 116),Z2401,Z2401⟩,Z3441⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨(R u91 Z1596 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2639,Z3753⟩,⟨⟨Z1001,(R Z5753 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1894 101),Z7353,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2939 121),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4743 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1081 85),Z5850,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1972 37),(R (R Z7407 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z300,(R (R Z4869 u8 8) u72 72),Z300,Z300⟩,⟨(R u120 Z1236 120),(R (R Z6907 u10 10) u74 74),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2291 37),Z7679,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨Z700,Z5081,Z700,Z700⟩,⟨Z1514,(R (R Z7032 u52 52) u116 116),Z1514,Z1514⟩,(R u44 Z2442 44),Z3564⟩,⟨⟨Z813,Z5400,Z813,Z813⟩,⟨Z1654,(R (R Z7246 u10 10) u74 74),Z1654,Z1654⟩,(R (R Z2774 u38 38) u56 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4767 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z6752 u10 10) u74 74),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2049 104) 120),Z7452,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4903 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z6932,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,(R (R Z7755 u52 52) u116 116),Z2345,Z2345⟩,Z3303⟩,⟨⟨Z726,(R Z5148 u36 36),Z726,Z726⟩,⟨Z1535,(R (R Z7167 u52 52) u116 116),Z1535,Z1535⟩,(R u57 Z2490 57),Z3619⟩,⟨⟨Z898,Z5473,Z898,Z898⟩,⟨Z1752,(R (R (R (R Z7279 u10 10) u52 52) u74 74) u116 116),Z1752,Z1752⟩,Z2824,(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4797 u8 8) u72 72),Z139,Z139⟩,⟨Z1138,Z6800,Z1138,Z1138⟩,⟨Z2160,Z7503,Z2160,Z2160⟩,Z3187⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4946,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z6972,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,(R (R Z7833 u52 52) u116 116),Z2374,Z2374⟩,Z3372⟩,⟨⟨Z761,Z5325,Z761,Z761⟩,⟨(R u27 Z1554 27),(R (R Z7191 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2586,Z3666⟩,⟨⟨Z935,Z5661,Z935,Z935⟩,⟨Z1848,(R (R Z7303 u52 52) u116 116),Z1848,Z1848⟩,(R u120 (R u104 Z2888 104) 120),Z4112⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4847 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,Z6854,Z1184,Z1184⟩,⟨(R (R Z2221 u108 108) u123 123),Z7555,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3210⟩,⟨⟨(R Z666 u69 69),(R Z5014 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1487 85),Z6998,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2412,Z3463⟩,⟨⟨Z783,Z5366,Z783,Z783⟩,⟨Z1620,(R (R Z7214 u10 10) u74 74),Z1620,Z1620⟩,(R (R Z2645 u116 116) u123 123),Z3780⟩,⟨⟨(R Z1014 u52 52),(R Z5761 u36 36),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1899 101),Z7359,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2946,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4724,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1029,(R Z5773 u36 36),Z1029,Z1029⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z7384 u52 52) u116 116),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4853 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,Z6875,Z1194,Z1194⟩,⟨(R u44 Z2230 44),(R (R Z7563 u52 52) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3240⟩,⟨⟨Z673,Z5026,Z673,Z673⟩,⟨Z1502,Z7006,Z1502,Z1502⟩,Z2429,Z3491⟩,⟨⟨Z793,(R Z5380 u36 36),Z793,Z793⟩,⟨Z1629,(R (R Z7233 u10 10) u74 74),Z1629,Z1629⟩,(R u37 Z2714 37),Z3813⟩⟩,⟨⟨⟨Z35,(R (R Z4750 u8 8) u72 72),Z35,Z35⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6717,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7430 u52 52) u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z326,(R (R Z4875 u8 8) u72 72),Z326,Z326⟩,⟨(R Z1329 u25 25),(R (R Z6914 u10 10) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2313 101),(R (R Z7693 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩,⟨⟨Z711,Z5091,Z711,Z711⟩,⟨Z1519,(R (R Z7051 u10 10) u74 74),Z1519,Z1519⟩,(R u104 Z2463 104),Z3574⟩,⟨⟨(R Z825 u72 72),Z5409,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7253 u10 10) u52 52) u74 74) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u120 Z2780 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4778 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1125 85),(R (R Z6759 u10 10) u74 74),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2096 121),Z7476,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),Z4926,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z6941,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z7764 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u120 Z3308 120)⟩,⟨⟨Z739,Z5165,Z739,Z739⟩,⟨Z1541,(R (R Z7177 u10 10) u74 74),Z1541,Z1541⟩,(R u121 Z2529 121),Z3637⟩,⟨⟨Z914,Z5488,Z914,Z914⟩,⟨Z1763,(R (R Z7284 u10 10) u74 74),Z1763,Z1763⟩,(R u120 Z2833 120),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4805 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1148,Z6820,Z1148,Z1148⟩,⟨(R (R Z2169 u74 74) u108 108),Z7512,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3198⟩,⟨⟨Z640,Z4958,Z640,Z640⟩,⟨(R u91 Z1428 91),Z6979,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,Z7841,Z2380,Z2380⟩,Z3380⟩,⟨⟨Z770,Z5344,Z770,Z770⟩,⟨(R u91 Z1580 91),(R (R Z7199 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2591 u116 116),Z3743⟩,⟨⟨(R u91 Z973 91),(R Z5710 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z7337,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 (R u104 Z2905 104) 120),(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4736 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1038 u116 116),Z5796,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1938 101),(R (R Z7388 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1212,(R (R Z6880 u52 52) u116 116),Z1212,Z1212⟩,⟨(R u44 Z2239 44),(R (R Z7648 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3258 u123 123)⟩,⟨⟨Z680,Z5036,Z680,Z680⟩,⟨Z1506,Z7024,Z1506,Z1506⟩,Z2433,Z3512⟩,⟨⟨(R Z801 u8 8),Z5387,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1644,(R (R Z7237 u10 10) u74 74),Z1644,Z1644⟩,(R u101 Z2738 101),Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4757 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z6727 u52 52) u116 116),Z1107,Z1107⟩,⟨(R u101 Z1997 101),Z7441,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4883 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1351,Z6920,Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R (R Z7719 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3291⟩,⟨⟨(R Z718 u74 74),Z5115,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1528,(R (R Z7091 u52 52) u116 116),Z1528,Z1528⟩,(R u104 Z2470 104),Z3591⟩,⟨⟨Z830,Z5417,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7259 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2792 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4788 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1129 85),(R (R Z6763 u10 10) u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2109 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3174⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨(R u27 Z1396 27),Z6947,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z7785,Z2361,Z2361⟩,Z3322⟩,⟨⟨Z752,Z5190,Z752,Z752⟩,⟨Z1546,(R (R Z7183 u10 10) u74 74),Z1546,Z1546⟩,Z2560,Z3644⟩,⟨⟨Z926,Z5591,Z926,Z926⟩,⟨Z1811,(R (R (R (R Z7288 u10 10) u52 52) u74 74) u116 116),Z1811,Z1811⟩,(R u120 Z2839 120),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4811 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1170 u21 21),Z6827,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2179 44),Z7520,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3203⟩,⟨⟨Z647,Z4964,Z647,Z647⟩,⟨Z1447,Z6986,Z1447,Z1447⟩,⟨Z2389,Z7846,Z2389,Z2389⟩,Z3386⟩,⟨⟨Z774,Z5355,Z774,Z774⟩,⟨(R u91 Z1590 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2616 u52 52) u59 59),Z3749⟩,⟨⟨(R u91 Z982 91),Z5735,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),Z7347,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2931 121),(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4740 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),Z5817,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1969 37),Z7400,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u120 Z1231 120),(R (R Z6903 u10 10) u74 74),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z2278 37),Z7675,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3263 u123 123)⟩,⟨⟨Z687,Z5056,Z687,Z687⟩,⟨Z1511,Z7028,Z1511,Z1511⟩,Z2438,Z3550⟩,⟨⟨Z806,Z5396,Z806,Z806⟩,⟨Z1649,(R (R Z7243 u10 10) u74 74),Z1649,Z1649⟩,(R u101 (R u85 Z2746 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4762 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z6748 u10 10) u74 74),Z1111,Z1111⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z7449 u52 52) u116 116),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4891 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6927,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2339,Z7735,Z2339,Z2339⟩,(R u120 Z3299 120)⟩,⟨⟨(R Z722 u74 74),Z5136,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1532,Z7139,Z1532,Z1532⟩,Z2477,Z3613⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5443,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7263 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2806,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4792 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z6794,Z1133,Z1133⟩,⟨(R u44 Z2128 44),Z7488,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3181⟩,⟨⟨Z608,Z4943,Z608,Z608⟩,⟨(R u27 Z1402 27),(R (R Z6955 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,(R (R Z7791 u52 52) u116 116),Z2367,Z2367⟩,Z3353⟩,⟨⟨Z758,(R Z5317 u36 36),Z758,Z758⟩,⟨Z1550,(R (R Z7187 u10 10) u74 74),Z1550,Z1550⟩,Z2577,Z3661⟩,⟨⟨Z932,Z5625,Z932,Z932⟩,⟨Z1815,(R (R Z7292 u10 10) u74 74),Z1815,Z1815⟩,Z2845,Z4088⟩⟩,⟨⟨⟨Z187,(R (R Z4827 u8 8) u72 72),Z187,Z187⟩,⟨(R u85 Z1178 85),Z6850,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7535 u52 52) u116 116),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3207⟩,⟨⟨Z657,Z5011,Z657,Z657⟩,⟨(R u85 Z1475 85),Z6995,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2403,Z3443⟩,⟨⟨Z778,Z5361,Z778,Z778⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7211 u10 10) u52 52) u74 74) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2641 u116 116) u123 123),Z3754⟩,⟨⟨Z1003,(R Z5754 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1895 101),Z7356,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2940 121),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1083 85),Z5851,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1973 37),Z7410,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z321 u8 8),(R (R Z4870 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1238,(R (R Z6908 u10 10) u74 74),Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z7680,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨Z701,Z5082,Z701,Z701⟩,⟨Z1515,(R (R Z7033 u52 52) u116 116),Z1515,Z1515⟩,(R u44 Z2447 44),Z3566⟩,⟨⟨Z815,Z5401,Z815,Z815⟩,⟨Z1655,(R (R Z7247 u10 10) u74 74),Z1655,Z1655⟩,(R (R Z2776 u38 38) u56 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4773 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R Z6753 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z7457 u52 52) u116 116),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),Z4904,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z6934,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z7756,Z2348,Z2348⟩,(R u120 Z3304 120)⟩,⟨⟨Z728,(R Z5149 u36 36),Z728,Z728⟩,⟨Z1536,(R (R Z7169 u52 52) u116 116),Z1536,Z1536⟩,(R u121 Z2516 121),Z3620⟩,⟨⟨Z901,Z5474,Z901,Z901⟩,⟨Z1755,(R (R Z7280 u10 10) u74 74),Z1755,Z1755⟩,(R Z2827 u56 56),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4800 u8 8) u72 72),Z141,Z141⟩,⟨Z1139,Z6801,Z1139,Z1139⟩,⟨(R Z2164 u108 108),Z7506,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3192⟩,⟨⟨(R Z616 u108 108),Z4950,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1424 91),Z6973,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,Z7834,Z2376,Z2376⟩,Z3373⟩,⟨⟨Z764,Z5332,Z764,Z764⟩,⟨(R u27 Z1560 27),(R (R Z7192 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2587,Z3668⟩,⟨⟨(R u27 Z941 27),Z5680,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1851 104),Z7310,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u120 (R u104 Z2893 104) 120),Z4288⟩⟩,⟨⟨⟨Z191,(R (R (R Z4849 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R u85 Z1186 85),Z6869,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2224 44),Z7556,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3211⟩,⟨⟨(R Z668 u69 69),(R Z5018 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1493 85),Z6999,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2415,Z3469⟩,⟨⟨Z784,Z5367,Z784,Z784⟩,⟨Z1621,(R (R Z7227 u10 10) u74 74),Z1621,Z1621⟩,Z2700,Z3786⟩,⟨⟨Z1016,(R Z5765 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1901 101),Z7360,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57),Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4733 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,Z5789,Z1032,Z1032⟩,⟨(R u104 (R u101 Z1935 101) 104),Z7385,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4856 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1199,Z6876,Z1199,Z1199⟩,⟨(R u44 Z2233 44),Z7633,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3245⟩,⟨⟨Z674,Z5029,Z674,Z674⟩,⟨Z1503,Z7007,Z1503,Z1503⟩,Z2430,Z3495⟩,⟨⟨Z796,(R Z5381 u36 36),Z796,Z796⟩,⟨Z1634,(R (R (R (R Z7234 u10 10) u52 52) u74 74) u116 116),Z1634,Z1634⟩,(R u101 Z2732 101),Z3814⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4753 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6720,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7434,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z343,(R (R Z4876 u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6915 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2316 101),Z7694,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩,⟨⟨Z712,Z5093,Z712,Z712⟩,⟨Z1520,Z7058,Z1520,Z1520⟩,Z2464,Z3575⟩,⟨⟨(R Z827 u72 72),Z5410,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7254 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u120 Z2781 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4783 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1126 85),(R (R (R (R Z6760 u10 10) u52 52) u74 74) u116 116),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2100 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158⟩,⟨⟨(R u91 Z555 91),Z4930,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6942 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2355 u38 38),(R (R Z7765 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3309⟩,⟨⟨Z742,Z5175,Z742,Z742⟩,⟨Z1542,(R (R Z7178 u10 10) u74 74),Z1542,Z1542⟩,Z2537,Z3639⟩,⟨⟨Z918,Z5491,Z918,Z918⟩,⟨(R Z1787 u36 36),(R (R Z7285 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u120 Z2834 120),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4806 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1158,Z6823,Z1158,Z1158⟩,⟨Z2170,Z7516,Z2170,Z2170⟩,Z3200⟩,⟨⟨Z642,Z4959,Z642,Z642⟩,⟨(R u91 Z1429 91),Z6980,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,(R (R Z7843 u52 52) u116 116),Z2381,Z2381⟩,Z3382⟩,⟨⟨Z771,Z5345,Z771,Z771⟩,⟨(R u91 Z1584 91),(R (R Z7200 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2593 u116 116),Z3745⟩,⟨⟨(R u91 Z977 91),(R Z5714 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z7338,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 (R Z2907 u116 116) 120),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4737 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),Z5799,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1939 101),Z7390,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6881,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2242 44),Z7654,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3259 u123 123)⟩,⟨⟨Z681,Z5039,Z681,Z681⟩,⟨Z1507,Z7025,Z1507,Z1507⟩,Z2434,Z3539⟩,⟨⟨(R Z802 u8 8),Z5390,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1645,(R (R Z7238 u10 10) u74 74),Z1645,Z1645⟩,(R u101 Z2740 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z6728,Z1108,Z1108⟩,⟨(R u101 Z1998 101),Z7444,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z352 u69 69),(R (R Z4886 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6921,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2325,Z7720,Z2325,Z2325⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z719 u74 74),Z5116,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1529,(R (R Z7114 u52 52) u116 116),Z1529,Z1529⟩,Z2471,Z3593⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5431,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7260 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2793 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1130 85),Z6767,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2112,(R (R Z7484 u52 52) u116 116),Z2112,Z2112⟩,Z3177⟩,⟨⟨(R u44 Z574 44),Z4940,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),Z6948,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,Z7786,Z2362,Z2362⟩,Z3339⟩,⟨⟨Z754,Z5191,Z754,Z754⟩,⟨Z1547,(R (R (R (R Z7184 u10 10) u52 52) u74 74) u116 116),Z1547,Z1547⟩,(R Z2563 u52 52),Z3645⟩,⟨⟨Z929,Z5596,Z929,Z929⟩,⟨Z1812,(R (R (R (R Z7289 u10 10) u52 52) u74 74) u116 116),Z1812,Z1812⟩,(R u120 Z2840 120),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4812 u8 8) u72 72),Z176,Z176⟩,⟨(R u85 Z1175 85),(R (R Z6835 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2207,Z7525,Z2207,Z2207⟩,Z3204⟩,⟨⟨Z648,Z4984,Z648,Z648⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z6988 u52 52) u116 116),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨Z2392,(R (R Z7849 u52 52) u116 116),Z2392,Z2392⟩,Z3388⟩,⟨⟨Z775,Z5356,Z775,Z775⟩,⟨(R u91 Z1591 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2618 u52 52) u59 59),Z3750⟩,⟨⟨Z989,Z5736,Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R Z7349 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2932 121),(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1072 85),Z5820,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1970 37),Z7405,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1232,(R (R Z6905 u10 10) u74 74),Z1232,Z1232⟩,⟨(R u37 Z2284 37),Z7676,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3264⟩,⟨⟨Z691,Z5062,Z691,Z691⟩,⟨Z1512,Z7029,Z1512,Z1512⟩,Z2439,Z3551⟩,⟨⟨Z809,Z5397,Z809,Z809⟩,⟨Z1651,(R (R (R (R Z7244 u10 10) u52 52) u74 74) u116 116),Z1651,Z1651⟩,Z2753,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4765 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R (R Z6749 u10 10) u74 74),Z1112,Z1112⟩,⟨(R u120 (R u104 Z2045 104) 120),Z7450,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4901 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6928 u52 52) u116 116),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2341,(R (R Z7737 u52 52) u116 116),Z2341,Z2341⟩,(R u120 Z3301 120)⟩,⟨⟨(R Z723 u74 74),Z5141,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1533,(R (R Z7141 u52 52) u116 116),Z1533,Z1533⟩,(R u104 Z2481 104),Z3614⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7264 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2817,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4793 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,Z6795,Z1135,Z1135⟩,⟨(R u44 Z2131 44),Z7501,(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3182⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4944,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z6956,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,(R (R Z7792 u52 52) u116 116),Z2368,Z2368⟩,Z3357⟩,⟨⟨Z759,Z5319,Z759,Z759⟩,⟨Z1551,(R (R Z7188 u10 10) u74 74),Z1551,Z1551⟩,Z2584,Z3663⟩,⟨⟨Z933,Z5636,Z933,Z933⟩,⟨Z1817,Z7296,Z1817,Z1817⟩,Z2847,Z4092⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4836 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,(R (R Z6852 u52 52) u116 116),Z1180,Z1180⟩,⟨(R (R Z2219 u108 108) u123 123),Z7552,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3208⟩,⟨⟨Z660,(R Z5012 u36 36),Z660,Z660⟩,⟨(R u85 Z1481 85),Z6996,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2404,Z3445⟩,⟨⟨Z780,(R Z5363 u36 36),Z780,Z780⟩,⟨(R u91 Z1598 91),(R (R Z7212 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2642 u116 116) u123 123),Z3756⟩,⟨⟨(R Z1011 u52 52),(R Z5755 u36 36),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1896 101),Z7357,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5852,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z7424,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z322 u8 8),(R (R Z4871 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u120 Z1240 120),(R (R Z6911 u10 10) u74 74),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z2307 101),(R (R Z7682 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z705,Z5085,Z705,Z705⟩,⟨Z1516,(R (R Z7041 u10 10) u74 74),Z1516,Z1516⟩,(R u44 Z2448 44),Z3568⟩,⟨⟨Z816,Z5402,Z816,Z816⟩,⟨Z1656,(R (R Z7248 u10 10) u74 74),Z1656,Z1656⟩,(R (R Z2777 u38 38) u56 56),Z3854⟩⟩,⟨⟨⟨Z88,(R (R (R Z4774 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R u85 Z1122 85),(R (R Z6754 u10 10) u74 74),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z7458,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),Z4910,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z6935,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z7758,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u120 Z3305 120)⟩,⟨⟨Z729,(R Z5150 u36 36),Z729,Z729⟩,⟨Z1537,(R (R Z7173 u10 10) u74 74),Z1537,Z1537⟩,(R u121 Z2519 121),Z3632⟩,⟨⟨Z906,Z5478,Z906,Z906⟩,⟨Z1759,(R (R Z7281 u10 10) u74 74),Z1759,Z1759⟩,(R Z2829 u56 56),(R (R Z3989 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z4802 u8 8) u72 72),Z149,Z149⟩,⟨Z1140,(R (R Z6802 u52 52) u116 116),Z1140,Z1140⟩,⟨(R (R Z2165 u74 74) u108 108),Z7507,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3193⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4951,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),Z6976,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,(R (R Z7837 u52 52) u116 116),Z2377,Z2377⟩,Z3375⟩,⟨⟨Z765,Z5333,Z765,Z765⟩,⟨(R u27 Z1566 27),(R (R Z7196 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2588 u116 116),Z3670⟩,⟨⟨(R u27 Z945 27),Z5691,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1857 104),Z7315,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u120 (R u104 Z2895 104) 120),Z4308⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4850 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1188 85),(R (R Z6870 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2226 44),(R (R Z7557 u52 52) u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3219⟩,⟨⟨(R Z669 u69 69),Z5021,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1496 u89 89),Z7000,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2418,Z3470⟩,⟨⟨Z787,Z5371,Z787,Z787⟩,⟨Z1622,(R (R Z7228 u10 10) u74 74),Z1622,Z1622⟩,(R u37 Z2703 37),Z3789⟩,⟨⟨Z1021,(R Z5767 u36 36),Z1021,Z1021⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7361,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2948 57),Z4664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26293 ok26293)
