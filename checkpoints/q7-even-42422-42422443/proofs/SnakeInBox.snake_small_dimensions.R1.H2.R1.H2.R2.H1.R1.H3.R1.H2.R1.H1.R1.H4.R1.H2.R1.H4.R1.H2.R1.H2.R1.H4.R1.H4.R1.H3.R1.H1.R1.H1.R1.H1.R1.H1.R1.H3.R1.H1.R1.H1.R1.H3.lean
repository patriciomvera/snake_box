import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 138551887888456) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 9445453623052120358932) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 9445723866517553774662) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 147336437276676) (lf 3473779) (lf 147336437276676) (lf 147336437276676)) (node (lf 61027123585039) (lf 7231970428395444469768) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995625029) (lf 8191147090228696973344) (lf 51132995625029) (lf 51132995625029)) (lf 8389566549)) (node (node (lf 14429642887) (lf 1409068) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 6936696424625011425292) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 130855037943876) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037)) (node (node (lf 8117414157133615890572) (lf 102264782405656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114341567) (lf 7674512145478718750734) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 8191237177614407335996) (lf 15504023779) (lf 15504023779)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 76974940848136) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 7305757411287486660628) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 8781641085360360095824) (lf 15906726115) (lf 15906726115))) (node (node (lf 10604372102) (lf 3383707) (lf 10604372102) (lf 10604372102)) (node (lf 35737416622125) (lf 108860778528776) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 8707755003485306273824) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1693423836756607032)) (node (node (lf 6789122479188201341064) (lf 138550545711156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 129751768203276) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 140751448047696) (lf 69825364451359) (lf 69825364451359)) (lf 141304358887647)) (node (node (lf 122608365609119) (lf 9298023790048298139676) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268288241696) (lf 114358739402766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425541) (lf 140750105870396) (lf 128108474425541) (lf 128108474425541)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3211615) (lf 2617368583) (lf 2617368583)) (node (lf 3288702989) (lf 6936642379230459625480) (lf 3288702989) (lf 3288702989)) (node (lf 1917146) (lf 8191246162823429537812) (lf 1917146) (lf 1917146)) (node (lf 138554371817700) (lf 140752387571806) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460931514421) (lf 127552476479496) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8255152219) (lf 8191345248612301635616) (lf 8255152219) (lf 8255152219)) (lf 8523833451)) (node (node (lf 119859250970770) (lf 126457259802696) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115557187757) (lf 8191237151226128269324) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144037465621479582) (lf 130857453863016) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 107761669537806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208364209916567371814) (lf 8560226106682844512324) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3211569))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877965025420) (lf 107761266884616) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 8707854076080038838292) (lf 184724396580942) (lf 184724396580942)) (lf 139654017663150)) (node (node (lf 7822230220957885309074) (lf 105564391079976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 78074720927756) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 122057602613296) (lf 51133398294557) (lf 51133398294557)) (lf 70926889361469)) (node (node (lf 10537312397) (lf 2064508) (lf 10537312397) (lf 10537312397)) (node (lf 139100905906333) (lf 9445669791436188024844) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212065) (lf 8781587024572645507120) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124410560)) (node (node (lf 1008894837821505688) (lf 9297996781644673400884) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276696404100) (lf 122055320911886) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498697) (lf 114362497499206) (lf 57731273498697) (lf 57731273498697)) (lf 3277117)))) (node (node (node (node (lf 1161947396767268868) (lf 3195211) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1384489) (lf 9298185950421209350228) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 108861583835156) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 9445732873716808532038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 94568470126724) (lf 3375481) (lf 94568470126724) (lf 94568470126724)) (node (lf 131404458762415) (lf 8191201120230085984264) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 103364830920736) (lf 51132995510293) (lf 51132995510293)) (lf 16980582645)) (node (node (lf 18143619751945) (lf 102266258800686) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 87970325725196) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 120959567364166) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345131196)) (node (node (lf 52229017165839) (lf 109961363914776) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 87970459942926) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 108864268189756) (lf 15504007331) (lf 15504007331)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 8117197971152999383048) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 8707709960891962720276) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946594) (lf 8781650092559614853200) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1204243) (lf 3309953) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 8707754990291166740488) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653250196) (lf 8117504229121800667168) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905641238713)) (node (node (lf 828750302635278472) (lf 1523770) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860077) (lf 7305703363693911605260) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 1933420) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943)) (node (node (lf 122606218043535) (lf 136349911810076) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744817) (lf 127552879132686) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705812644037) (lf 8560289152679581302844) (lf 134705812644037) (lf 134705812644037)) (lf 3178785))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 8781316786604770230280) (lf 7315234829) (lf 7315234829)) (node (lf 5436465167) (lf 114359142055956) (lf 5436465167) (lf 5436465167)) (node (lf 138554371768492) (lf 130857722298476) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 83418980840616371656237060) (lf 105563585773596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 8191345235418162102280) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 8707863089876363362336) (lf 14832853203) (lf 14832853203)) (lf 16980599019)) (node (node (lf 51129505521685) (lf 1736788) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399665309) (lf 8117459182130410602508) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 103365904662576) (lf 53332690051153) (lf 53332690051153)) (lf 14167680482238421467232)) (node (node (lf 10625756967207516225564) (lf 9297969755648862617644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602263833815416992) (lf 8117459183229922230286) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777095) (lf 122058944790596) (lf 131407277777095) (lf 131407277777095)) (lf 3375413))) (node (node (node (lf 9740205152083657170948) (lf 3342701) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288719399) (lf 120955406614536) (lf 3288719399) (lf 3288719399)) (node (lf 1712328) (lf 107762877497376) (lf 1712328) (lf 1712328)) (lf 1666398940121808978)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 5903624713299868942348) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 108864268189756) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768237)) (node (node (lf 14832345229) (lf 7084252369413516525592) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401632412) (lf 129751768203276) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474257) (lf 129754184122416) (lf 141302345474257) (lf 141302345474257)) (lf 1157563659344150720)) (node (node (lf 1008911880453062808) (lf 109964048269376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736550504854519879) (lf 140747018862606) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 57731273269289) (lf 8707800060372300988486) (lf 57731273269289) (lf 57731273269289)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 139653010145376) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 122055723565076) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 120960238452816) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470126724) (lf 3506553) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 7305793433487435923464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308434414017740820) (lf 7305793446681575456800) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549861)) (node (node (lf 10330428896601853558792) (lf 1425454) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414197357364871227) (lf 103363488743436) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1135028616763703452) (lf 130855172161606) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872510601273245884)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (node (lf 35738356260897) (lf 7674566188674247294990) (lf 35738356260897) (lf 35738356260897)) (node (lf 57731139264581) (lf 8781541995173441486908) (lf 57731139264581) (lf 57731139264581)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 7181033517) (lf 78074452492296) (lf 7181033517) (lf 7181033517)) (node (lf 1044945627757707400) (lf 8117450179329202356244) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639370194860933164) (lf 122060555403356) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 8117504215927661133832) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 8781587015776552484896) (lf 122609976533143) (lf 122609976533143)) (lf 140754200461496)) (node (node (lf 14698143901) (lf 123158187999296) (lf 14698143901) (lf 14698143901)) (node (lf 35738221912093) (lf 7305757406889440149516) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 127558113624156) (lf 140202833862871) (lf 140202833862871)) (lf 1153061708313116862)) (node (node (lf 18144022470681) (lf 98967321215016) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557105825) (lf 7231916388498450808846) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004484) (lf 8117459212916736180292) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375401))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 7674566185375712411656) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 8781587009179482718228) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8781650099156684619868) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152768102548) (lf 9445723832432693313544) (lf 134152768102548) (lf 134152768102548)) (node (lf 16846151899) (lf 8781695102167609573408) (lf 16846151899) (lf 16846151899)) (lf 17114816731)) (node (node (lf 33537050976269) (lf 126458870415456) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 8781541968785162420236) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 8117450194722365145136) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002337)) (node (node (lf 123705863954589) (lf 9298023798844391161900) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459212463588810756) (lf 9445624756539425865742) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 131407143297191) (lf 140750642741316) (lf 131407143297191) (lf 131407143297191)) (lf 3408183))) (node (node (node (lf 110512261243017) (lf 3260783) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060967) (lf 130851011411976) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107603027) (lf 120957017227296) (lf 6107603027) (lf 6107603027)) (lf 2056419)) (node (node (lf 10268893331) (lf 138549740404776) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 7674512144379207122956) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 129754989428796) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 121506840682645) (lf 7822131139562495524888) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592287) (lf 8560280119092047478796) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 8560280138883256778800) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3318163)) (node (node (lf 15235080355) (lf 138551351017536) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 6936696429023057936404) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500509225) (lf 122059079008326) (lf 66527500509225) (lf 66527500509225)) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 139653412798566) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 140747421515796) (lf 128106595147973) (lf 128106595147973)) (node (lf 909419) (lf 130855843250256) (lf 909419) (lf 909419))) (node (node (lf 1216014783430647814) (lf 3375485) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8781505959783715618958) (lf 8560172030501967134728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 7674737335355692335136) (lf 134705007206597) (lf 134705007206597)) (lf 16443547829)) (node (node (lf 88520954912905) (lf 105565196386356) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 1146892) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 122059750096976) (lf 69825498701911) (lf 69825498701911)) (lf 14093889002893577404478)) (node (node (lf 88521357582479) (lf 9297969746852769595420) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862567473) (lf 96766553096206) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328745918533) (lf 122058407919676) (lf 64328745918533) (lf 64328745918533)) (lf 3227925))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370924) (lf 8707502788712033533960) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 9445615752638705991700) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 140752253354076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 15944596496403) (lf 123155503644696) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995961004) (lf 8781587002582412951560) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060220711062) (lf 127554087092256) (lf 122060220711062) (lf 122060220711062)) (lf 8523849851)) (node (node (lf 102265185861778) (lf 139650862661696) (lf 102265185861778) (lf 102265185861778)) (node (lf 68723570810925) (lf 7305793435686459179020) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 129757271130206) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841377)) (node (node (lf 53328528793625) (lf 8412670153098246389800) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695665) (lf 103363622961166) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273482311) (lf 9445624786226239815748) (lf 57731273482311) (lf 57731273482311)) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 3457383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 8707583853505326350344) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 127553281785876) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994799) (lf 9445804944504986124382) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670533) (lf 136350046027806) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396149973103722518) (lf 6936615359831718608908) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1810525) (lf 108863462883376) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 10805813397) (lf 139653010145376) (lf 10805813397) (lf 10805813397)) (node (lf 139101174472861) (lf 8191291194421656813580) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 8191246178216592326704) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751809)) (node (node (lf 123705863938201) (lf 116559910174766) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111478853765) (lf 8707800029585975410702) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166769830) (lf 8560289157077627813956) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3522871))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 8117360100739585015816) (lf 4228243471) (lf 4228243471)) (node (lf 14698602707) (lf 130852622024736) (lf 14698602707) (lf 14698602707)) (lf 8389599349)) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 8781316788803793485836) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977949) (lf 1605700) (lf 123709890977949) (lf 123709890977949)) (lf 141304224653533)) (node (node (lf 103914386137229) (lf 94568200896536) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 5903624714399380570126) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564843680) (lf 8781713125362212110384) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178761)) (node (node (lf 6912598055) (lf 123158724870216) (lf 6912598055) (lf 6912598055)) (node (lf 117661167575174) (lf 87970862596116) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835915945) (lf 140750776959046) (lf 136904835915945) (lf 136904835915945)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 139651399532616) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 96766955749396) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 8560289158177139441734) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 147337511018500) (lf 3506547) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524477583) (lf 7305757404690416893960) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995624981) (lf 8560081971703559094304) (lf 51132995624981) (lf 51132995624981)) (lf 7852564565)) (node (node (lf 7895918115861830975622) (lf 136350985551916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 7231844329804901122060) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 140750642741316) (lf 123709890928797) (lf 123709890928797)) (lf 139104664395965)) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8560172059089269456956) (lf 15772459235) (lf 15772459235)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 6936606350433440595976) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 103364025614356) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 9445723872015111913552) (lf 16846266603) (lf 16846266603))) (node (node (lf 11678113926) (lf 3441023) (lf 11678113926) (lf 11678113926)) (node (lf 35737416622121) (lf 8117459179931387346952) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 8781541979780278698016) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693419988130267192)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504365) (lf 130851279847436) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364353055) (lf 1802332) (lf 69825364353055) (lf 69825364353055)) (lf 141304358887615)) (node (node (lf 10671546511) (lf 109961632350236) (lf 10671546511) (lf 10671546511)) (node (lf 106115691421873) (lf 1163278) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681093) (lf 8560280145480326545468) (lf 130307497681093) (lf 130307497681093)) (lf 3522841))) (node (node (node (lf 4764852231) (lf 3277151) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 7674512142180183867400) (lf 7315267629) (lf 7315267629)) (node (lf 5436465223) (lf 8707754996888236507156) (lf 5436465223) (lf 5436465223)) (node (lf 130307833233580) (lf 129757942218856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950966136852) (lf 129751499767816) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6376087635) (lf 8560280130087163756576) (lf 6376087635) (lf 6376087635)) (lf 8523833435)) (node (node (lf 1286173) (lf 1638472) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 8781532961585907662860) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144037465621446814) (lf 130857722298476) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889590849)) (node (node (lf 10625612834976808796184) (lf 138549740404776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933595545760) (lf 8781532962685419290638) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208337187768711561254) (lf 8781587035567761784900) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3244337))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129754989961356) (lf 108860778528776) (lf 129754989961356) (lf 129754989961356)) (node (lf 184724396580936) (lf 8707863083279293595668) (lf 184724396580936) (lf 184724396580936)) (lf 139654017630382)) (node (node (lf 7822230218758660702340) (lf 109962437656616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 8117206980551277395980) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 129754184122416) (lf 68725987057749) (lf 68725987057749)) (lf 68726792364093)) (node (node (lf 12684861589) (lf 2080894) (lf 12684861589) (lf 12684861589)) (node (lf 7084401006900703232156) (lf 120955675049996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490641) (lf 120958090969136) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171569856)) (node (node (lf 8265006124671624773784) (lf 9298023803242437673012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125358554259588) (lf 127552879132686) (lf 125358554259588) (lf 125358554259588)) (node (lf 57731273498665) (lf 8117504250012521594950) (lf 57731273498665) (lf 57731273498665)) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 114359142055956) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 8781713137456840015942) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10470137988) (lf 3408249) (lf 10470137988) (lf 10470137988)) (node (lf 131403519221903) (lf 8560136001704948105224) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045589) (lf 8117414157129253093408) (lf 64327672045589) (lf 64327672045589)) (lf 16712114405)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 9150449853405299277976) (lf 8117288045344570212364) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008927827197329564) (lf 122059079008326) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345000124)) (node (node (lf 52228882882575) (lf 8265096191712208519192) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 6936696425724523053070) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 8117459208518689669180) (lf 15772442787) (lf 15772442787)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 8190984947447971807240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747652) (lf 8781496937186935144468) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 9445732879214366670928) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381414440) (lf 8781541966586139164680) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 8191291205416773091360) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 828750302635262088) (lf 138550948364346) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738221977645) (lf 7674638245168773726220) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424395685918) (lf 1949806) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153061709118554334)) (node (node (lf 122608365592719) (lf 139648446742556) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 129751902421006) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079493) (lf 8707908141265799938108) (lf 134706081079493) (lf 134706081079493)) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 87970057289736) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 8117504222524730900500) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 140753327095916) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366442524820) (lf 8560280116893024223240) (lf 103366442524820) (lf 103366442524820)) (node (lf 16846135515) (lf 8781650066171335786528) (lf 16846135515) (lf 16846135515)) (lf 16980599003)) (node (node (lf 33537319477261) (lf 139652204838996) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 8191246158425383026700) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 7305793455477668479024) (lf 70925010329693) (lf 70925010329693)) (lf 14167680482238421467200)) (node (node (lf 10625756967207516225560) (lf 7084387488397454164012) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1613893) (lf 8191246159524894654478) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 127556503011396) (lf 131407277777063) (lf 131407277777063)) (lf 3391797))) (node (node (node (lf 92919001325703) (lf 3162479) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228259887) (lf 122054918258696) (lf 4228259887) (lf 4228259887)) (node (lf 1835217) (lf 108862389141536) (lf 1835217) (lf 1835217)) (lf 2056437)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 81373255860236) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 1540156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768221)) (node (node (lf 14832607389) (lf 7379400274593406222360) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 130851279847436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709890896033) (lf 130853695766576) (lf 123709890896033) (lf 123709890896033)) (lf 3162371)) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 12027664488512367419398) (lf 8560289127390813863950) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66527500738633) (lf 8781587036667273412678) (lf 66527500738633) (lf 66527500738633)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 10920940896786848227366) (lf 126459138850916) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729259970569) (lf 127553281785876) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 122059750096976) (lf 893035) (lf 893035))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 7674728314962298044424) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 107762877497376) (lf 121510330785989) (lf 121510330785989)) (lf 16980549845)) (node (node (lf 88520954929301) (lf 136351119769646) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819341499) (lf 107761535320076) (lf 12819341499) (lf 12819341499)) (node (lf 1135030266232471708) (lf 140750776959046) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2089087)) (node (node (lf 10805829775) (lf 92369446043676) (lf 10805829775) (lf 10805829775)) (node (lf 35738356162593) (lf 87970459942926) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 9445624781828193304636) (lf 59930162520133) (lf 59930162520133)) (lf 3260687))) (node (node (node (lf 882786900221427845) (lf 3178845) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7181033507) (lf 6493893499862860808200) (lf 7181033507) (lf 7181033507)) (node (lf 1044949476249747592) (lf 8191237155624174780436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639378441399517228) (lf 127558113624156) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1237139) (lf 105563317338136) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 8191291192222633558024) (lf 106114751766697) (lf 106114751766697)) (node (lf 122060220809414) (lf 9445669802431304302624) (lf 122060220809414) (lf 122060220809414)) (lf 136905574121656)) (node (node (lf 14698373277) (lf 1572928) (lf 14698373277) (lf 14698373277)) (node (lf 68723839311917) (lf 103363488743436) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 129757136912476) (lf 123710025162911) (lf 123710025162911)) (lf 1148555359906676926)) (node (node (lf 35736342749213) (lf 105564391079976) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197728433) (lf 7674638246268285353998) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260036) (lf 8191246189211708604484) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408169))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 87970057289736) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 9445669795834234535956) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 9445732885811436437596) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516071190661) (lf 109961766567966) (lf 99516071190661) (lf 99516071190661)) (node (lf 134153036538004) (lf 8781713103371979554824) (lf 134153036538004) (lf 134153036538004)) (node (lf 1827035) (lf 8781713116566119088160) (lf 1827035) (lf 1827035)) (lf 17114816699)) (node (node (lf 51129237020685) (lf 1835104) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 9445624755439914237964) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 8707746005082144538672) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 106113677910169) (lf 9371810775139363586092) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259681832964) (lf 114358739402766) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1071984270166999238) (lf 8191345268403510935620) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424567))) (node (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994319) (lf 140746616209416) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 122056528871456) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 10671562903) (lf 139649252048936) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 81373255860236) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 130854501072956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085)) (node (node (lf 103914654638221) (lf 7084306412609045069848) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 8781641047976964751372) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 8707854091473201627184) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326211)) (node (node (lf 15167963299) (lf 139650862661696) (lf 15167963299) (lf 15167963299)) (node (lf 127008023060679) (lf 7231844334202947633172) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 127556637229126) (lf 128108608659657) (lf 128108608659657)) (lf 3195205)))) (node (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 138555109113976) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 7231916391796985692180) (lf 110514274869385) (lf 110514274869385)) (node (lf 876643) (lf 140751448047696) (lf 876643) (lf 876643))) (node (node (lf 1216014783430770703) (lf 3416479) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 8707745983091911983112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 108862389141536) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)) (node (node (lf 101715631349909) (lf 109963242962996) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026805) (lf 120955675049996) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 127557308317776) (lf 53332690001951) (lf 53332690001951)) (lf 14093889002893577273406)) (node (node (lf 122606352326807) (lf 9297996768450533867548) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862567457) (lf 103363622961166) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418583777378) (lf 127555966140476) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965354530) (lf 5903624711100845686792) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876635) (lf 7674737328758622568468) (lf 876635) (lf 876635)) (node (lf 130307900350637) (lf 127558247841886) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 46730922074131) (lf 1245208) (lf 46730922074131) (lf 46730922074131)) (node (lf 105564995961000) (lf 9445669789237164769288) (lf 105564995961000) (lf 105564995961000)) (node (lf 1794139) (lf 129753110380576) (lf 1794139) (lf 1794139)) (lf 8389615723)) (node (node (lf 119857371906194) (lf 116561655005256) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723570745373) (lf 7674728317161321299980) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 130856782774366) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841345)) (node (node (lf 53330676293663) (lf 123156577386536) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695649) (lf 8560136005003482988558) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 114362363281476) (lf 61029942616135) (lf 61029942616135)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (node (lf 103365905588364) (lf 9445453616455050592264) (lf 103365905588364) (lf 103365905588364)) (node (lf 1513262256791076936) (lf 129752305074196) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140203773485231)) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 7231763265011608305676) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 114361021104176) (lf 68725987057755) (lf 68725987057755)) (lf 68727732019293)) (node (node (lf 10805813389) (lf 1867876) (lf 10805813389) (lf 10805813389)) (node (lf 103915996946589) (lf 8560226075896518934540) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010214945) (lf 114361021104176) (lf 70925010214945) (lf 70925010214945)) (lf 141304224555201)) (node (node (lf 123708011454621) (lf 126455514972206) (lf 123708011454621) (lf 123708011454621)) (node (lf 125358554284229) (lf 8781587005880947834894) (lf 125358554284229) (lf 125358554284229)) (node (lf 1071983720075411622) (lf 8781650085962545086532) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359035))) (node (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449600047) (lf 8191147077034557440008) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 140748226822176) (lf 14430134419) (lf 14430134419)) (lf 8121131109)) (node (node (lf 14429642899) (lf 109962706092076) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9445399575458545303564) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 120959433146436) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653501)) (node (node (lf 121506572181645) (lf 9150359763266782461976) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 81373390077966) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214430625952) (lf 7305793462074738245692) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211529)) (node (node (lf 11745435815) (lf 125357748158536) (lf 11745435815) (lf 11745435815)) (node (lf 126457260597382) (lf 8117288049742616723476) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108608430249) (lf 8191345269503022563398) (lf 128108608430249) (lf 128108608430249)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 9298167936022699835476) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 103364025614356) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 8707863110767084290118) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 147337511141389) (lf 3539315) (lf 147337511141389) (lf 147337511141389)) (node (lf 131403519221927) (lf 103363220307976) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 8707655924293503942688) (lf 46734814781461) (lf 46734814781461)) (lf 7852564533)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 7305631306099873546252) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 114362497499206) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053)) (node (node (lf 18144022421519) (lf 8265006119719660945432) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 8559955861018387841038) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 9445615774628938547260) (lf 15369789603) (lf 15369789603)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802173576) (lf 7674476113383164837896) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455598217) (lf 8117414150532183326740) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943843) (lf 8560289163674697580624) (lf 16040943843) (lf 16040943843))) (node (node (lf 11678236815) (lf 3506559) (lf 11678236815) (lf 11678236815)) (node (lf 35737416605737) (lf 8191246156226359771144) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 9445624766435030515744) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956283625)) (node (node (lf 828750302635278484) (lf 109963645616186) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 140746884644876) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 1818718) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358756543)) (node (node (lf 12819095695) (lf 123155772080156) (lf 12819095695) (lf 12819095695)) (node (lf 106115691421857) (lf 120955809267726) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081112293) (lf 8707854098070271393852) (lf 134706081112293) (lf 134706081112293)) (lf 3440927))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 4094009357) (lf 81372987424776) (lf 4094009357) (lf 4094009357)) (node (lf 6376005711) (lf 8781541973183208931348) (lf 6376005711) (lf 6376005711)) (node (lf 138554371817644) (lf 130857453863016) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 83417800140907063963435012) (lf 95667980976156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 130851011411976) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255168603) (lf 8781641058972081029152) (lf 8255168603) (lf 8255168603)) (lf 8523833403)) (node (node (lf 18143888187405) (lf 138551887888456) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 7674737324360576057356) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915530088606) (lf 140753327095916) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889394241)) (node (node (lf 10625756950164884652056) (lf 6862999537914772619308) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933595480224) (lf 9445615749340171108366) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 9445669822222513602628) (lf 131407277777123) (lf 131407277777123)) (lf 3309873))) (node (node (node (lf 79791760605869319544422404) (lf 3260781) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025420) (lf 114358336749576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15034097864) (lf 8781713109969049321492) (lf 15034097864) (lf 15034097864)) (lf 958547)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 8559928838321111941132) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 130853695766576) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658419772)) (node (node (lf 14832345237) (lf 139654620758136) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401697964) (lf 122055186694156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025113761) (lf 122057602613296) (lf 123710025113761) (lf 123710025113761)) (lf 1157564759124213952)) (node (node (lf 1008911880453079196) (lf 139650057355316) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 129751902421006) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 8191291226307494019142) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 136354475212896) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259986953) (lf 1212436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020815994978472) (lf 9445795924111591833670) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11543879812) (lf 3424633) (lf 11543879812) (lf 11543879812)) (node (lf 131403384938639) (lf 8707709954294892953608) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8560136014899087638560) (lf 64327135043605) (lf 64327135043605)) (lf 16712114389)) (node (node (lf 31338296188937) (lf 116559910174766) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 9445453618654073847820) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 127556637229126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513899808129212)) (node (node (lf 10551960982613844549654) (lf 9371954879332323426328) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325151) (lf 7231844330904412749838) (lf 17114325151) (lf 17114325151)) (node (lf 1053968771944571042) (lf 8191246184813662093372) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432255112) (lf 8559919828922833928200) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 936859236700815496) (lf 7305793440084505690132) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478821) (lf 8781713142954398154832) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 9445624753240890982408) (lf 97318524526761) (lf 97318524526761)) (node (lf 1540282755446358038) (lf 8560226086891635212320) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 140754200461544)) (node (node (lf 10671595667) (lf 109964048269376) (lf 10671595667) (lf 10671595667)) (node (lf 35738221977629) (lf 96766418878476) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862875) (lf 2097280) (lf 140202833862875) (lf 140202833862875)) (lf 1153061709118554302)) (node (node (lf 8191210140627843072142) (lf 7084324430306089467934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171377) (lf 130851414065166) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008067021611234) (lf 7674737355146901635140) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 6936696422425988169736) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 8191291198819703324692) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 140753461313646) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190675) (lf 1277980) (lf 99516071190675) (lf 99516071190675)) (node (lf 134153036562613) (lf 8707854069482969071624) (lf 134153036562613) (lf 134153036562613)) (node (lf 1810651) (lf 9445732852826087604256) (lf 1810651) (lf 1810651)) (lf 16980598971)) (node (node (lf 51129505521677) (lf 123159664394326) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 8560181039900245147660) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 7674728336952530599984) (lf 53332690051105) (lf 53332690051105)) (lf 14167680482238421270592)) (node (node (lf 10625756967207516209176) (lf 9297996777246626889772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 55531042054213) (lf 8707754993589701623822) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 129755526299716) (lf 128108608413863) (lf 128108608413863)) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719375) (lf 127552476479496) (lf 3288719375) (lf 3288719375)) (node (lf 15034097864) (lf 114359947362336) (lf 15034097864) (lf 15034097864)) (lf 2007267)) (node (node (lf 5838675991) (lf 1376296) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 6936642381429482881036) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 120958896275516) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768189)) (node (node (lf 88521223348365) (lf 7822122132363240767512) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 140746884644876) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 140749300564016) (lf 141302345474209) (lf 141302345474209)) (lf 3195139)) (node (node (lf 319523) (lf 9371954901322555981888) (lf 319523) (lf 319523)) (node (lf 12027736546106405347334) (lf 8781650056275731136526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738601) (lf 9445669823322025230406) (lf 66527500738601) (lf 66527500738601)) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440712) (lf 136354743648356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874249) (lf 129752305074196) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960547) (lf 127557308317776) (lf 7449960547) (lf 7449960547))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071953480082833550) (lf 107761266884616) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785941) (lf 8117450185926272122912) (lf 121510330785941) (lf 121510330785941)) (lf 16980549813)) (node (node (lf 84122774184073) (lf 138550143057966) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845873339) (lf 108861046964236) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 1704016) (lf 1826911) (lf 1826911)) (lf 70927023726687)) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 70922862583857) (lf 8191075022739054264334) (lf 70922862583857) (lf 70922862583857)) (node (lf 64328745951333) (lf 114361826410556) (lf 64328745951333) (lf 64328745951333)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981538) (lf 6936615357632695353352) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1044949476249731208) (lf 8560172037099036901396) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788191944845590572) (lf 129757136912476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1728659) (lf 109961363914776) (lf 1728659) (lf 1728659)) (node (lf 864788446912544936) (lf 8560226073697495678984) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122060220809366) (lf 120957017227296) (lf 122060220809366) (lf 122060220809366)) (lf 140754200363192)) (node (node (lf 12550660243) (lf 136352327729216) (lf 12550660243) (lf 12550660243)) (node (lf 68723839311901) (lf 8117414146134136815628) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 130856648556636) (lf 140202833862815) (lf 140202833862815)) (lf 2105473)) (node (node (lf 53328528793629) (lf 7822320299542938452008) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197728417) (lf 96766553096206) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008067021611204) (lf 8560181070686570725444) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 8117288043145546956808) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 120956211920916) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 9445777922907221852254) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136316053) (lf 126454441230366) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 5460875833932270125068) (lf 466967) (lf 466967)) (node (lf 1794259) (lf 9445804910420125663264) (lf 1794259) (lf 1794259)) (lf 16846250171)) (node (node (lf 51131384569877) (lf 136354475212896) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 114358605185036) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 8781532981377116962864) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 139649520484396) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221260487139332) (lf 8117504219226196017166) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1071984270166999206) (lf 8560280149878373056580) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3473719))) (node (node (node (lf 900803497552822404) (lf 3309935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 7231916385199915925512) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 127554087092256) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 10268893319) (lf 98967589650476) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 8117234002149041668108) (lf 8120639513) (lf 8120639513)) (node (lf 123709890978005) (lf 108864805060676) (lf 123709890978005) (lf 123709890978005)) (lf 141304224719069)) (node (node (lf 121506840682637) (lf 92369177608216) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341883) (lf 8781650055176219508748) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 8560289146082511536176) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3514795)) (node (node (lf 3154452519) (lf 8412670170690432434248) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 7305631310497920057364) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659625) (lf 129755660517446) (lf 128108608659625) (lf 128108608659625)) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 139654620758136) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035271) (lf 96766955749396) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007723) (lf 8191345275000580702288) (lf 1007723) (lf 1007723))) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 8781532959386884407304) (lf 1450033) (lf 1450033)) (node (lf 134705007206549) (lf 8117459193125526880288) (lf 134705007206549) (lf 134705007206549)) (lf 2039929)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 122055186694156) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451415) (lf 129756331606096) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985967)) (node (node (lf 105014166282383) (lf 8265006121918684200988) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953509409) (lf 107761669537806) (lf 35737953509409) (lf 35737953509409)) (node (lf 13134604255219359170628) (lf 129754989428796) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3326229))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 81372987424776) (lf 1417261) (lf 1417261)) (node (lf 181426532859982) (lf 108861583835156) (lf 181426532859982) (lf 181426532859982)) (node (lf 139104127639725) (lf 129757271130206) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 136349643374616) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944616) (lf 120955406614536) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376104027) (lf 130852622024736) (lf 6376104027) (lf 6376104027)) (lf 8389615707)) (node (node (lf 119859250970780) (lf 123158724870216) (lf 119859250970780) (lf 119859250970780)) (node (lf 95509714830349899919622172) (lf 107761535320076) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1144037465621479638) (lf 140752387571806) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023808609)) (node (node (lf 35736342732825) (lf 125355600674856) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 8781496933888400261134) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365639) (lf 8117504248913009967172) (lf 61029808365639) (lf 61029808365639)) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989985965) (lf 96766150443016) (lf 129754989985965) (lf 129754989985965)) (node (lf 1513262256791076936) (lf 130851816718356) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139654017663206)) (node (node (lf 6641530511650192507012) (lf 95668786282536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 7305550241306580729868) (lf 1515687) (lf 1515687)) (node (lf 53332555816989) (lf 1441840) (lf 53332555816989) (lf 53332555816989)) (lf 70926889492573)) (node (node (lf 12684894365) (lf 1884262) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 8707800028486463782924) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212113) (lf 8117504237917893689392) (lf 123710025212113) (lf 123710025212113)) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 139649654702126) (lf 123708011454617) (lf 123708011454617)) (node (lf 116561655931012) (lf 9445669792535699652622) (lf 116561655931012) (lf 116561655931012)) (node (lf 1908841) (lf 9445732872617296904260) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 900812294652502148) (lf 3391859) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449468943) (lf 8707655911099364409352) (lf 7449468943) (lf 7449468943)) (node (lf 981902380739747986) (lf 7231916398394055458848) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121131061)) (node (node (lf 10671546503) (lf 123156845821996) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 87970325725196) (lf 16711622837) (lf 16711622837)) (node (lf 121510733455517) (lf 122058944790596) (lf 121510733455517) (lf 121510733455517)) (lf 141304224522429)) (node (node (lf 121508719730837) (lf 95667712540696) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575599) (lf 6936642382528994508814) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 107764756545596) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 15503532199) (lf 126457259802696) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 8707583860102396117012) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 8707854103567829532742) (lf 136904835899593) (lf 136904835899593)) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 125358553464916) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 107762072190996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 8781650087062056714310) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1206988891270258692) (lf 3252619) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015240155279) (lf 8117414143935113560072) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 7305757417884556427296) (lf 64327672045637) (lf 64327672045637)) (lf 7852433461)) (node (node (lf 18143619768329) (lf 139649520484396) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622825) (lf 7674566187574735667212) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 1622086) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131228)) (node (node (lf 34636831121423) (lf 105563317338136) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 8781316789903305113614) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 7674737350748855124028) (lf 15772475619) (lf 15772475619)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432255142) (lf 76974940848136) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595131529) (lf 8560136008302017871892) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 8707863116264642429008) (lf 16846282987) (lf 16846282987))) (node (node (lf 95668115988614) (lf 3211649) (lf 95668115988614) (lf 95668115988614)) (node (lf 1369121227842879528) (lf 8560181037701221892104) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098995421161226388) (lf 114359947362336) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956283577)) (node (node (lf 828746454143238280) (lf 123157785346106) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064438813) (lf 6936768482219049484300) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 1900648) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140204578824415)) (node (node (lf 14966579343) (lf 126454307012636) (lf 14966579343) (lf 14966579343)) (node (lf 106115691323553) (lf 122055320911886) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132933) (lf 8781641074365243818044) (lf 130307766132933) (lf 130307766132933)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3342687) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 8117233999950018412552) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 9445624759837960749076) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 140753058660456) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 140746616209416) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967087323) (lf 9445723845626832846880) (lf 14967087323) (lf 14967087323)) (lf 17114833147)) (node (node (lf 33537319477269) (lf 123159530176596) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665325) (lf 108861046964236) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 140753461313646) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 87046201075363972919820312) (lf 7084360466799689891884) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9445602264933327044768) (lf 108861181181966) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 120959433146436) (lf 128108608643271) (lf 128108608643271)) (lf 3326257))) (node (node (node (lf 9740205152083657170950) (lf 3309933) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 1114120) (lf 1433647) (lf 1433647)) (node (lf 15034097864) (lf 103364830920736) (lf 15034097864) (lf 15034097864)) (lf 811091)) (node (node (lf 7822230220957885309060) (lf 117659019165736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954029718) (lf 8781289767206029213708) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725987057693) (lf 107764756545596) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658288700)) (node (node (lf 12684861581) (lf 139654889193596) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 127552744914956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 127555160834096) (lf 141302345490593) (lf 141302345490593)) (lf 1157564758855778496)) (node (node (lf 1008911880453079192) (lf 9298023806540972556346) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687899719) (lf 130851414065166) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 8560226107782356140102) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 138553498501216) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 120956211920916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 9445804931310846591046) (lf 1925227) (lf 1925227))) (node (node (lf 11544002701) (lf 3449251) (lf 11544002701) (lf 11544002701)) (node (lf 131404458745999) (lf 8781496930589865377800) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879316) (lf 8781496943784004911136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114357)) (node (node (lf 10330428900450345598996) (lf 123156980039726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228358203) (lf 96766418878476) (lf 4228358203) (lf 4228358203)) (node (lf 1135030266232520860) (lf 129755660517446) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777367054) (lf 125354526933016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 7305631307199385174030) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8707755018878469062716) (lf 1876069) (lf 1876069)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 3154485283) (lf 8707493781512778776584) (lf 3154485283) (lf 3154485283)) (node (lf 8560226109437932765320) (lf 107762072190996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639378441399517284) (lf 9445795929609149972560) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1220755) (lf 94568200896536) (lf 1220755) (lf 1220755)) (node (lf 106114751783085) (lf 114358336749576) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 8707800039481580060704) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410180968632)) (node (node (lf 12550660253) (lf 116561118134336) (lf 12550660253) (lf 12550660253)) (node (lf 68723839311925) (lf 8707655913298387664908) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 122060555403356) (lf 123710025195679) (lf 123710025195679)) (lf 1153061709118423230)) (node (node (lf 1318945) (lf 94569274638376) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 140747018862606) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062977070778040516) (lf 108864805060676) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 7305631303900850290696) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 8707800032884510294036) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 8560289170271767347292) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 86321931657349) (lf 136349911810076) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520925844) (lf 8781641045777941495816) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14967070931) (lf 8707908125872637149216) (lf 14967070931) (lf 14967070931)) (lf 17114816747)) (node (node (lf 51131384602653) (lf 1753174) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 8707754992490189996044) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 107763951239216) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 88521357631641) (lf 105564659515436) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459221260487163973) (lf 8781541969884674048014) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 131407143526599) (lf 130855037943876) (lf 131407143526599) (lf 131407143526599)) (lf 3359031))) (node (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449485359) (lf 129751499767816) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1310752) (lf 5839167571) (lf 5839167571)) (lf 2007251)) (node (node (lf 5838725143) (lf 136350717116456) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 7231790286609372577804) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 127555966140476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180253)) (node (node (lf 103914654638229) (lf 8264843990133075312664) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592303) (lf 8191345237617185357836) (lf 4362592303) (lf 4362592303)) (node (lf 141302345375905) (lf 8191345257408394657840) (lf 141302345375905) (lf 141302345375905)) (lf 3252619)) (node (node (lf 811043) (lf 136352327729216) (lf 811043) (lf 811043)) (node (lf 12027736550504451858438) (lf 87970862596116) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139051561) (lf 120959567364166) (lf 57731139051561) (lf 57731139051561)) (lf 3547567)))) (node (node (node (node (lf 89070240841860) (lf 3244369) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824393) (lf 136354877866086) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 130851816718356) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255299691) (lf 129756331606096) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014782356905990) (lf 3219847) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410574) (lf 8117450172732132589576) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 117112149942421) (lf 8560172043696106668064) (lf 117112149942421) (lf 117112149942421)) (lf 16443547861)) (node (node (lf 88520954929289) (lf 102266661453876) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451705696443) (lf 114358605185036) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825498701915) (lf 120960238452816) (lf 69825498701915) (lf 69825498701915)) (lf 14093889002893577404510)) (node (node (lf 14966595743) (lf 6862999529118679597084) (lf 14966595743) (lf 14966595743)) (node (lf 35738221944865) (lf 8781370833098833657870) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930430971973) (lf 120958896275516) (lf 59930430971973) (lf 59930430971973)) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3244381) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966160048162) (lf 78074452492296) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 8781532965983954173972) (lf 745551) (lf 745551)) (node (lf 1639378441399468076) (lf 130856648556636) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (node (lf 97318457409704) (lf 8707800026287440527368) (lf 97318457409704) (lf 97318457409704)) (node (lf 118211594469526) (lf 122056528871456) (lf 118211594469526) (lf 118211594469526)) (lf 2056315)) (node (node (lf 14698373279) (lf 138551351017536) (lf 14698373279) (lf 14698373279)) (node (lf 33538661785629) (lf 8560136003903971360780) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 140752253354076) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841401)) (node (node (lf 35736342749209) (lf 109962437656616) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 7305757407988951777294) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 8560009900915381501960) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 122055723565076) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 8781713150650979549278) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339626117) (lf 1294366) (lf 99516339626117) (lf 99516339626117)) (node (lf 516119) (lf 78074720927756) (lf 516119) (lf 516119)) (node (lf 2056411) (lf 107763951239216) (lf 2056411) (lf 2056411)) (lf 16846119099)) (node (node (lf 51131384569869) (lf 138553498501216) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 8117504218126684389388) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 108863462883376) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751841)) (node (node (lf 106113677893785) (lf 105564793733166) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377215173) (lf 8191291195521168441358) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044962122311188646) (lf 8707854102468317904964) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506487))) (node (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154436111) (lf 96766150443016) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 129753110380576) (lf 14295916691) (lf 14295916691)) (lf 137455329886418)) (node (node (lf 14429659287) (lf 102266124582956) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 8191020978444014092300) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 114362363281476) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719037)) (node (node (lf 121508719763613) (lf 6641602569237720039448) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228243487) (lf 8781695091172493295628) (lf 4228243487) (lf 4228243487)) (node (lf 9445746397716005126304) (lf 8781650074967428808752) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3383707)) (node (node (lf 6912548903) (lf 116561655005256) (lf 6912548903) (lf 6912548903)) (node (lf 126458200129735) (lf 7674566191972782178324) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835915977) (lf 130855172161606) (lf 136904835915977) (lf 136904835915977)) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 128105521225897) (lf 139654889193596) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614601) (lf 7231970434992514236436) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 8560280156475442823248) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 7674737322161552801800) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 8191246169420499304480) (lf 134704470204565) (lf 134704470204565)) (lf 13872528070710125199416)) (node (node (lf 101715631349897) (lf 1474612) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 127552744914956) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 130855843250256) (lf 52232909938719) (lf 52232909938719)) (lf 141304358985951)) (node (node (lf 122606352326799) (lf 105563585773596) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862469153) (lf 108861181181966) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307766132963) (lf 130854501072956) (lf 130307766132963) (lf 130307766132963)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (node (lf 4094042157) (lf 6493920521460625080328) (lf 4094042157) (lf 4094042157)) (node (lf 1925339) (lf 8117459186528457113620) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 130856782774366) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 122054918258696) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 140748226822176) (lf 6241869907) (lf 6241869907)) (lf 8389615675)) (node (node (lf 119859250954386) (lf 125357748158536) (lf 119859250954386) (lf 119859250954386)) (node (lf 95509714830349899516968988) (lf 8117450174931155845132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1008928926708973726) (lf 129757942218856) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023808577)) (node (node (lf 53328528777241) (lf 126455112319016) (lf 53328528777241) (lf 53328528777241)) (node (lf 7121298999747529801888) (lf 7305793436785970806798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 8191291225207982391364) (lf 61029808136231) (lf 61029808136231)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754184654988) (lf 103363220307976) (lf 129754184654988) (lf 129754184654988)) (node (lf 184723389923400) (lf 140747421515796) (lf 184723389923400) (lf 184723389923400)) (lf 131407344877742)) (node (node (lf 7822122132367603810436) (lf 98967321215016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 7674485122781442850828) (lf 1515671) (lf 1515671)) (node (lf 68725718605909) (lf 120958090969136) (lf 68725718605909) (lf 68725718605909)) (lf 70926889492541)) (node (node (lf 14832378013) (lf 2031736) (lf 14832378013) (lf 14832378013)) (node (lf 139100905971869) (lf 8781587004781436207116) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 8191291214212866113584) (lf 141302345490653) (lf 141302345490653)) (lf 1157564759124410592)) (node (node (lf 864779649745649816) (lf 7084387492795500675124) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125357748953220) (lf 120955809267726) (lf 125357748953220) (lf 125357748953220)) (node (lf 66527500755045) (lf 9445804930211334963268) (lf 66527500755045) (lf 66527500755045)) (lf 3195197))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 8781442887394336833544) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 96767761055776) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 14429708439) (lf 126455380754476) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 6493974566855176880140) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 129755526299716) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527069)) (node (node (lf 121508719730829) (lf 98966247473176) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 7305577264003856629774) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 8117450201319434911804) (lf 7181475939) (lf 7181475939)) (lf 3326217)) (node (node (lf 11745419427) (lf 136352864600136) (lf 11745419427) (lf 11745419427)) (node (lf 126458200121478) (lf 8781370836397368541204) (lf 126458200121478) (lf 126458200121478)) (node (lf 136904835899561) (lf 8781641079862801956934) (lf 136904835899561) (lf 136904835899561)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p38186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f147e78fd31c0a3f045a54fcf9c1a3f045a94fc59c163f045a84aa99f62002c050483b8892111c7e88fc7088a10e421b8fbf10763f3c5548fd90c663f7c551483b9f16326c1cb8fd11f8e10e421b8fd5107618cc432887310723f147f18e009f8b10e47e88397107618cc7f08fc50e42150421f8fe4907737f42ab883a9fcb0e5c43088970f820aa413386609fc7155c7e44fc5872e3f4421c8547107618cc43088970f561f0440a82ab08c601747e281cc90773f4441d8dfc9fc3111c21c84371c1637fc3198fdf8aae053c7eec8651d6613ba7eac4471fa23f1c6fc8fd50e4234427edc4c70a813f665528aab155a3f4e26387211fa53f5e22284470872329464f8ca31f3a1c8464e8fd5898e3f4e2af85409fa308fc1218d8e9f9f2e3c7df8a4e9f8f11247e38bc69f9b11245e34fcb8d261c227e4c14f09dd3f1e21c8df50c66218444b87c1014a099c15483991b113f166f7814f19353f0e05787109f83006c7d24fbf808e02827dec14b010920ee6c784451c0a20ec0a1815518863eee0578fb989a604ea41dc449179a10dc277883b108a1f14154826701493ede3198df49f6b141449b4fb39b261c846c84fad887238147d68d8c9f6305d40454faf887232846438fad849a18ca7d5c01b01053ea623182ab1f4f3e1440d4fa588723e5a7d1c5470a1d3e862ad8e389f3f006c0314f9d99423e545824f9b8aae324a37bc7210a811bb637686f70ced3e66026841b07f53e5e7c780829f2b1b8c12881571f2718cc16b80849f2318cc1ddcf6d10750eae1d583bb05cd3e3e16b86329f1b38c42ab8cb69f1711146f84f89888e38fa767c01b041e3b3a7c3c5c908320fea7c2c8450f893e0e0cf853e9f03207441e845d086e13b27a1c0231e853dfe2018df89efb00340484f7b9cd20fea7bcc03109360f727bbc021028a02027bac07700ea0c140924f73833206741734f7183ee396a7b7c55708c53db642288669ed70c140944f69887e14fa7b3c0fb09693c6e1c38f1a9ecb0d3c36687089ec70d1c1664f6180c23d7e3c688950ef13d762b0850e9023204421e4f5b8fe620527acc0231eaf020c22e8f558f161f9440e477d910e1df27a9c291040a19727a8c6331e9f1e3c7a6c89710c13d2e1248d6891430c2474b47e78fce227e450889e9e930c1c3574f478f1e1fce44b87f29e8b3bbc1e94f439e7a02027a0c0ff1e7f11cc25b4f3d87a23cee3c587e50ff5227640088870f211fb63f687ef11393ce606182c28fb722843ed4f3787120a42090c2e302413cd615882949e67167c33b488b91160b0a798c3071e2d3cbe2ff86ae9e5b07ec14d4f2b8716197a743c21305b23a1c3d84ee78d2a0b42448c2d91dce1e92444c6c70e55208644d88208223224408847cf85b21a8c3e788a111111ed643c87b49e531fac446c88f11193c9e348870a91231dd44484f258d8e1c22445c7cb11153c8e0e28f218f06225c3d54f1f8d2a1c2a43dc82d10b321e442c47778eee21ec3344f1d8b02175a3e5c89b0f953c6e369872e9e331ddc3e782d890a72284429479f821e0b64743879e9d1b3a347364f178d121aba78ac69905a13c4e14282e68f43040c17347758eea1e82788c40314c13c3e42988a10f613c3612486130c65209e4508826852f1b1c3964295852a0b8414b4f0b82e207a23cdc8730f353c2623984a68e23133409d470d8e2219ac3864f0781ee3c1623984b49e071a2c76e45b58d261c3a2d7c2010b1217521e4c66b0ce61292095c5af0cda16d2091c12b05be048a1e2c3c905b60f1273fc43d010e39fc4034f01860e287634686b294370b6c170822a93df27bc50d873b14393bfe0b8849b0a153bf6057813a9df705d477cc02f01153bde1c0872e9deb05b4779c02d01153bc61dc83a905cd3bbe43187f5910e1fd21e0c2e107813bb6016817b01153bae18186b49dd300bc1ef4ee7911e1f4a772c02f01193b8e18386b4895312d4171872e8947128c33784a89dc319ac33984a09dbf03dc094422d83fa1762114c22905ba08b276ec3070d653b6e18486b49db30c243594ed7840a3b562c085d49da71a2c3564ed1896a19cc3974ecf81063b361538ecb8f06225c3e04ec98142028c03b807501fe0e241828e689d37103474d4ec7912a1eda762c7810fe20f4423f8ec3810e3b060a185109d7f165c00f83d29d7b165c3184ebb8212317a75cc1570dc6021475bc4ef1d6b1e1c759c87310713ac6021844f012d1eee34886768ee31dc43dd4eaf8c3e1102756c3d30edf1dbc3fa4eab899e19da754c61f0c853a9e44b87b89d4b010c751c27501313a8604c8e6f9cde1ee274fc4d308813a7637186349d3700f40314e998c3209bc11b4e978d121ac274ac22100ed3a4e18382249d230c141134e8f895a3a363348829113621f23b7c76f0f0a020a3fec8950ff93a2e30986309d130b643e48e8791421f3a742c4071bf13a0e08481c49d031edc73fc8950f0139f62cb8e469cf7010c04c4e798046020a735c38d0d8e39aa73bc439046d39d63c08e73912a1e32738c11705cd39be44b878e85af219c422878885ab0b5416b83a09cdb11bc2564e6b8a6a1d4439740cb8196033c00b4e6983fa0b9a733c30501ee12dc093804d00e20fea732c2050bb5398e50b85e3138117862f089fe9cc307f42ea4e5f81ee12d272ec21f04320b9a72dc57d0b81) (ReplayFast.packedGroup 6 0x148e034844d089e112c2218439049a148c319886510e61f847f58fdf17ae2f6c5c884c70e423f4c1cb853d01fe2ab45c08147067a0c340b4813f0a1e02d437a8c469fbf3f7c22684431c02347a7f5c439049a148c3198867108a1e24034844f08863fdc7f58adf1f7a2e427fbc44b08862d647de8caa9fd701a412684390a4618cc43388450f123804226844319623ef45af4f418286133428745238db201a4226844f0896110c2918bd717b6131c7a0452380d21b6422684430a463f7e22584431c25148e2918e189faf008c2cb8eac9f5f03cc7ba4f8b89da2d3e7d988148fbf218444b88148a473f4c0d48b4e80d3148c6c4406780d2000403347b988461192291cdf50a461ee43ef4f459d7a165c7a247b98f7237d2706ce0d0a113d7624c849316911ee63dc85230dbe3d742b48df89ebb11ac3dc4e0f8f0e1eb40e64e0d893237a62498c469bc7221c3cc482b911e20aa652c1fb0525328e2ae846a8f731ee46f04c919fa61c8470647b98a461ee46fa87df8dc637ba3dcc7b9053a32443ef4c9d898e3d723efc7df1f15321e023802700ed1ebe3f287ae8fbf111c22485230db2131c3ef8bcd179e1b7c7d747df834e1f7a623cb4908812d3e263855f0e42142479f853c9693189c31286768fbf148c36c87b90fbe1b7c6fa47df898e0a743ef8fd3078a32941cb8b490286051c77e8c46969305a44cf47df888e131c707855f02d2143a3dcc52319462d246f18449088e111464e8b4f190e37a43dc87df1f3b134c6fe47df88721f7a6fec19f0ded37a636f86e11bf9378e6f486e31bc532762918ca316923f7c2248c9d072e3ef43c488450f8a0aa41338b4f1e4a3e2a5a7cbcd0dc62f225a4cb4f0dc62d2264ec4391f3a32726f6c3970391328e2918ca31fae3e2c6f486df1bda15b426686d91f6d3f5e36c84c70ac23ede0af850e9bcb0eac17386ab0ed1328e6518de11bea112422384c70a461b6436f8de5179e3ebe5e8855f1e833f4c39085091c1b3d0429e4de5888e3f7c6f28e0d072e3eb67de8789108a1f1415482671e4b069c0524e0d96a62d44700c1a71fa537960d38fd699473e2c6f04ca1993e37ac2288de4993f111c2228e06939f09844e745238a46362241dc4c71fa63c942a0478d8ad6119a291c523178e114c6f8878d107632662b2846a992305d47db483b9076378237bc5670ded2e3e39485408fbf38147ca8dfa8f7310e45a98e0d1f2a38023c6c23f0fbe1e340a383970286148c5e38453087209b415487c1112e21843dc86331f5a08e462184d3061a2c16057813e949f1b3418b478d8fbe050c5828523107632645c78faf10be218444a88970f1a1f0464f8a4f106b009c04547df847e2c1465085230fbe09b45e347df872e148c41d8439086e0aa43e087bf112e225443087b90fbe20d43c68633067a2f346f4830d08a608dc7d6800709a602540c1813d02d232446fe4ca18a4620ec64c8b8f1f5e2184432889710e61f0441c8ca1194a0e646514c9f993e328e13682a8993f00dc2298c9f08aa328c1cc8ca50e42158c2298c9f04da02540c18fce9fd30c041df4fd18a9613ba6bdcec710bd148e29181931af6148c6c7c0a10016362e0ad808a9b0f15bc2354d7b8a4620ec6c58d8f1662361c1278fc11f4a2a0c00c80230042011c6bd8c21084a37fe08c80749b2715ac2354d8b9fbe0a745fa4c878872382c5a88f951bfd2fd613089008f6f046c173452390760a7421c8fe90f6e2fd46c68d8f190e361c7e8863310c2219444b88730f56229c41c8feb1b16364c1cf85530e9a148c0e44d8b886e11ac2a3856909de362a5fac7b7053a2fd47f5c1431f6f09740474bf590761edc7f58439086e3edc1cb8ff7030637847fc889710c21f7c41a8633067a0c345fa84ef1bfa05a4266808b001a04fa7fcc7ab17ea07227fbcfb7072e1edc7f58fe9087210dc05080a50016099c04582a90f82225c43088351f5a18cc0b48dfd0a9a13ba7dbc83b0f6e0a7464c8faf10ca21cc41c8ca1078a32941cc88c9126e05a43864ca1886e11ac2a3856909de3272648c4ef17eb151c23547b788722c146c78b31049e3f047d286331506000c42f8047112a028c3db8267046d2c1641d8fdf1f6e2c140a58b46960b10e464c8ca1160a3e740a88fc11f4a32745fa8a4f004632447fac4251ef13fce02380a29fe3002c7f7c1a701413fa60d38fe89fdb10042334feb849a343a7f4c4d301420294008814108823f9e1c18fe58daa0c5a7f1c56308d53f860d38fc29f6f2d1c7ef8439010a1e2442288671f6d3f7e126824b169d3f663f2878a907720ec7e64aad8e42131c0bd855f0a162ab429e483b90763e2a7e3c71d0cc120ee0d3883a8f5b21cc3d64fc58f820aa27d9c89710691f4e3e982d8955b125425b4aa9888e37da41dc449178e111c7e88fc7088a10e441d8d8d1b26363c6c88fb30c663f4c4328d8b10e620e45548c870ace3f12554c4451b1a10dc2ab84ef028605247dd8c209077111c7e88fc7088a20ec7df8aa9154a2aac55685670e423f162a08543099e028402784b6955320ec7e8844508722aa47e28e051f5a3f0442f88611696225444b87b70f82029413382a904720c7c0ad88cc9553111c2228fd11f8e2aa438689609f8b3f4441d85671f8a0284028804f0756056c0f24fc5888e3f147eac7211f9f134c2a04aa99552)) (q (ReplayFast.packedGroup 6 0x1f943bf4dc5995a363e40a8d858f060202658c40908bd32b6205845e80fb088403dc07b001601f2650c6910e11314e2b4846a989f1b8c2774c4b807a3e7a146c051051a028a5fbc2f901b92f760d182e697b3132433b4bd79942112c2268e289723399430343bb877618d2111c22305cd1f6616c87ef0fb12e06306860b0b02176a583c6a50ed12aee2168608926b134c0d38934956f083c0334ab38ef61e0e44b878295630e7c4994a5180360cfa521c39f1b4127c66bf86dd1b0920e641c88730fed274e263850a939f135c18b49ad801626560c980a0926b1d2c09d48a783263f0a43ec6d10e5d2196371863290c3006c107808310af3b2c155483b9d960aa23f0c047005201ca3e3ca4f0a1d195e21c84370dc6195a3e2c6e11c691e2e49c89310e7a24d235bc55909dd02a624e8c4681230e5c154406980d2110c6ca8069089e110c5e98091032602446c780a88a47223c42b40a98122064c03486b70896110c7df80a902861e2c2918a2502a23f0c521478b8f1638740ab8b588f17050c3c58b5702aa3eec578478b828605440ab88a68a47050c2918b5902a23f0c62645238f8a3f4c3c585228f8b050c5ae81511f86313a3c5c23f0dbe1e2a3ccc7e50f8d148e0a18b6102a220ea054cfbf00d2110c35b823f089610e40548a2515662adc2918f951561148e7df84391fa62aec36f8f92815302a40348443012208fc22585230f3238745ac8e270dc63f023ccc0690886347403480910152148c22186b7047e1e2c22186df0dc63e74711452388861adc11f844b0a462d647138fc1010a1b6436f87891c5621142b687c505520aac133820f014e3894028804f07561d943918de48a47110c35b8fd31a3a110c11f85230f173f0458b452388861b7c69040a981223efc03484430d6e08fc21c80a90a4628945588f95156d148e03480910d6e110c11f8fbf0152112c21c852300d2024435b8443047e3efc0548399071e1e2c3cc8f9d1c5d1e66048806908863f045b085670e4237f4268870f8eca1c3c34487668f17110c36c878b0dc61434717478b8886388c286c5670e421d92054c3990896110c0548ab31fa62aea054c399071e112c221878b16b2389c7158fc1003615b404286d90f0a221c3cc815f099a143438881e308fe02a40578105018e31323c5c399088615842638fd31c5e2d847e0801b010a1b643c58e0d0fca37143fd840707a211fc0af850c8d6f110c2268d1e857f11cc33b409180d2024415f46579fba18ca19fc20f1d350afe2218d9481d321f4334409180d2112c2218d1900d202442218e16812303a40488069089e110c21c8437049a195c1cb86b7030626545ea86e3029e18cc4308865112e21cc3d587e110720cfc27882bf08fe26845c080c3038526860168161015e03924cac1a70d6d1f463e882d88d6f0934226844f088610e421b89950d6e2f545ed86e30c662194439883909de151c2ac8fd517b926560a18147029e229e7dd8c4a8d6f0e5c126843909a61adc319886110ca225c43987c10fc20aa419e8267061a2296053801102811ade37184431c21195e126809100d2113c221843919522e44371863310ca21cc3f08839034e01a4221844f1722024465486b70cae0cf418684d30f4f05043a5c01101411ade0a181551f762fda32bc06908861134658839919661c840488ca9086e13bc2a38fce81d30244034844b088610e407485239c3a2d647ca8e2681d30244034844f088610e40748adf17aa3e545ec40e980d2110c0488523072e38040d3806908861134048844f0a46195c126874b072e112c14e80a5051e098407483c50e1a274436f86e31c4503a639a8721132a060426980af0a8a050418b86730d6e12dc07482df077e26b44e983790e2e063c45288490f4d1d2e0a5814f16ad195e21c8e211f2a2d7a291c439195e32a47ca8b068123024432b857900d2110c70b8069089e110c5e980690122195c3a585470a46069c0a38143049a0e5c2638069088610e441d86df0c66218444b88a70e9a1c4c2a2871110cf02d405984b690773f0c629452380d2024432b874b08860e5c14e83c5133e0e5c2918e1a8e97110c653465780d2024422584430abe384a291c6df1f690246034844f0896110c14e84390a460f14433809117ae2f645c88bdd098e09341cb86df0c66219443987e10cae050c0a3850f0a162e0434980af0e121b3409f46578896110c2278bd7098e11345ed874b06790246433829d078a112c22184390cae38ac7138cab0dbe0e64126863310ca21cc3f0883b0286051c7a08c4d099a00b4057850b012204fc3498f649077112c22684431c520cf4266874b861a05a44d0813f0a16110405a86931691195e32b8443089a38b426381a70a82029434ec65b0881195e14e83c50cae0e5c4994657849a0a741e2844d088610e46598cb10dbe0e643198861112e1f0445381a7098e3efc2a08a510e261d2c34e84c70a820aac104820f195a110432b89f10c0e1a4441d4867889e110c21c89cf10ce2b7c5ec8b9117ba093c36f8f8f1f79273e225844308722d647158e27049e1b7c7c78ff690cf110c4338397139e38065ae824b1f59273e1268397053a0f144e74867887232bc6598b07049a1b7c3198867108a1e24042814302a23f845fb4aad884e3de2291c069089a113c22584430a46389c5ec8e011c59) (q (ReplayFast.packedGroup 6 0x99c051512982ca2c1287dc0e5034643ea893c1a5224b11047f2813ea247131c28451218ef61e0c80347dd816212bc23e47c98f920b02334c3110fba19a284ec145213a43ca805c44d20152f760d28bdca20b02bc8828efc901f2094407511fa1a61102882c13f034a441288ec46f0afa123c2cd884f104520a60fb8e271ee1208623784ad091e2084414511b823a3d9288ccb491d3d15ee2a2853f0e4215ea418c10d0fb220c288bd10d222b0714889c7ad0f253b260b28ec8a2230454173510f80ae0b9a886c453221922ae09188aaa21b062404b50f7880a43da885c0971cea0202884c6ff093a1442883c61f1d3d44165278510a207144409f9101870a293a87fd0b50ced43f61248fd6a1f70bec09450f9806e018287bc0230b2e43d686c8080a1e7042403050f187da227404b50ef8b4e3ba2876c5c90c1143ae12b808ea1d33cec80950e78f361e1a85bc68f216d43962d38fe0a1c70bfc113506781ba1a6c06f4f7b9ef6419a870c19f1f7d437e2b6850ea1bb0be416650db889a16ec1f450d99e760f4a86bc78f21ab1e0c04150d38c4643463108676a19f037406f869b0599433634c82d2a1970fb413385b70cbd432612086191f56431e7ec8810a18b2f6433b86230881430e30c8806a183163c1e94841900e210285fc5d5217b19d425a50bb8412018a85cc61f1ff942de17e86b0a16b02c423e40e787da227473d40e181ce003407050b39f562acc7cf50b1847a190a857c5a30b560f5c5ec8511215b18e422050ab89aa19da854cff705160a340ce81991ee639741db82baa14f2154426859aa14b190437f8bd90881428e0c99028a1430e0c527509fa136294284ecab30101426e5598faaa133054c2448f42a12f1e0484ace7320f94176015905ca127229c03950918de619da847c6f90c8122563c487810ee239cc44a4f7b8c3e0134015841b20ba0f7403b83f9023e045c7838f7b0e520a243305067809a00ac20d905d1fc20f7403b81190b46169c10b85d520cd423624483d0a11741f43c787830109422623c85370969421e12b8ee4a10b1b6432050838f02021a840c7690ece1b1c399507f870e1b4c3994f338b4a3cca405c59b109e202a83ec26d1cf541ee73b8fc6a0f3115442cc27d1f8d1db642c876ca0ef3dcc05080a5009e0a1c17350758142013c17350738db213c2817c455205d41c62c78642a0df083c20980631fbe0f42836c4bd09d939c608f8e70a0d73f6404050698ffa1fc2833c88507f936166c287fea0cb1a4c38550638ffa1de2830c5a70c85417e323850707c540c60129030a0bb106c82dc04d00e94166390853ca0af39cc04b5055832a04fc829c317149e19cc828c66b094e1442827c6d90c6941360088074a09719d42d950498b920fda823c3dd208b1a5c2d6504388fe0f8a820c6dd0c6540fe136903d0f1e026281ec613100d40ee7ef83d2a073037c34c82fb05993a861368ea11b8940de20383d08f7b1ef411b5035906613b2819cf6500e540c63188eef20251ef63de8810a05f00dc751502d8e661d82815c3bd03cd40a60ac8efca04f088415d502589560fc2811c287062d40860298267014d407e24b8676a03b054c0108086a03700c41f150198c66405e21d84eea02b056476446f789a61bda0c5c18b0fb1404e24483d4a02321d4328500f8056013420d8076a01b12f43ea500b8b760fb2804c3ed0ca221d44014fb5874e3ed2803c01b01014016018849b07c5400e14580a2a003397415d4fff88323de27fec5c90cbd3fee01b80969ff3093c7d547b782261eda7fbc28b01493f1e01b80988dcf1fb43734f0f80a6029a764c0af01bd399e041800101313716309826d047132c63698387062d32b613a8e7a993f184413a865297af17241fd48a980a63e1a453c217043a0b9a44dc0530141225e01b87811ce6026244ac099000e08da447c01b1e1d221e0238ec8910b11cc733488380463ab2440c4431b8921fe2218cb090f3110c65648498c4e3f1a2f0c5df0bc120360ac88a68fdf2f5c2218c9e8fbb1fbc3ee47a38fde1e8a3f2c88f10191f4e44787d28ee71f943b947bd8fca1ef23cec7e50f391e5e3f28796900f225c4034009912e0022417c849105d20964248824909f21e442740e9913603a2426c89b1099211642288a88fc721143f14801910e20023eac8950fa91dae44a876a90d72254435483f912a20fa334c8850cd1203e4418668901b21fc334480b910219a221ec80d08792026405843c900f202421e47d7901e10f23eac80708790b663eb82d88edb1f5416c40098eda00223b9c77300111dae3b580089fd7104c2cb801f1c4939ee2278e7a9fc300ac1ef4f6788f63d9a797c3071e5d3afe2098ebe9e0717fc781487388fe142a438c6530a5221c4421c87310853f7e3f9877a97b3132c5ec4fdd85060b9a43ac84510e93f562d085a90ced3f3e38a86529f07131c2b08f829f830a2c32f4fbd84ce1942716c1191c593ed61db8f649f5b010c3bd878f0ffe0184031809701320fac076837703ea3c3a0f0c77b0f1e018404b8105030607827b2c0491ec93e761d3828905753e4e2db86089ecb012c1734e2d9c5a037a7a0c6110ca53c3e7cf80611d970bcc7434e2f898e158429f4e2d802201ca713cf0f042538961e98eef0c6138060ba88349bfb100c0118d8f08bd371600d8dc48eff) (ReplayFast.packedGroup 6 0x165c20783d2a58f167c5ec50f5804643d2962c7f507a503ee07d8016a587338c1258cf0a5634ac459040f981f2005a960c03701294afe224809a813b010c227809ca57b104c2068daca577103c204841515214ae6224845ea56f3d6c22f52b5804a0f4294ec45f004a48fa94cd29d25314ace1078a6ea563093c1268b108d3f19f434f49a78bce269a3edc7db11314abe011876f07a14ab6221845ea55700dc03152a980aa0fea837c01f20dd4a9e2058ac0a54b0aa48cf8e7aa54739cc73d52a18be63c7294fc40f081236ba94ed29d138217bc50a529d8be217ac4de529b9eca01e294cc9b713f617b44ff52978f02020a94ac611088e1f5282bc03720ae1e02295c183095614aa949c24f0c654a460c1853ea51f054c921928d9d6a13b2945d24708064a2640a92878fe62532942c4bd088a201a941cf5524794a063c287830fea20541e8845d08fe151c289527f80860fb293ed2491f5549ee1c48292a4f303f40798074a4ef008c8f152759d6613ca939c02722ad49c60bf926f84a6023a936c00d011549ae182822aa4d33e3c043526787620ae2932c15f0e21498e02183eaa4c3134c0cb853ea4bf00ac20d9164a4bb114430c8fcea4b71b8c2785259907213c292bc41f08cd49561e89253907213b2928c11900520e9c1d883b7219e3d940569092a49f064c7df524d850639c2925cf5508c1415682a813aa493006c01b8fc7012e3e7c030837701d60a7c0fa888ea48f100c8de5245858a037211dc6130475490e01081530101490601e83eaa47f3d6c1e8523d8046020210ac1f70bc6085291dc7310e560b6c33586b0a473100c2038aaea46f08142ea523589a604f2365c01703fe0b9a364c6c90d961102919c28f033a0292918c421009a2f5a917c40308b948b60ba850a9e033c0c78083e08ecf1d9c3b286891db948ae02980a2a4531cec1b983a0895319ac337853109510dc61b883a09e531d0c17886a11e520e82913c44908be470404c52258c3e1912363c6c70e5d3f4625e8fd090531e143c187f510520f4a911c4c708814886223845ea43f470473d521d8a92116a90dc7210cc5486601e900b242f46d443c52158e2a2842909c38d0e65484673a915ca41f11f4868520d847a021a905c60f0db21912904c169011d481e285851309761b64902c7d510be18ca291c5231056199e2e08667095907b60f681f9046d480e0f781ed0f6520a601e877b0ffe018403183ed05e620a2900c61f0c813a3e01e84bd1d1d25464a88efc8f67084c3d9859aa3ff00f484e801f0ef61ffc40a806107d611740838551037e02047a1878510421fd434183d2a207440c09d51fd887e190a8fdc15f23f31334285484d84ce39ea3d9c84d0f6547de21f850aa3eb013c77851f38abe41628f8c02d02f602228f7c14309dd43ce00e90f2a3db188c310901f893e407a8eec02f04ae169c8ee51eb89a647a60b08efca3cf47947aa91bca3cb006c8f1c14d010147868dd845ca3bf05d487551dd81120f8c2838648a3b7133409f51d9a0ae1de28ebc43d1d6613aa8eac159032e3bf2868c6490c861b2486847b58f6a084a8e9c5a7200947462d38ea8a39f067c05051cd8df215b4287843f0c81472e33a8628a39314248e3c6230c4212642498676a38b39d483c51c3a0ae204a8e0c797103946fe4098e731ff546f62ab845ca2ef402c3089176a3771dfc40e51a1a3420fb28dcc03d213b006c84e51b78df214228dac801102d46ce5a784f2a36318c48d7cf6d1036117a8d6c63105ae020a8d5c01b10fe46a67aa8082a34f00743be90f2a34b008404151a3803a46862f18e9aa33f39cc3df519d8b020fea8cdc55f0a1d466622981890135465e003916ca32b39cc75851938fe60f428c8c61f0cc1463e28886c90c5146363cb8810a317007c22784071ff63d1c1e94fbb834e3eea81cc02f2071404634c82cc8faf40443eb518988663ba2420c8410a4d461e20083dca26b090c89a518584120ada8c1c44d218546063bf8062835306a4050517f800a017a8bec5810ced45ee26884cf22a145e630987d4a2ef20044044e8f898212fc00f840707d6018407683d107a60fac1f684870afa3a3a81cc0af20722682872c42721c945d62198f78a2e706ac7df51718a4e12ac1fc516f84ea026a8b6c613048608da8b5c26d22d3184c11b5167827e440409d5165809a0fec44383f89d471154751516382d2022a8b0c489129a20e4836515f8dba1564279469f85da1a7a8aec27d1cf5456e1728292a24f449c388479b8fee1fec3cd877f0da71b4c063508d8a1e142c34986c90ced1b4e0028060870f1b4c1c3872c9fbf00dc01290f31fbe25324a8c385027d2536012908c87cf24f44a683e712a145660d38fbea2af095c046515588e612928a9c3c90c51445e0c4854d222d3f9626b84d522a122460d384d3014202942208011050e3f940a0418f9122063a8a8c5a30b5619da8a7c03d003a1034805906321e54536759843ca29741b48868797107945260c1809aa28f21d43ca4faf9f5e01d28a2c2010b1207ca8a1c41b1ef144fe0238fdd114e44fa8a0c2e7227f04743f0513d81fe12e289dc6110c61088e10d8222a2731e0c7bb51378d2216b289ac6131d7944ce22887d49fbb02847ee80a2a2631254869512f835206ac1734fdd87123f72836c54d20d944b600280c6a257)))) (q (q (ReplayFast.packedGroup 6 0x3a92a0dcfbf24f63fcaa0ccf3b2039505e12793971eaa4e9aa0ac7f310d9504e01584271d2950462dd895ca637009c026841f2635465e4098e73102a3a9c136919726b5503e1338fc683c300dc0f0540d89ee1102a05ce5d05794876222921ca81311fc95753ed888a4fb2a03c0372219460625e84eea24f093c7eb4f818826083c8c08ebe8f3b05a4266808b001a449a369c5570822007c244810902923e043bf879d0da550160b08fbaa6674ccc43c5403882e11a2a00c68d0d594ffe8658778988f124c27a8c46a30b099c8c248fb84c623ea9fec01b14a22acc99153fb897a112c3ea53f989ae029481193d4a7ef197c331838d0c4e4fd629a872ea2ef10348bb51d589a647529f9c4230b4e0f7a9f8c4bd09e14bae27684451d664baa8b8c45322e14fbe015841b07b946fe22491bf23794fb62a8845ca4c7101c93153eb889246f29f4c453012d4f9e01680889cef09b473b935aa30346043fd53e588e612ca9f1c0471f7e00ac212846703aa01d29f0c4bd22654f7e204900aa7bb103480553db884a11a29ecc04720054f5e1a790a0a7ab02bc09c53d38e623c6c1c083689d03146c98247ed9d0245a233cc38305210e86178867906421afc1d087ed0dc94f4617b82cd8d2a0b323acc75906063a5a9e7c6890d594f3634a8708a797077415e53c987161cc238dc73b0d721c6a9e3c3830cc1066e0cd81a121254f162249057a0ae401a9bec45526f94f0e1248d289e5319e479453c18a22163c23f83d4a77f1bf42875121803600dc89080629e2b0be478a53bd9a9e103c6b353bb8b1e43d29dcc41d17ad1f4e34793b8808300fc02087d2a0f71e0473987890ee241ea167c2fd059d4ee617e86b2a76f0bf434782cca197113c86553b584ce0aea9d9c6fb0c894ec644f87b0a75f1c1432253ad8492021a845c24121154eae1c4807500ee49e47d7811d03f60b9a76cc68d1db14ea639281a10a81227644e900a9dc73b6c771807a86ab0d541e253a7829a02129d2c5470a81487e90f887e85df0a9c17782a8a74705a4044536b889200dc107841526d51c0e3818676a743131c9d052f180724bc29d0c55d0a814e7e0b08ef2a33f40bc13a919ea73b4d6c966ce7325994e6e1369399a6b6467e8cf82a6a72f155c2305395834a02bc8924e8382923a0a9c9c6eb0ced4db601e840b26d94e462b28466a6db4db443c538f83e6005a32ac0531036195443a843b0c9d4df69be8098a71b013403b538b8086402a9c4cb4f09dd4e1e145922aa70b00fc0c28096a3b347640305383806e006c22f88151026205c3c18e730efa401c04b806102864e060c1810503c54dfe057902909aa1c4483384a101bd4df63ca88750ca54dee00985af07f54de63a08652a6ef11349935375883e4dce02683faa6e316042e9536f889200dc22f936da376018a9b5c45f23763e7a9b4c40b10f246ec6255063804e023274dc03d081a3a6c831900aa6cf05cc1298088a6cb05a441a53638166064409d5361829e37b29afc05317ad4d760b18fbaa6b709b404c52ff8c324bfa438c0a10146060c1338870a6b3492c92146559036204c43a883f0a5214940c184ab014e0ffc13385b70ca94d5e0e8889aa6ab15249a9c44508c14d4622384451bb547fe22191fea69f1b8c3089268a69b0bec06a8126a69707dc2e1c57d0b854d260c489caa68f014c2e783faa343007c40a8813102e1fcc3fe877d23420f4a9a2c44708c14a4622792909fd7184c7f553438482020a9a0c6110c2e202a99fc8a30e354cf620792b72591432e0218e730ffa432c04c533b84b2023a155c3970555313e0a7854d097a313a99cc14b010d4cde31d89aea66b090c309846126671f7c3185331803e10441e8532f808e3ebc7df532d80460f42995c4271fc14ca620b83daa2e312f441f8e730a9a44340c4803522e14a463fe8e730086498c04b84ab25214c9e01e83eca64b15742335323849e020a439c14310e53e961278fa489d70f4441c84eaa6431fe47b6862ea63f03fc25a531d882e0f7298dc07507f203dc7ba5319829a41ae277906b10794c5e08281e8a62b134c2579313816a11f2988c56308c94c3e34984a4a61b067c44d530b8df61922984c4c70abe46da983d28d01094c160778e6c8e2f1ae438b530380364bd2887c055221d4c060b491f8a5ff1c5432752fd806e427297dc411006e11243c087851ce61df404c809700c64b6497cc0eb06ee07d4179879ea5ef00bc1f152f5806e11248f0d1e100c14bce01e840700c14bc601d8f18a5df11341f552ed88de123a975c81908b91f3e2f6820b0f9d4ba601b84491ff63d7c96c52e780a60fe2972c41108b90f0e20083da82430c0409083c2a5c70c7448c52cf80560f8a961c44f24c54ac6224845c965f05440404b278a021a4c3834b078a6a0e3439849d182fe02224e6c3fb096d272e01b91d900c527264e492cf256127264e48249048e2c9a4e4d2c3165d1bd637a8b06938f05dc1b449c5938a27444e4831b139927164e289cb064a271a4e2c321065e2712970d2dd1bc24b7e2088daea5bb101c2058dbaa5b737346fa8407158540ee00f903b25b103c607a80f1002d4b66208801f00c14b5e2248098a57b11247b0c0371ec2026295dd2bb257a2a4a96ac17725a71bf428952d18286144a967c24f25854b36409845ea5971e0c40a845ea593) (q (ReplayFast.packedGroup 6 0x1fcc3fe877d07a20f4c993924121e61a0c72d92ed104a216aa92d5251a2955067098c4922c23842a92cb192a4a31ba8adc2e322b554fe763916caa7b165c63a55359d4e45a2a92d1592a6a15cca92553b929a348aa9cc025267954de08e82e6aa6b009c41a808d2a6705fc12e55318b762d6aa97c6190ca154b622f8fa7054d3a360bc8088808b0114746426b847e0aaa134c26904d61f421f4c3ed07d2193c02292950d8614747464091849a0242081c7fd201502b608a80ad020535ee2cb8613048635ec0018e24aa57206ca94c87516b5549e3088e249af744d46bd916caa4b254ca91c5511f1954863ef9134aa3f0e0c1494b5b8c322d6a7dec4470c223ef4787502183064082a8ec24d10c91e9e0d387a6aa371b7c31953b19ece005a745c2431d15085630888751f0a3db4121826f227618cc3298651054e0aa4177871b27620852a8cc2672455545e1378652aa2b18449024887910e345281ac4bd0a9a05242449034aa274a5440953a58c2220544369345274a194aa88c403168d4e9638993a4aa1f05a4a86c4cd0a21221e20188871a0d542e0b3825c9f23313c3718f90aa133d343e055038292540aa83c0af02c2037aa81c48920d904f6266813c908312f42a68840a90f134ca434887910e100402983fb0b9a4d7c6f3527ba11a11026f3c89b24f648aa5adc26f0ca12d362018df2910f221c2008b4d16b6540c55acab5080a104c54f4ab59bce101c55a4b5b96b610145a24b4d880210442078403154e2d34a81c047004e4eae7df93ab1fe5221e20095032962014c1fd83f9110e2c5aa81c401081e540c02983fb07f2221c58f550582c24f52a81c4112a03103c56054ff8ca221ac3df54fd881e2d9aa7dc14b039151fe30f947ea72b13349ca5129899a44a2a7cc55929ef0e6c0e454f5808e014c21854f3850e02941bf82b8a9e304fc05a90d2a9df052c0ab8ca8a9db3ad404341a9809e06a2a75c1a7114953a60a58c8aa9cf091454754e587620daaa71c43f0c8941de83b94e185ca01447ee54df850e0292a6ec053113606647ee54db80a60ffaa6cc1930279322e645815702a62fc2645cc8b02a22fea662cc8f02ae3312929c48924a62532a6bc473094141460c9880d099a057c388813d002202d4a698317149e414279ecf3d010d53561228cf2a9a70a1c0ce80a6a9a301bc03d4e51888e111472854cfa4560a1c141806f08425336738807aa997111c2218aaaa9930edc10f82bca98f110c2228aa4a98b0954a61c7050c915066a0c894ca983008c52dd1a908bd295652d855514a9527e382949f297539a666a854f199533362a48555199903e6037922b050e51dc89f406fa4560a1c44d8047043a03e403783fb07f203fc73440f9843a088491582870506226c9ec804722ca520c1ff85af01f152fe5fc94bd82a23222a5dc255275d52e60a6906ca96f190421f8508a96b111c22d54b3889a4902a2ad45527d952c670a8413155d44ce25e8619226552be3c2877d0f021ff42258c4b0bc64c9aa56c03d28ad3a5602380291d2952ae27784f3086e0f3422e4e538aa2156c72954a98142068c7ee54a78806117aa52c40f08bd528e20192ac8e97057c0c9874b0e2142ae26b90aaa943011c6ff549f887e143a9a9c55126a552767ad8462a937008c9a15499887e191aa4bcf552685525640a9354a72b3f0c0b29394a92744c4288549188d21804754548f840a3a5c303548da4960202a45c43507f552260cf80a4a90f02bc0a054858cd619c42d850759ee641d207ec28b0c3e3f048018661056e0ae405280fd071a0bfc734548381fe0b9aa40c365025e0daaa3fc5c91f81444615b82b905fe08aa819d111206551f6382817719393f3e2288fce943310141e948a78b761c5450c40f9808e229c03780f8a8f70eb415e5479885211a2a3bc1150fc151d638a8962a8e7008c2019455255951c62b881e4a8df4fec409546d87a651ae7ad921ca8d303cc09254679eaa4e5a9bfc15926fd4d3e128934e910f009c4434ea184863a829e9c88927a5399e2248e6687431d0c1d0534988a64d2297fc45125fd491e2219246a077104481d5219882a486281cd03925ed51962148e94a4c7113c93153a98ace4ea2597c025165d4ce600d93389fd7090c7f552a788124a9a6e2c2431b89404e01290128b17162ca1d471b86e61c6a93fc44f24fd4d2e2f1934aa5ab15b496a46f7832e1bda7b8c5e31ee14f460d5838b014d0d4e1a993d0a8c700bc1ee40f781ee3cfa797c68b1e5d51861e98f5b2571517e4b2893928bb1d0c4b3545ba8aa117aa2cc3b10579515e202900aa8ab3d6c1e95453883a11a28a4d1491df9514607981ac9f6f13347db544f873e0aa214cc37d053151363829420a897103ca24c3d3288f3d6c91054458322077aa21c40f2441510626f862ea87f107c234543d809a37faa1dc6d50c5150e6014811920293cae795865ca79710a403e8221279611b2a1bc195074e0792a1ac41f0f1950ce2c085f51cc143a601190e9248550c62aa846090e74cb4439923ca85f00bc04440c5821203127e1c1651f8550b620d8fe0a85710947f0542989964542a13c03d25b1509694491bca847110c2059326a84313340b58510a2c305248b0541f82ba0c4c0ca8138a83b09640464ea58a9a12f494747c78aba1f1a6ffc0291bfd2276021844f113a) (ReplayFast.packedGroup 6 0x572c5d1460b8b92182c95487231cb92f5e5eb8a66abaf099c15a55d588aa574e13e8895912a020aae8d0ab0281573e5e98403178d57362b7846ca01b114c80655cb8892571e04187890f021dc473995c6a47f48fc22f55c9885211b2ae3d5890131571630485b724fd57060c181e4a71b10849c64f0b82323c2a9a7c157269d2f5e6c38bd72b81570e26f87d4ab83361c5d182491f561e0c40a92b91a29464e23f919297af104468a460b8b922f5c30592a900ae1aac173872385121c8c33145b38c1a182c2c085b2ab7f008c04187811ce61e143be803700c20414031820903ce0aecadec18304ce4b02addc18303c556e6075837704fe223aacbc0232b2d56de2258828ab6b1e0c3f98872a76b00dc3bd878f1f3e3f1c10493b4ab630924041550d8286079204ac18301291ade0a686dd0d6d53ae01185090a1e11fc0a18f3ca75713340b5850ea74b011c9d551818ad21192891c1652a19170e2ae91228387070c66e4517a4623392271c44714b5116630084348387070c68a42158a9a46020e1c1c300460854ad885dd09c61004208840329d634a412793230b861e0c40a8d072b6a014c1fd84590b6e34ac28b8d248b87008c99187830f0243840cf8ac50b863c3c223929504ce12ec9d242158386008cad88d2926461e2443a84e30802100c10a8c9b00a64d7c1fd8cbd0b6e111c5ad421589c6070c0118d2926461e0c40a95b129d60854adad3451a55085601193230f1253ac3c1881526a6104422c82151a5556cea8c957ca9d7100c200935f1a0d3e9626994ea89c7070c6948023049e296c7d286d9255e4c8c3c1881508c6138c2a3847f088a34948918d22ab63070c0118d2926461e143fa92c91a4d56be0b28fbaa5a705f496955ad8c223af250cc0230b2e28623dac823021a1ed292dc489097a496a1bdc37b068a293a289c1710a2556ae1a980e0a9b3057c26694d8ab53054c36e9268ab4f101c6255543aa860182ad2cab52b47532c44155a1898a1ddaa94d5290f11567e1cf81ccab07154c1cf81caa997165c68d46178c2e13143ea4aa5840a176242ac4cd0281145e30880830f121e043c18875252a2054327851708c1170e01193230f0620543c488751eda1e0412794cb155611843089295227618cc35e85990b26136c5519583154a145c2618f410c9e03a413888550b85560e25d819f274a099cac1801124c93b367669322aafb111cabe559d888e53028d4d1a92559566e011933cab331ff4a115597888620a2acac1770a254d0630a9340ab270bdc1735591a596469272bc4451cad563e2ad8462ab1b014c1fd958ba45608146f35589800e45a2ac3c0b1094156162b084c7171d560e0cf80a6ab03009c533557f8b6e1f5aabec6110ca1070e0e18b19135b26b46c5557b885a250aab7c4452add55e63098e24aaef028400880dd05ee077aabaca672ae7009c6c555718fbe116aab7c4bd25a24872ab6c047051a48cc7388074aad704ac4ad54cd84465332ab4c80710d9216e01e801f00c649041f6942701da216aab3c3030c0d49960c99264aacb0df414941c383863452ab1c61127c155860c18fc2aabf11cc72f80dcaabb0424624555b8ffa3a3c3ea55458c2211343ea55258c221134403482f905e4c123cdc01f0212253424481490f354b667c29544910f0e0439841c3aa4a221c0e192d8aab3152422d92851029555e00f933caa3720547b752d1a07a205293ac4bd2079389e7b881f7021a389a80cc613048e546a0e1c1c319b93b7e2ab8d629357184c9fd48a3929a12240a492750fed1f961fc83ff0b9210d238bc5d107fd070e0e18c6e8db7122465a44e9996a1b8c64441c394ce070c69484e91ede348a274c01f102a206c40b87f31f0a21d43be933107a61a0c2c98d230da655742ab8fb31e9a40642408f4d0c26090caaa928520821b6c2748d2b181a33ac6928d2d02f21f9439088a30e2e26aa42dce6d10f63dc20e1ca671a52070c9f684630a8e216c692930108fe4cc43fc8f6d098e555436c8c0d02f6143a42dcd250212131c980847f2662556c3fc81431eda556428741ed9ece039406f82fb1dbd070e69488151e9a3a9c3f988170efa20743d781ed0386299c40a87f3266211fc7a695550db2557c60695571a49070e533933108fe555436c81c283db299c69488150fe64cc423f8f4d09b2555436c92d103da3024ab084c72a8d07b600f88150fe60f4c2c993310d06205c3be881b10ea3e1422181ed10b5558660495571a15557e263954718194b4640a87f3266211fc40e87af102e1df47538f4d021243cc0338007006a4b42aaec44703d9070e08490f300ce001c8b682670546070c787555b803e1e6c9985557888a555aaacc6d92aa9555e7a686132aaa201c36c84bb2a8d216e221803d10b5555630982430c654b46309824322da18cc13382a30db2029c0e1c1830396070c2a392d0aaa72d6c2db83faaaa30e5caa2554f8416429a8cdc4c723355536237954b901e4bb2aa4c6110c65406612686e3029e4062aa3c17b0a215516137823f05511aa63548606aa8702ec3b54b0582c22c12853c57d214e170296ccb2d16d21f4612f8243120107b630887f326623a9c7a6824304de45b411c8b5b100e18cc17782a903da001c35f836d08e24b6407481070fa1147e28f880690b7007c43c936d102a204c40b91a10416))) (q (ReplayFast.packedGroup 6 0x103c2018411154d218e08b8e7d2456532c20088631ee657347424f73822e39f49159623299539f6a65840110c63dcc7eb95cd0f1a39f4124943d1e7638e27ebc1171ee6532c20093e1023e53447eb53e19ee6532c200886327c25734b0b53e19ee6045ca6594d129613dce08b94cb08023dcc8708e95299e587cb1482492c5655ec30893e10f024074605840318793dce08b94cb2c7258dc20095cd043e0a0c7b9889b2c4558e608b82870506532c200862b079658dcae69623261a226c9738199096a19bc2d986ab20e958dea6588632c6e514c742563794e61044690563582ba077aa65c1172996064c7fb562f861241d2a65d4cb1a553b7684087671dba19ac39956118c223d12841d13302ae420aa65c863299656966c38d2cab3b532483a54cb8492567468a54c7877a0ae2431c11710c6531ca65828b27b25692a65c117249e045ca638863299656969159610a9971004b088283261a226c02992e707f6066485f54c7822e493c08b94c710c60f2ca65828b245655e62188468a997092443180232af2008c7a09526a82b505475f54c790c6045ca6395a50802532cb07c11f1fad532ead28401298e218c08b8ab52456014c1fd828b1dae532c4ad55a58492531c43181172b4a4f64b0755a58492531c43181172c5e0a2c91595a4ac5f218ca6382492c1f008ca6595271a3d531e431811729a258d412494c7022e4f6443180232af3583cabc54c7822e218ca6882492c5e58d40118ac5051648aca4494c714b558be1e5962ea9a310042078411169a2b0408fd4d1023e5372b1ac0232c670924271562f80b6576ab0ed57d24d321d440d922090c7218c200846924d1580655f84071be149a6431961d022e49a4b00957b822e55ecb1193d92c5d55ee20094cf26be5892934d2692c464384b145269a61a533cb104863822e55ec854961d28a609246958863089a341a431c6dd00461844aa4926910be218c3ea87f52c6313841e85627a15234aab0ed61d080211a4b0e81172c4e58ae2008117008e533c1108077001a58aab17ce192c5b100c6fb562bac564994708562b880649946f756299c26100c6f85627ac36588ab12ce1908222b12b11d23907964b869708aa0ac43384c2088abe83a7409c0e980a6ac3b5874abd561f88523efc03e81d508d958766c98d22aaf7045c85481172af6533c695811721c21fbc692961d2c323452b0ec7150c22045c023881b10ea194c1338193014d55ee1e5957b022e586e0c9889aac33153c22d543dac2e1004723840518be50f46fc56179c8e104c5634e859d0a2b1a79dd01d1e76404ab0ace33080a37bab09c4131c655846b089613080a2a82b09cac12c23104c2038df2ac1f165c6a055cb8826349a768c5c920924aa432e8f2b1da1282e38a8a0a822f572c08b840108da15942b582490c26008c04187811a462e8c8068d24ac1b114c3ea560b9ce641e4695560188a25802b04c6dd2a91581e7238ac7246237e2ae5cd15022e103c69381170822100cae58d072462299a91ac1832469572e68a8d2b0492008cae58ba2887b10f4b01ceb309e1580636e86110a9612f49f091d710be0f34a8955fd8ce61c1aadec71526f9568eadc8080a21f443c25883feaa27184431753b5806e43e47cf8105041256f40ef51d9806e476208bc117249309244418f418b2e349a4a2d513244123ee3bd878f2491045e12481168e47112495c91c10135045e5d187232bea34b414e88fb022e364c4a283b11a5611545338e979f561e0c9da49458bba18ac011870d128a57f4ad18a5e822f23ec1108429279611b403d856b03b2045c08c811f03ba409c1338e970ff23db443a96010c2211547a089e90e7618cab00cc17283234d274bc62b004601fc1e9858f0c12183410290b71d2e0b9c1c1836704c523eeb008f13053a23ec0b796030ff63f64b02cfab14cd580e32585dd00460f4c1e8858f08fe299c7d595ef1052041468380e1083a172485b860491f7192c2ee829d0c5601fc5338fab1052341c20e88faac03364c60695ffa832348a789c221085211b403d8117023e07747899026a1db107487649459b3e177436f8ac51f562514414841d1bed57f636f89609053008c41455fb898e4a42afcc1711c5957de7538236abeb09245d195f39a2a57c601195ec9053113c41455ef9f562acc87c55a3ab723eaa815c8151e9a5522756c58f1d592f5e2078d148e472f5c3918d27081e1004ae68d14969b2d347ebce151a1b10146f04bd797ae1c8cad18fd704920ef42b795cd083e008c686859707a61fc43fd8e731fb2021c0a181e903ca046403881830576099c629809d1a1250646044d0dab9a107c2b783bd004640ac03882bb04ce020c3c08e731cf63432815c3bd004607a481581430306021c3c08e731d623432af6c44914b5568e3918fd70492568caf5c02308924cf469355bf809a10aa04ad5bf047a0af415c820904ce0252af4d1c51f55579e7399078abcb1fec7ec95e384923eaaadcc455006e1e043c28e730efa025c04c95b900c15786af081e8ab7b56f415a4095806e44847cf81430ef2079473980949e273e7478955e181e607927ebc2490e463f5c5f155df9026205c739877d2491572e13e95caabb710d44a1472397ae1c8caed55dd9c22122462455db9a2a576621495cc8e470ef45eb8221057a08f481382670046) (q (ReplayFast.packedGroup 6 0x8c08c82b700e6099c01a80990f1e1e0c3f9808107a2050c23f8e2c8463088411e823128b231b2118c221047a008ca4e9459046243d4040858f0f06530c32488150df658f2118c221047a5274a2c84490046050cb208c712956590c40a92b109ca155426e83d10fe21f54118914929c61bec65f5643828608f43f983d307a2163c27091fd100e08c48a44efd83063bf2b20d4c31eb7527c2c7854707a63d6c95854ab8f1e39cc3f9881307a21394958549d8442461611e888328b232ea565cacb175252ac5dc4acb812a2b2c5d44b8ba93a0f4a565c029047a08845658b8b023201cc7da82bc959708f41108a87a8b22e2204ac023012a2a1c5658d9515162eec22495c127692b2e54380952c82346c11e96432c8e112401190f50102163c3c087850f0639cc3be881527d653148c28acaac8f5704536564197522a1e04a96471b2a08f40118b9b08925904b2590f50102163c3c087850f061924739877d102a46149f592b1150e156cb26c6f91b41592e52f95c18892008c7b995c125c959066ca88832c822a32b24c55b2561591ea558d15047a008cb21962b2c8e43d4040858f0f06530c32488150df64fac958855b15a1591e11e8143029a078c5345645892a4312b15c23d0892008c7b991e725f24ac41e995c10b1e0204a6187832c55590e4418a6f2c83112444180231ee64ac4b2095c1836a06fc8ec54ab847a220c5d595c121ea52ac2c794c2ab8308f40a68ba52b77530c38294bb0b4a44c4a1054938dd219da97cc7f10ff639cc3bf9184812b02546ca8b9b19e2297c22480b7004600dc9b183d320761fc43fd8e730efe3f1c04b92f925554ed6040878311f54d8e2c7823d08923aa4a6a95df244133c64418cf0812b02546934d3fa1f211249588097020a151cadd4a59910634fa52ac7050c8d025604a936314b24ed42ffc02307a61fd440b87fb0efe1fc4739823d21ea050c636802308924ac42a3949f230a29541d986fb0ed20af42ff8648a30b4aac8c28fc6a76b08f41d882b904ce008c0b783d30ff61dfc3f88e73276a1fd440b8a65195f1124958809b0a8e570252cc02307a61fec3bf87f11ce608f4441949314b232bcb1fc037255611248c28098a927008c1e987fb0efe1fc4739823d110605bc1d893b514dd4d8e01183d30fea205cb1f8b89047a2e849b18ba523aa48745d3536382de078ea6194bb0e0a169421f9492812b08f42c79363012a590c32494c30db21bec01180810f0620540f18c6d2c7b31ecb1e8c7083c705bc1d881e2ac87220c01196419a3a112404087832c8102569b1858f047a58ec32491fd29861bec0a1809518da31ec5258c710892155477e80372562060c8e1409582860ec4a6482bd05720824133809514e62994534855508924ac44098e73229102561338023006e025403185470ef21df473988171f8e39ec958845508a6341468f8d190b920a248878284a6c7163c11e888326c658fca6194aaa6c7163c11e963f23fa050c5c483b1015e4d8c15e941f1cb9590647d8a6eac7f220c5d541e3804602043c1881503c629cc5328a692c7b155495841e3804602043c188150f0e3acc3c2877d0f0239cc89090f92c7a08240828183056a078c13385471f8e4ac421b84ef1a2d52ae01180810f0620543c38eb30b1e08f45d586490db21bec5d08ba5175e1554a55563d806e4b04031826704120ad2b1dc8831a5158c63f99631100d58ae47d8a68a23700a403b911b00f53a0618481249cb749fc9618eb11cf607e472d887b1d01585e1c08660a1ab008c86a55f5870a06b2a65c6eb0ec9492613182b6850b0a14b0b48838492220c7a0963b2bea532c124802324920f4c3fd8fd9010e0514b1e947918154926a6582212492045c2c7963d2c7e3efc214962aac7f58ec68a563dac76532c92480470052519468a563ba9964924124802309c658e69ec8d2aac57183403d830928d157d6a65924927b2092408b802318f2138cb158c6ca49357d4924563782c63bf2afad4cb2bea58ae2148942abab008caea562987660af2b0fc1831d61585e14482e6ab6f4fac7aacf5524ed565e9188b9eaaf705140a58a40a9a3052c0a68a86a99f397415b54cb94ce14ee87e853aa87b003489253e1875a0aea897d41918e144067e191292202448a414c0ed00c1185e83c8c5c8a77349c124853b1052185c234480f829a05146074617822e31bc20e8617213a00f46834617822e31bc01180830f0a1fd43be87811106164c2cc92af053a18ac03f841d1a0e184c01e8c4b00c20824083890104c6185c69593e105160a3469280a505760eb489746178ffa1134aa294b3287a556c23892ed0c2e203a414c53b0046092404188830b1e1e143be87810ffa39cc14e8ba3006e3e7c10488290c1216dc93f8d0720f2172469548298046107468395b9105114ee29d9248a963020c3c188150f0239cc22495ef1ff606e4958543d8ffa184422694b32ab6208229dc53b1a294f8601195b68a77299c124802309c60a742ee80832b2e14ec68347e5822e326a29dc0230492020c3c1881527c24fb4afa805309c60f2ca1e8f0f1a5617243f286630a763492a1ec28b1a554f8608b8c6e9faf0ecc15a4f738892205440988170f0639cc3be90071ff606c487c4e858f0656c273ec14521e9218e389878b0e7e1d044aa4117822e39f47f98862954f) (ReplayFast.packedGroup 6 0x42caa14d3f8ef608bc004410b8216480a417c0370fe21fec3fa8e730efe205c69f475981820f4204ac023012a58ec5d18759105e3ab46d18883287e4abc01180830f0a1fd41e986830f021ff47398df324fe39ec0fc8a8b214d36a6026841f1bfd368e6d18bed1c2a527465c4da3a55e11fca1c482f812a008c7568759174658ec04a882f0046020c3c08ac11ce600dc6d19079220e3912417c0b7105e32640118083255e1e047398ac1006e38ec6d484530c82025c21f8183205136a623f8c9908d638ec2298e9703b636a27dac0371b4732e48868e3a905f38544e98ac08eb320bca3c882f2c762e8c04a80231b463ab40118fb5200240ccaf88d9529de021c3c082211bc21ff493f85b70c0e39cc73d826705761d648ae92011c3140ce800822104aa192401180830f0239cc3fe95f11bc239ec93f82670b6e0ad43ac8606a0030884014938c9f6b0884014811900e600d49c6802301061e047398fb5204e099c73d8099089237827e8c55b1bf12e4632486431d520af415b86210eb22e42657c55b1c8120beb1d8ba3012a32bc41794530046020c3c08aa11ce61ff473d927f04ce16dc7c98fa18c3e197a7c9d15d15893d962ae95fa9dfb22843ac81e8905f32bc5d18095016e514c01195ef255e3eac3c08e730ffa1e143be8d0705b3008c95582f3006e113c93193271d6239ec07681f706ee1e7c16c910d105d36ae16d829a995f58ec5d18095016e368c6578efd155e36ac77ec02301061e0c40a89d3157a4fac5294cafac762e8c04a8caf1b562aba3cfc2f3006e3f1c04b81f50f3d36ae01195ef255e3eac3c087850efa1fd41e9858f25560bcc10487fd110636ac1e5842d2b8a37826d5c6831f561e04739829d20f2386430f8ffd04ce480c83d4caf9b462e8c04a80b713a6008c04184491eb2151c3c188150f0239cc6d583bd02b250dc65795e104ce40026d5cac70aaa2af26d4c0232bde3a5c08295aa9b4702540118ead17da58ea6c6d1090a221bbc87f4d41805219243ac8607040a40ca698c22119e30954a2c4cef84aa192438090d099a3008c0ab94ed18e932360b783b103d11e8e3d1810e98eb1b847e84beda2523f0c1c294c5062e293c3118640977709549854ba9887e1442565c44717d92a362c78f9295171864aea4a59805257e24e9cfab004652c497d49cb82962a348949123061a0d3c1a295d704691e7e07583770f3d0256122809519d5033622991d8812b025406694791a4d23ee0a193ba819b033411e8023053a23ec4e589d314b243d4040858f1d5229b401195b91a8129661e58143029a08f46988a578e0a5314a5d94e30c4244242d849d391f62ea24e5ca5911f74f0c5d18a67019a08f401188fb21ea02042c787811d52582a47dc23d2b76053469140d58aba274a066c095047a033406a88fb191a088421482b7057a0df488d48fb847a4f2c6774231815e056406e40d5819a08c463380951b36082411e802319e23264a298bb901aa297c97c83d30b1e47f401191211396050c77e4231819a08c40668c668463025411e88830046085c5458bbb1b56326415b8d931b52099c6d18453097a3f1c97c878f07a6201c2c7860f0c85085e11e82bd077a0e9c15b82672992008c678945319322e6c069858f07a61fc473980d51f8e2a1206ac44f08a63632069cea90c92523c14d40cd812a03340698231042e03540b7823d02320ec40ef81e914b20ae41c4829b08d2187c7549225083e3c74735865c846308f4a2c80d598ea034e014823d0442519415e83a3075a3d92066c095019a034c0b78c7481a7025406680d31752033411e802301aa08241188a5725561dec3bc87f31ce60f4c2c78ea920f23342118c3cb07620ae40fd8a1b04560c1416281e901c253942b58693094219d414d85b11d51035611e945918e9034e04a8a59019b034c06a80cd028605bc47d40cd81aa034c11e82311596033447d4acb847a516447dd0f5047a0a742c78ea90046292cad18c78846303540f180d3047a23ec11880cd8432033247dc0d503c6034c11e9459046331c40118a4b0462163c1e987f10fe639cc47d907908a631e48838c72846308f40118ea90c8631e430784552c6223ea06ac88301aa05bc63b40d5910646140578c770762507c10c8e5d0f6e5112069c0d302de2e22069c23111062eac11e8219171203361d8945329220ae414d82e307120e0c02c81df03ca0da41b180d30aca1c0406a80cd09722a1c2cf938e950f47f49074231847a2a1a04ac095159608c47d08d9b14b23854adb94ab02fa38caa55cf5b293b56dc7194f5b80463d6ca624fa1847a220c0118fa11b2a56dc6ce949d028643d4040858f0f06192440a92b10ab6368437c8d96a93b56dc6cb8023047a13347e19129070a52742c783d30fea205c95885470ab65934287549d949e19227d0d3c302c63e8468a41e3847a078a7ebd6450a213e8611e80232c823f5c87a80810b1e1e0c32488150df64fac7d092b09faf008c11e964108920884014814d293a1fc43fa8e73102e4ac42ad81b50136099c7eb8e38a93b02bc1e983d10b1e11fc8fe8649027e45261a580e489bb10841fc4231959602541188cef09ba346a716c119005201ecadf807289bb32e4224823d02de04641d881df03d2060c2a392b1102639cc04d8267057108c611e8221046236542248c890052))))) (q (q (q (ReplayFast.packedGroup 6 0x3a567bb8783102a39f69108d2a97af19d42ea4bbd80fa58ea597c7052755047e37c94ea80fb10042348bd71a4e01f420080471d2a088403d811f165e095415e83ad17792cbe200822100f63a5403e83cb165e226c97380f3024a0c242d9866f034e12d2657c55b1a591c0e2a88cae8de31bc43814e53828204ec1a1834d057936961248d0e9b47155c7294b898ab2387208fc401044201ec74a807d00fe2e2408f889b04c603cc0928301057934fe0238fdc9a1b1c2461fc66d0c512fc6925808297ab09246d2411f8802088403d8e9500fa047c200807d0506011c110807b1d2a4f645c08309177b049407980a097131004110807b1d2a01f4597889b17124b9a31cc6390a112e26079812506020c2415e860d0c76110423c85390969047e023811e965f34540e9c4031a0d047e05382bb01e60c04092407d8802291c5978a470802011c08f807d03a610040238a47023e01f4a69924c823f100408f4b4d969a103c6864b2f8bba103cb07411f823e2d32523c40108d128d624a80b101bd23ee525814d14d121ce4ff89fd0bce26da417c697094219d42d84773806e43ca3b5c39b0679185e1ad80e28bff122471a44e59eca15743c087f110e5025604a8d26874f09146cd4217809a107c1fc420387a6163c32440b982ee0ec412a870506d6531478a9458812b02e4a3c809481a70b9416e8124812b02545d180d30406085c6248bf92b6e303a101c0d3174658ec04a82032be60e9c74b823d2986163c87a814518d90a6e11e829a874f23ec1d3858f21ea0514a5f43a7847a23ec14dcea929aa0a6c1b1cf7705b31e0c40a9220853709146444203ac7602e40698ba3012a008c10180830f020a6c5458c510c3e48c48658c3a8537008c04187850fea0f4c2c78783102a4abc23f92b10a8e08bea5b86f917f2156c62f4203a1fe23ec60540d3974602e4b1d809501a6080c10bd0991a45080e69890ff0405034eb1d80b91746085caf98d310442008c11e80d30b1e0f4c3fd8fd904332cbc6754217812a3032101d5f11815034ea648649056e0af437c83a701a50306221922e817b1b2c10182e681732e8c05c80bd0182426455e40c1a132220c011829d006e4274060823d0ed6085c0a8858f07a61fec3bf92ab041233b4a2c8c708183008c04192af0f0a03049624217806e427484c963b012a220c14e876b02a2365c0a1823d1d52192465a823d28b253241d882191dce0ae41b18313053502f65d180bd012a0b6404a8a3d047a02e45d180bd012a008c117858f07a643d43fd877f2556082410b9459101e2fba10bc217191653a40a68c24842f008c3fd877f2556082411e821728a64be40ab844f187d08be11e963b012a43fc7548023053a08bc6078bef182e56e48f2422fa8b232641048c112556303c60b91330ef102e65d1888300460a742ff80b901064abc3c287f507a6030453340b98bfe2e8cb1d80bd012a08f405c822f0b1e43d40a284e5148e292a272c15109ca20ba117d4c5149902e64418023053a00dc3b5909d0c2e163c1e987f10ff639cc3bf90f901721dcc1178fc708a6349464c8c6e8c2f53146c994be8bff2e8c05e80950bfe0b66522802301061e143fa83d30b1e1df43c087fd1ce64abcaf792ab05b2082430b90ed1879185e73986168bff025451e8023012a58ec2ff858f07a61fc4739823d174643fc38292250c2d17fea6290fe89cb085c2b5860108d9042e1228b9a817b042c55784e50216008c05e80830f0a1fd41e992af012a220c14e80c1189113965e9810b817a220c14e8ba314ce008c04187850fea0f4c95789d301831a0c04187850efa042c3c040bd817a3a5c05e80952c76139451a823d0182291ca62858f1cfa17fa060d0991a2d02f627280952c7628d405e80c0949b091452f482faaf60544526476b8046368a060c23d2c76008c060876b010243d43c1858f102a3aa491094e68ed7054452f40c19106008c14e8da3006e112401180c10b1e0f4c81d87f1017239cc3b5822f1f8d0306b1d823d1d52008c9b1944929a902f62729099012a58ec51a88fb14d202f447d90992c5631c205ec8fb21320ec455e823d004600dc8008143105e0f4406080bd21f234fc95e4a35a13228d45ea8e97047a2e2251acbf1177a091451a4bbd847a36ac80390f50f06163c40a8ea9048a48845de4dab82a22e6a5c4ca4717112fc684c8bf1174a2e26a62858f21ea05145c44bf1a13208f45ef8a4787621c14a628177244a1694a728f1505a2290615a8a3b85ba36aa272cead2c7602542728c49148e290451d84491eb656dc64592029483112411e802314824be41e9858f0c921be48198bf11ee659225f8c24517e1291e47d920f147728ecadb8a46a41f08f447d844900464be41e9858f1776577c9588f5b2b6e15546004f5b88922fecae0920291f7531447d8f5aa407008c9da51858c3a202a800c4492242401c1048781056a39cca0744e5835e40042728c490046308c5228c5502ae4bec80344e5a00231241d881af004611245228c5525f6577c04092b10286139441783d0a003400487fc245184541ee32494e311f6143a819c2451b4129061228a40a00305dc7ad8c0a9d5b02545c14e97848a36526d2c2451b39042eaf7803702164aaa630c1511b4930a6614815718c1368e87a8f4301021e143be87810d0600dc89090f90217) (ReplayFast.packedGroup 6 0x497a568c40308122a62327c55b0aae2b422c8c96d1a3914760d380a6891b1e043c287fd0faa1df43fa8e8e808b18642dd80250806113440a881b10261fcc8c188750ffa0f441e984710c9e515c86d848d0b221b0c28e804487d31ff4308844d07d151de747903ca8d3134c0d3853e90971c146a0459da27618cc35e867f0eee212c2ce54598db213caa24c03d0806205440988170fe61ff43be83d32846018c2c785b70412181aa22cd1500de299c58c840b18de46e46065429899250a2a1ec6f90c914f7601e93dca86f2f642af85090eca124c38f8676a83f52d440a881b102621d43fe90db0956113430c91832266193c25d8a2b0e26069c2a2540fa37a2af29f1c06f144d4f668e38640a7974e5c55e53bb861a05029b1c5a707b54cbe12a85a729854bfe0378aaea5f7102c8dc52f9880e46e296ed339156643ca7ebc70502fa0954a6194e30b3e16947eb52bd89a6069c09d525f87ca048c21692dd116925b64b68cf9273e48e42038883163148e60378a66a2ef00f42269176a25f1b8c6d0476b8dbe1daa834cebf20d252b2849c6dd2a2540ce1298167011d25b64b68c6e98c3055452ac6e309e525b652a8c6100de048c67c8b19181a01bc53381091a7e348c251916102921224692896d02ce224269fd2710f39343e37188a29a0b44cc419821498c301bc2008c6108d248e2630c40108d236ea52ac06f14aa31844418c9298c3324c2038a5294ab01bc52a8883152a46e46174a5580de33e42038a6690df434c52a42b182c23be2068d3e3257901be037963880fb3be4014807501a2518a037c04700de34fc10e8c6080df01bc158807d27c633e228cc5190c9d0ac6158807d277633e2158cd1525f201f40238cf90056028c20485bb089a011c03794d304ce0a0c738909300e6066415881e70a8e52d440d88752a5d01be0379273206601f497c886f19fe497c68785bb1a0921be897925f1a0e01bc8978ee5047a4be43088027089a16ec7f9932f04ce1004328886d10de3a9c40092faa5f340cc69350bd8b5e07cc85e83fea49b160c314866b0b593416013804727b2341405392ff12b934169ec82830bb22572037c07d00de4af467c406f96324be4926807d26c63414223806f2777497c683406f80fa31a46038cff19ea3ddc0378783227e400440a93b59a064e962ad84609a0b33dc92f8d04a6c740cc68a8d2718de21fc40a87831eee303297ccb191a2a44bc92f90331a4e4be468352ff845a176403982dd28d1493689792bd249a092458c52bd805610949d2524da25e497c81980471a4e493495e8b18a5f708dc003900aa57b497c02392bd01454be6204844714b60004956d2ad236a402a95ec267257a4b162048d06a57b111c95e959118114af62dd961ca49b2c5c6368c0b1a0a00840a280870f1221d4308844d0b7644ac328522f84922c4a907d3531b9144fe1228ce6a25f01f467c503380fa011ca098cf89e2b0954a3d4ec58042301a761c7df22753a361298e8c9a7f1f84a3b811d1fb9073e26f83ce80fb01f40e78ff320c60a0c14382ad225d073e0e7807d080234fc64341cf9d86073c03e4ec380fa30340238fef1a4a31bc8b093651a45073e013804720c620d47f98fbf055a073c0394d3fa0c60ab47f94bbd968e10145b34b7595e625345b1407d80fa2c6252bd27316310a6e223844516e9071e32286490c4216c203ed24f00fa3efc0d18ff3050e44fa07cc0f3219d01f65de83cb038e03e4a3c93d91fe611ac143807d1f12456452b857480fb071c03e829b1e29295e1d9900117761bec781948520590a6e011880f010e1e143fa953b1819071e0e380f928f201f49e1823d07963e2438294c52976538c2c786210b621a5c14d41c7977a03e41e581c71f7e3fcc057846b28f2295c76180f3023a34fa761c0290fc2087415690cf2066140c07141c781f251e403e80230796071c12a8705298a52eca71858f0c420f4c2d887fb0d2e3f6476141c781f211ac2a38c531f7e060c7628105181a008c90780870f0e1eb46758c6f1a5a0e6c0e3520f828a52f2762d3d91a5601f407c8c5308d6328c234841f28f2008c266920f0a0a3b144358d271a4a341c69685bb25fd483e7f98287008e318410e943d00e531867df8ff305062f72614cc2902a63182901c1932c693e261228cea9d830c2c1734ead8d560c2c169866b0d2a40b274ac3bd0ada07a207cc047132a03e45de4d4180461fcc101429b9d8243d207cc0471fde3e2411e8c6f1fe60a1c756807d00460f2c9ec829b1d2a03e421587ef04421f8480082bd023a15e48a08d410b1e0f4c3fa88171a2a548c22e514182fa527a74acc6f00fa4504aa091410ae60a6c6378ff3050e3ab403e83cb27b2548c901842b00de40043988e9512b2305c60c87151821480e21087ef08ba20543c192771eee303a8a0c29b1f1208f4756807d07964504215806f165e40042bc51418e0a0884800857920f50a6e7c48c6f1fe60a1c1418ead00fa0f2c0238e97053643fc07c80290856088403994772a6d0a6e0a290f50b1e0a6a7c4d1591f11295e12a8a569f1331bc03e802327b234540418783102a4fb47c48a5aa25f51dc8a04a5782fa295a819d011059a192208fc4c70abe047a800c2552c511b6e36d8bf89eab3d549234f5b90ea193a78ad12f17dd3b9e0a0813b02ba0c5a756c07d1285)) (q (ReplayFast.packedGroup 6 0x3de4226806f27c6123424785a71585123e01883de891b01bc124881f0f0620549e541e3823e080c022806f061e078c246848f14da488440a88130f061ff4805800111f602022c8c611093640142c7913b0c5e094436c85bf19d512360378a2d0b7612342c88a2883c700c4226806f0f6a078c4118a6f0b4e0f8ca07847f102a1e0c7d9881f047a192436c8a4d11f62eec32784f314d1208e9108821902a1e0c124881fa74e29a20f1c44d0f6a00c40378a290aae078c51785a707c611fc24b849f0c32434c32086d923ae200e25d844083c701bc22687b51452155c22d881503c61af451141e380de078a3dac06f1ef2126c802858f0b4e18045139221102a1e0c7a68ea70f6a092453747b58106021489d8003139516fe0be85108b23155ca0f42d98dc20e6c3a6411f840601bc5308203023e4bfc03785bf1eaa29a20f1c619250a4d74515411f840601bc187811f14c22b442268a27110629bca398dfd0b1e052ca628a5e82075844ad680010206217a08fc30f040601bc788806f008a080c1878591023e4f8c526817d03c5047e037804504060c3c2c8844d0b7e0b6408f8fd71501047e7ac85470ab615448a08da1023e2a2216cc14b05b202122dfc20327c516f62d292c68b2316442cec06f14dd16460378f1100de28844418a60861f080c97f427b8c224cca101c27b008a0ac413d8045005a455c7468eed04061134187840b19fe33ec35e8ce6861f080c67b427b808a113468a840b0b222c648f3921904f61234719427b9a2a2c6420580450b2200c414e830f0b4e0f8c24b827b0b790c3e2268d151632102c8f38d231a2a2c6402285910b3a192c187459d8036102c694859d19d516f66778cea8b23345410185912432372a2c8c045040634542c8840b089a2cf48f385bd1fae33ea2decd1504062cf4101840b053a09ec67345918b222cf22cec25109c5164600d840b2c66373229dcf5b1005123e1f29174891b0f940379174861f05f424d90050b4216a45ec918f088109ee30c803d089a006c12293390f121e043c287710ffa1df49ee932700c216fc083888f04f60c3c11c4203808a164410183e9805a3a32101c5910c32007c2038045089a192c24683e904aa080c4108b1b23fe1e0c3f9808107a6050c2c78fbb177634bc9e985771b46485469b4203803e05f438282030fe21fd43ea881709763e8c97243e9880e01bc1f48abb1eaa14ec69943e98c32486400f8407016e1134037829d09b20fa429d91ff0fe6201c99883d308e21a0c24795af104634e442793ed0b36204c2be959887d3101ca2384d9003e101c05b933107a62da434192190c32007c203844d2442164c9b688151036204c40b880710ea1df423883e9284e123c2df87b4891b18642268b170b3a123468b459d808a164458b801f080e05f42ce82550e0a35043ff94ad04061fec7ec808303c6346a2cec407079601bc2ce853b1a3916764b68b5c891b12348f245918c32101c022844d0b7a3bb401691570b22167440f8cec8b3b1864203844d103e02dc2ce8d328d7b091c7c845918b7a01140169157079616422dec5bd11222aec7aa86bd048a33b255dc619089a208458d48918c3211346ca8b171d2e4ce43c087850ffa1f543be87f51d1e345a410c407103f40ac8de45bd89b216f458c8f890d791676123859c8b7b136430c801f080e00f402280b7089a365458b814b1e8648f487a87810f0a1a0c3fe87d50efa4c9ca59847100c216f49768107103e568441046bd803e101c041878323fd167600f84072a4e48842cc8593102a204c7a687f32a4a1ff4aa4933129661af4238954a870b05a48b184cd001a04ec09f838520a501160228c6e845f163c8c440459a2a5114117859d112201bc5368a3d21b60114a214891a432349a2cec22f1a2a511455d859d0c2201bc530925f11212aee205853d2432304a2ced239080641a429e8c12845f3454a22806f045e167455d8ff121b729848438a6e9fe33fc4603908718293fc6205803d089a43cc3be8817237a33ec8438d32957701bc55d8a3d15763454201859d045e51140378a6f14d2095c8b0808d1fe229aa55dcd150b3a08bca228abb0806113460791bd0c3240ae40a881328f6205a55dc03d08060f2c1f281090f3643cc81d87790efa163c3fe881728464fb42db806f1a6634bc12b81a9157653cc72e459d845e3454a22806f0c22436c2ce840b1121167603794451a2a08bc8158a3d21b6177443c881510261ff4a1185bd1e9a18446078c071dca460c11e84bf0b3940ae03790db0c2214f44484f918aae1b8c815845a912301bc5308a691dca08f41298a5f11223e4453550dba1b628f4308844d10f220544098817181e51ee3f9877d2ab5436e201844d0a7a5094534453d807a21e48dd90f2845f3454037822f0816299a117d239288a345486d947b045e301c8ee8c5a845f511468a90db28f600f41f2801f045e205440b87f30efa30541e9806304ae163c1048b90845f345400f944521b651ec01e844d0c9611749f68547045e1dec3ff8063296608242558c1504ae0adc15e8283050e304426381a90a7a11043118ef10e5908be2a3801f0fe64cc41e9847f0b1e08bc60a547b87ca01bc910881510263d343fe94230b6e05a477c808f011608f400c913b26da163c1048abaa1b7511486d925f82d23be286dc10900de) (q (ReplayFast.packedGroup 6 0x223aa56d4b9029a452c41e800129573f648f1549fa85a106c026919d254d36365ec8d8c9e4705147918f76a2934524a10549d82d2095ca1750df8df2437aa48c58f25ed496e0aa925aa91f538c287547b849e09b4ae3547388e60fe2a33c4012621512612c89d0a88f521432054459ce6204c9cb5433a38e1102a13c04d07f650cc03b54259f0a0aa2a0fc4252721503e00580571daa0f7a9f4c42526494f8e3c08e73205e56e29e5c16712693bce0bc8ef2a7630144a8f80a4a6c71844a8e533987661d92999c1a70a814bfe26784d1087e1c8491286430cba1bcc8be4f5d9eba488a976c25920831bec91246b7849e4e9c3c487871eda3acc820843b0d6d4b1e121826d20825424a2752a7a85a41149f7528b8aba131c382817d0a1d15fe2bf862d0d76202a940c01b010d162610085890bad405e80b8634a29305f405791492251296624d8a58a4cf01bc04a51558d1a45528ffc54f23ad386e8ff8e390a92386a90bc737126d483e4318958a3ff152c2a78e10a3af390470985551c614656310858ca31f54d43c75175807a110c20891a1294945062aa8462a1f74544a1650db84922a2a868c405113932462638c90a107028c1c480a0a0d3102c22191e6a0a71564acf504f806e4fa2815c68d0d61408e12093a6a043485ca114ff180a60fea7ebc5b716b53ef6910881514b63a9c7ddc0031d313e9e2248fc69f471c14aca4fa184fa02627c8c411244247048174f5b84822a2a7aac173267524b630f9222924b01bc0e1491b924a246c18d892c9d2f169c20c83de9d1b095493345ef8bde57b2742c6fb04b5397e20a845e9bf7097c4804ddd902a204c3c18e731ccd01b6399875e80d701b403580169bb33e9c2314dd5804643d404181432501360600f944896df169c3204b3f806e4d6a568c557004a5094244843724a92a8e37d864093a710444e94a9188864a2a544c0272839261608488ac8a7b102c29e4969803a2466107936c836b102c87941b1836a06e40d8899c836b26140da8968864b24644918325126d2a0e2008ee8950309b490f4a6d887613c2517c01b082a296a516c813268928a61228a8a93f346543c049cb88324d8a4b6c28b1f411e9e26987a691f70964044489181be0bec07247b5848a420a35ed0d10dfe19222cec05325ce0fec7b385cd271d16462d290c483db01144488d1503da1af45a3861100de16743da859115463e549ae8a828b23111c7bc84c70802117c3ef85908f6b16742238b3f0f6a37ba16bc2d722751676037859d088e2cfc71595af1b611af60f68d15112201145a3806f0d7a298a2cec59d15211af62238b3f00361af43da8ad11bf51ed622386111ef2126c80284010b1e117c40a8f4d0c5e1b6489146bd9c56006c5688db28c9f10545b345af8822193a0f6c1ed0b5e22422dfc4151c6516be315864b15010f86a808a9483db0f844488d150d7a07b42df430f80a623ea0f6c06f061e192c0188053015e005c2d783ff0f6a058c0f647b593964d1440a8fb3163a2c6c6278b108b7f01bc51084471626007c2df46bd8d7a25b4325806f151220543c1803100a602bc00b85af07fe1ed4124808492db1af4037801b061e548c51747b5828600c403781ed83da125c411430f8062126c18746bd80de1af43da48fba5ce4dec9d848219cbe0ffa3daca6d0f6a298235ec447167e006c71588210d7a3752410ce2b00a601bc4108495086a483c97383fb103612d42db887501fe3ef2410ce2b003628bc2a3855b0aa237746ec92d3082a3604128811e87c3304c4488d15145a208420c8f7900de23ec1f08a2914550f86029841907f616dc9738f79006201bc9a2881b10ea55f41338f0f01fe15cc25a849707c207b42fa814313f226ec02e896c9043304c20c8f7900de2dbc4108e8c96df014c20c83fb0b6e4b9c7bc803100de548c9a2881510361e0c43a90072afa050c13381ed1e1e125c98f4a81a6ba069ca438b6f1e1e19c48114a2d9122345458c806f145a3a14ad78e97102a1e0c9ae94d115013a5e22393ca9d0b38ac2238b3f2b5e371a5aec4b1095e171c2e68b5c945b3a140378a2d00462982516ca2d1d192a0691e808504a22a02746c06f15113a16715801b145a483a715c411110537f62c7904f0a1134763c0927694ab053c52a4d1b8dda1c92609c0531fdd2dbe26981a7290e50ec22047258ed21d94355872505cd2d76778855f0dea19dc38f94ca912301144488d06967f519c8f24ad1945a4d4a55dca2308812a269a98abe945328a425e934500a60fec2db92e70956111c40d881310ea20fcabe90210a4d22464488c0c949b20543c195e2945f4d14516ce851029224668a88911631288e25a86732395272e2a88b6492db4d1440d881d0f5e21d40e290212af923ee2ab855116dd224602984471eee1e243c18875102a117c20083fb0b6e56ca447c5870ba9208e25a80ff1135207e711854d1c551ed620788828d7b1054b194363882a0d8a327c4151b9516fe99e8b668b3b588c441448f82922cfa246c6330dc633aa187c0af1f86059487d8ec884f71e04ad842038b1e09ea022c04518dd047e00d84e2808b011408f82b1023e0114101830f091a00b48ab859c891b11340378f11005a3a34037848d0aae116c40986bd22665014544448d9dda078e0378a68823f080c022806f023e078c20092ff254e) (ReplayFast.packedGroup 6 0x24aa4cbcf8700161064824862707ba0f7c2398fd483eb104400f80370892117c9138a9926de204c0fa82f31ce6265c04b87b106ee03ac78c51bb8b565922873c4111531325601b903a8a6f14dc43e495592aa255c39b89589863012c03b45e78bce257a3b7c0230ede0f520e3c1c702552fce2148425025523ce39b88f296072ea49d749078e6e241a577cb1b0482337a247cbf31606123c5774aa78c264b1a2f8c5f1154e4aea5f9cbf31862051464a4bf3829a054c5f940c980420322731c24918ed375e0a6815317dd37061bf837d1195307e2249538953311248dd4a17a7862c6250ac5df1a4d0c461ba83108193054c92190e7019127c620894c09197011c05348c39196233c2f688c2937f133428449a9999a32d24d3cda11b32153c6ca47179c36475a17dc0570e2d0b3617d82cc8167115430880b290e7054c60f46df8dbe27c46ce46df8dc21b7c6eb45f1954e2a646da840b1b8117a62f488730bca17c44df49939352269c4c945e78bce25722f4c873142e17a44e04a1383ba04a242ac855030127ee0a88c30928317844fd8a130bca28522f0c5e1128217ac50b45df8bbe398c50a4a99954e2a62b3dc051014157160288283014d532e9488778a957102443f91b5258551ae25e85492cc5413608c94ca97ef01ec8268bf72b893dcea35894c9ed3006c7b944678a06119a32dc43f0a8a3da432d838b0ac61cb27f3c7a71fce029241ed4ab107959e60a4914a8f73158c3dc56119d86488231cd1c70c724bda066c18901994f7e02184092c224f7ab3bce752219435e01190d7221952bea5790f4a0b3113c96195c7095610fc82c44e5898e1392b3acf2b0d8d436600f90d91f5539ae30f828d051625b495080a50cc239ac32040e78086113c07356738d5a3b4c34486409c1f47940a68e0eace311248cb8460acdf187c0b484cd04ae3df48b38644acdb06248b7566b88921fc43fa8e730ffa205cb34ceb12586146c22e56678d9e1caab32c4c70df24c24287847f02863d0ab31c489251d59862239396acbf105c550565d8826220ab2dc403110559662118468a367155c8d991bcacaf0b5c04244b99136028402784b8a927524c86986f30b4a1922a49c6430c8a16942cf9492acab337c55a8a68ac9f0fa46754c97ac9e325a2c2c58503e5405e7d98f4d202d54f61e5953d2c9e333ab29c5590aa638c2b28c75d0ae926f633a866d0941177eb2889bd0bbe26fab28c5ed0bce284ab27cc770b2e31a21facf67002e0fd408084b8ac9b016c09446bf82f21afab25c2e105b608927c0c01f1f0159268bd911eac8f155c9c493eaac8b45ec31d8440ac873ac48e080c08f3f1e7c0304d858036361493f564180621094a1583dd0d2e45ec24b911eac7b198432e82050bad58e6018915107bd58d60188e96ac673f0c894816500aa57d2b18c001267928b694a8a2cac5705c4b14d0af200958468da92b8a7cf3b0c9a251e1a38e4bda76ac03d23c13a965a4922293c316ec4c849df887e432a4cdc4891d49266614780a68fb711dc23a813e8d7f09649f343118d7e1b943ed8310932f07d414f821291170be416647c585f20b9a19bc5f31da90ca61948d9d0dba365a194c6df0f890c9e193832306720cdc4cd4327864e265c19d89e0864f0ca419389988d3f0ce419489de8cfb19f4445869e863b0c74199832b13c1583e5ea8b10ac170b741728128abf74fb48e0910cabf34434a91d1c126a53096015841b009a01e255ac20f1a4d16be0a681451849040e202810287c316bc1f04aa7954e2ad2666c1af2a450e862ab8ccc86db0db41d0503982c240e264fc455193d48b62b0922c92a302bc4a847dd899e1f72762c0231d8956160d09584815b012405655f38016458a7d6c44f1f5921c622888708f8f131c3e3465588a219528d0c4132341423621f908cabe31b3c2204b07960e4f2405255ef880a58ea243c487214d5786790923cabaf125c7ea54458d2e129280ac443288a32b277fc4cd0062126c7e18eff03aa4052916c4c72459396e73987fd1cb55756224803723864b92ae3c0430e42039e330865d04ce16dc07355c5a09a433aae0c28d246641d2adfc5631b3156ee30884510ca139de00080031ced46a6011840323513f5e7eb8ff08b23167c2c855b9805e3a5aad9c6f929c6437a8ddc45f237643e2ad7c4190c15533e801804f051653cca6754b1803652c28fad003051a47d2ad6cf8700163a5a8f0c443081647822d6c6750b5956ae89d8f4f1959568e7958290ab431974795887cab3f00bc9f955999dc24192949c6112525565620390ca9d03012c024807b1d022e02ac8c6750cda1292abdced32802406a903c47f240d556e24d954b80624c72aa1c4231ef145be22a916e956f104c55b55418016028a059c2492ba5015602a80b307f203fc388553b87ee54de9548f04839f165c3088f4d0fe6201c0e79512aa6b112499e8001244d4136006904caa5f077403d528d8912054c946901c9d6f054c75b901caa4f4a443c055018b7618442268650a9df0e2c39654e9801a004403b54d189123032a2fd083052551767a08d2883cf0df41c481e6a42f2cf41248dcc93df517c4f792170e7e5172590cd4f1ac6122460e4b1f963e165c59054cb80524dfa88bc149222d52fe2a3928ea27344e43c754bd8802220a285c4cd02ca142a32cc659040a)))) (q (q (ReplayFast.packedGroup 6 0xdf4b0b56d9a5b2206a17acf330c85040617a8100966b2cd413e826f17610f0616e83c0adaf006c2058fab0f063eb2b6ac5471ead53b6a7684eeada7090429051a1807a468286bc18922153d861208f609ee3113c7374f61a12e39e242ec04321ad216e00d8f6084e71fc4739915c8317082c106801f256e0f441e98043089221e481092271026205c7b882731ce61ff43be885b10ba062c7fd56d1847a5322b67c209020a01cab3bc20f27fd58660b9808aabbb317c0a98e388d4300a40b08088822303b417a81110d41137602684dcab0f09f495f54458056133c7f0944507b94d262668eae9e1715847854ded8896010c0c48097222637b299fc0e12b0e0372999c41128d941be74f84b4a01300dc8374c8b8086515a57ac4bd191513ae25e854b09d51f2e22296188b5f1f2c2d7814b029e051c57a4fe9ad8a3c7432e4ecd897a054c8354c8b8a9641aa5fbd5dd1b752cd66aa826d17852c2e107934896030b842eb8f2a8e533d141ef45878bae17642c387290cc1185e0718617276d2bfe22984bd207d2bb6127933f04ea00047664ae9acee3dda446c01d0912104c92a47eb883241223f4c44d2011010602095488f97322c2d78ae902aa2c2a3bac24315fd16be3ba85af15da2cd23bacc8b16011996269933286ff17cc9b8432d87ae1a5c27a82c388ea1282087c0bf065a043c16142d586fe0df4052410f8f9a1f2c3ba87e905aa043a2dad4632b22411228dc5070b6911de23b847522cd01ae18280f100d6049a1b8c02917ed075e0eb8fe885670bfc15983be85e303bc28d874706e20bc43f5888d10561992797cf2f0c915b36263850ead974b2c0424665895a199435056c9860640aab63c20505cd5b1632e82050cc12bb60a4814f15d95b0e1299062a8f7187c32e40a9892a02a2737c24f04da51ec3098003000208dc737935aa8373fcc0fd941aad8300ac1ee56bf8b7a3abab5ec24921ad4ebe0a58ceaa213008c9914b038e0a4ebc8848b02a3db47b480d4bbb8b1e2eea5f8c44917e128365068a0f0e8627aab5dc56d0ed14efe2b693bea39b473486f56b99da650041f1524ba4964c8a8e6c5bd23991dbe23f876ea92f525c23056b790da3f3ab5ac5bd0c8114ee38a84510b7614ec9ee5499880e58ea93dcbd924f550a6a149498ad67471c5b756b18992132c7ea83db093210fc5ec85c70b1a004c1fd56af902a08f46a05381a702025a6f4cbd91bd15ab616f82db03590d961b289c51a915aae3828b028c2f185c06f51498062126c8a44f45a2f63aba33ec4051e890bb6176867c89e31fdc75987f91eda055437184f12d5310ec31756a78886102c8de531f82ce094ca174fcb8d923f2a7a2c61304863d1229cc539263d5a961bf81ac9e530dbc79454c18c3e59ca975c449012e47049f54837891213b441988370faa1fd430790712025482e7d98807241613ba8e1c00123854a462a484bd25d5277e3f889df252145a61108f9d009144ee3088449049209f444a8003000253048b44869849e44ec42f88691ce63f64751800126454e6683c879510ea186413e845527321942545c23d1515546e3c1951aad471e0c81156a182ca13347e1895103595a7e8f18d96ad3b14a413387130cc101e6026842100f14ab620492acad3700aca134c238212308aaf3d5e710254d1e21a9346ad33204c739935aa7f3151c0f052b78892104495b50a3a146064c0ac93f8ad2f3ac48e0887e9cc7398c57e536f841e10549b7529188061fc43fa9291102e151c060569582d6476a884c43f221244c2b32c55f2cc915fe33f857ea52f008c94b519f841e467a7c0c0371f0135ee1368d7a80af015c2e883faad27103c8935691a442429ca11568f89b64a4aa94d52926854a5e8659296a827163c84753ff806e4aac7af8ea2a54f09d442f88691eda010443587991036327c154874126890496078812490cb184c12388649f77140c27e85071c1939ae1108e812825311e24c8c46913f50ac2c092a68eef11ac234828b245639aa3a7c03d27fe018a38cc42307bd1b9e1208fbb26851b0601883e30fba46ea30ac89f0d821ddc30a87188d1f1d3c363437185e206cc1b844e7870221f20e0c1c109ce1b9c914449188de030c248435f86be3c7a167c68f059d1a8e34782fd05a1040633d86a281f7040407d4f098d1a3c22b46d66711121912b45c415244154ce2239430a71b08849c654cd88fe5242a47cee52a663be210dc25902fe1c14a4740498436012c02494cc843701d403b821b1ce12b9e224844715cd5a2608488b68edf163c3b75687880e4c9a408c619089a2042b42c6130b6e111c3284e759cea413a387c7210e1d5a0e2149390a733007c20990790f1e1e443f9877d27320f4aa45c05329153f6e2b0819f1fb55a062f18d26912f225c7d5567f84fa489aad3c2930149148600d852101054e662f192aaa67f09d422a93988a432accad3437388224dba020c44710be21ac43487991ce609d464f8ea301360aa41778373252a148402086c3267d1ae62238e7304ea327c751809b05520bbc35c8373252a1484020933eacfb097c1b24f4f9d163d3c9ad56498e863682a84c4171dd1530673792d6a58f09b47459509054d4aee3bd87832685475e74587df10fd3e1e0b98ef89e3311248cb845e92573be44958ee49533006c52d492b82e60972490c9210636) (q (ReplayFast.packedGroup 6 0x49cc92388131ce6292459143ed99da348c1f68b189493457456b43ed9492349c63784572e1610b461b844308062a4492383ed151929266938257088631bc5248c37005e169ca1783e31dd219240a1847f08025cba61bcc37152929262218c6f08ae0f2c2019247085a204c7398a4907da3e4c51b43ed902e1df401e801f21760fb2524c3cb149130de205803d2d4e205c3be90f3153b4e7c6034a8da73e28f2524c2570aae115c0229157011e0064016814314922a74b968c369493155c2218a91248e292440a8813102e1fcc747920a87db205440987f30ffa0f4c54683ecae1f042462a501584ae03f2676cced202a348cb878b18ae6f11fca8357359e664212b87cd2718de187c2218cf9005e169c8e88b6f07c63ba412c86d908fe1004675814f236540566768d231632405467c90e51a4d26860138cd71a0250744d050159a4e4054200840b21de2a5280acc6f088646f440b877d102a3ecc5338d2b19ba33e401e90f3202a00bc2d38c0d17460f8c35f847f19d6053c83694051a4933b66768d23163231bc548970f0d7e3032b87cc6f2e1e5afc92388130c3e100c8658ba2ae1f31bc92388150fe63ecc30f84031d5e12ec2ab8ceb2e6a053cb875735803e299ab99c025181d33b6693973319da2a2458c57319a6a337ca538ba499db31bc6768b1915225cc49cf8c1cae63491c40d8f851a5655446754ced98de358cb98881b1f0a33b469a573398de348c9238a671057205c3be8403079600f400f90bb1055290e1cb8a42ae63100c9108e369d573aac220572f8db246cab96c1091da92686aa88ce6859b541c16689a0ae5755445cd4cedaaa233b2b94c023081e296aaacc7050c814de69bc82a88fd3010c3f443a385120adc15d83a304c512b63088043088648849139559102a204c14095251ce61ff425f8eb107d603bc256818cae4f555440a5725897a4b42b91c181119955567a6903d1d16555425d858f0db20f8c6238e0c8fbf58243ef953290cb1f7c4324cc78742331ab90c7ff0fe65b023f4c27d0c321fa2b84ceaf0b7a5c2292cd259079d46be20491aea94f1124a53510382d202d4881571f893216a497b51afa35e2192b8ed15d23824882b8dc275244d5c66021844327355c5e0aa84ed891213b2b8ac23f102a204c7538e731d32001c75152cd88864b3483e57138c3e56a2a53ccad2382529a7a2cf4525ed5c46200847f25215afe7df8eaf026220d2b3ac4bd0a9213ba9f0c21f27c1171630f8eaf125a5afc2de85c50c82423cb3a947aae1f0f4c277970d8b1e42124e8c25313a125b64b685c52d7d5c2e12b91d0a9470e043a986c69057007c205805b08ae205440987f30ffa0f4ca11842d151912b63d2882b09591ece221840b28b648fca51917520424db42be8683102e07dc3be87b305e64bca3d1c01f0f4513262648493262547ce26391f2ae13096c8fe56299ef205ecb144e8f8ffa1df4747569184165a42428d2f708fe50bc323814328b11e8e22194a32342110c20594a326da516c91f90211026205c34184890afa1ff43be859b24824bcc42880ed05e61e8ab5fc61f2d7e4292ab8c6e30c66195cab84ecb8482296a13cc6e9212109de01b84491026205c739877d0132025c95590f904f209dc0758ecaae0f02bc0188016ae0b05649ea55698c3209bcab48fceacaf26b45aa54139a522c64b2b8d2a85f31a6c17c82d083fb07f42fa8f1c8d67151c35986f90b4616ac5ec850f02be31ba359c5470df2154469293090d2e33e42d185a7092650dc33b83b90e3e1acc3af4dd58df241ec11e94eb1baa10fca095047a08e3f82b81c621088125bea6b847307be00c425241b1836206ec0db81b312dd0afe34b82be9ec705ec8f884cd1ec55c062b9895287ab007c1ea4f63815e00b4582813b12a206b4b5680f320ce3d8c06e566da38259b207cd6ad01f206b2b7fd1010e0a448a6c7cd8f29e10a661e08298840f104404a42018402081c00b45e98bd23b5c94c487d90fa57c4397433588860cd443f568f92b617b44af5295ad1e4a52959d2b30b2e2982b42c0532456099cb4283fe9cff067c0f2853f028612ec73f540f882e0fe4a0783f6adfb10348dc56fb876a1da23a7c01b0e9d09361268ce6a54f18449538630adf3155c6e356f7966a55f286bc14d21ad5bd622180c1066b46d41f641c1866a0702873c01f21cd470e22f91c3247d5bce90e96f1a266204a2ffc5ff18b55bbe5618cbb0212316a0c5c18b26d95bb66068d2321322c62b75cc03180a0e5c5f756e9908a1d32088c67b02215b9e16e82f91701385665c85511c295b96a6a8b22adc724945d156e19a4e34ac2dd8d06adbf136c3ea5011a0221902b6ec2f920212ece137827d17655b6e02d8430acbf1a642d852f3803e4bcaa0dc06f28354efe0bb93bea7670964a6151ff84aa4eca79cc2eb1e71284e02683f88d3f1094b2f43018602284a199c3330d3d17ae39a91fe820317ac08056c180460f4aa83c02d2a0d571e21296c08a7311e429c4e8f886e3a3a756c2db1d593eb600d8faca7c7006c9f147cf882a4b32106c20d0f9d56a622795c6aaef046cabb54f9804256a2887c2df221d47fe22b91fe9923157c6484ad182922b42062c01d018953c622393a483db06bc0f653f5887e53c2412c14f29f11f3641287cc8e130e349fa434b8d2a1b341a58708ac2f) (ReplayFast.packedGroup 6 0x155cb9646678aae31ba291c17311f50dde34c92f6845f08bc8eb41f9a5a2117a0c6c853104e199a077ceb11cf649fc961837703f203bc0c685230f49491e8bc87f0a46b4e7c6065095929a42543f84d03a2ea007c95b907d26620f4c3c88e730d061df440088132d224aaa51fc07f07ca018c9cf89ad04e709cc5d149df929a2e0a139c2732e3a340c680427384e6303495b894c84e729ec51f89df04e6253253dd07d0f1e4a1c51e49df947e29fc4a689df2cd629ea8f4c7f1129947868d38cea82f3094c0bc942ea34f155c73e517384ba418a471c93f11c6083c95951039e32337a524c557079620c4675859714913dd67138f7499db20d48318143047a33b21e7c597079e3d3430994412079340e881921d2562155467e97131a05440e4098e7320fa335a53ac8131ce641f46714a339466070c53a50bba8de487282fc4d108811236308848ca0775c745d2457b89a615ea76acf191a9133b640e87af10363e146764ea589a2189c2204e7d94922956a668a549cb7007ca2a4a498dc65aa4524496d82122bca27ec61f12da3abcb8485bd2ab103060c18fc315d5018e58c806318de030472d81b900863494afd840b09f926260848b82837339f40dc8cf90c562e8c4c48d81291d26260178203131139f60dc8d2719f234a430f85a716de4bdc2838ef89cb706e42638d2719f200bcb8f8e5b13a23a9424991029cb724b4a474d81a4722e8a4c4c44319ba5c9c43c482babf634920dcc82b0c9631bc7768c0d037213f243dc92d1a5120ae43d882a916b0f2c22b8f41085604ac49f4885898e488c0bd80a923ed21ee31583cb08ae3bb44428403079631bc22b842d0246303445a810914cd20ae69385c51a51080eaf990028183018c63780c1105634ac67c936514ce14f460691f1200a08f4101482b880634acb8e84570c5636045d141b9804a010c20190f302121dec3bc903b25ea1fcc72d92b4818334a403ec06300fa03040dc882b19f2349c8728a66905731bc22b805b081620ac12b91f10246527402d842d185e04244c4482b881631bc6938e7d0b4e3b9477c92f71056141c5b741b9a4be3402060c06300fa030469594a720bd030603e8c6f1a56529c66e825709b23b54060943d0b1e06e22e0c1f91cda21ec2e04e7d8086335c6568eed0f22469c6034d81808a070a03ec07d1a51290e5218d6d07363522415c63b23c1049601391731dda011c7f98293194a0b740ff812500e501f66378d2700fa1be44158d8126ca39f45304d819b02095c12c93652175477616e80bca17729c452f8a5d217644761cb96d89b03100c8f88d81287a163c85d88150fe60f4c0128c0ca177100c910505f94ce49cc66e482b8df220ac67c8e7d8b4e5acc97b482b881620ac73e407d80fa13f69b28a6687d71cec4b1407d9a4e13646378457081600f476a90bb0af201f42d391dd23a60fac11e8d2b1a5a563c40d88171f0a1df48798c0304de513a1f5c02f25ee50bc82f84fd0c7101f6221845700fa0faa85dc4c7088233e42d391e09dab34b42ad80c09b03418c53842b39b820aca1f6c55b0aa239621f5cd011a0633f4ac786190e2a206c43a951719ad030601e840b0886007c06096f51daa205440981090fe61ff499883d307d61a0c88e407d9a0201145ce406387da2c6463780631a4634a46c0807d1a4e109c7138557077633ac98f8cdc8777184c12383ba80fb36046948d2300fa018a7e4c06f1f2720d4a8590629d1f45e4419407d98de155c22184571a4e109c995807d0b1e3a3c5cc931f1dca33ac11e861307753a3e2ab93349b0334a46378d2300c636047478f92847720544098ea71ce608ec758830d24693e4e67c80430aae100c54892472c8657ec40a81831f663dd4b618ceb149212ec8f48c0c9eeb300c8f58ce09d1f31bc713c5572ce1360622b888499db009c0238ff31f7e099c0c182a72d9e071264ac4430aae5c942304885adc633e2418c0430aae33fc2018a912c860f9eafd8183106101f621394632656009c0238c8700ea01f40fe888507ce15cc0d48f74986f2eac4928cfe80c7018c6934ad387963d04095842f127d2a7640a847f2922405a1ddc6e3005e518c1ef847f0b1e0eec52a4a8d82ce3be2418cc1523d634e2031cc6f1a46018c4188a6694931b8c7e44831ad4e00f420588170efa43cc54e96a7007a102c40b877d21e60ac4606418b82c2061e05789512249033608480cc80c7110c63784031a46155c5489247102a204c3f98e730ffa061c6378d2300c6062a30eca39008a2b4a30bc61d100d018e92388170efa204c3fe88150fe62a442ab829d1062192c30b8063147a28c43099285280a29aa031c403007a007c76a942300c6389c1e94617902a1fcc60a8a6f175600b400f8ed526623604a679003020a11fc00886169063491c40b877d10261ff440a87f31522155c2218457149201146a1947714e106e68c581b91929062e20184430316155c5489247102a204c3f98e730ffa2a340c3c0432bf64bac73d938524fe4b0c0c1818703f220c451e91eb14d520c600f8ed5266220c49824a8d8fe6115c0e18a4994622dec00f8ed526620414b9b418b9492192c22b81c3080629a466f8ba5003e062a524c45703865cc21f6cced1a460fb49398b6718de292487292731679292603792730806491c4098a490c3e432c5704a4980de))) (q (ReplayFast.packedGroup 6 0x115c5ce8203008a340219ac335001106e603e800904d64e7c0dacfb1001a49c4266905480fb01f4204800900fe0f940da8e0100c506d603e840b1e2210240da407d80124d9425681b9273e01fc1f2807d098226b46378063180629748ba914f1aa901f625681b9001205a49cf807f08ae0f940178efb18de12fc315944900fa35242ee81230866300c0a38a5d021225aa25fc1b919c6115c1f28009095a01fc77d80630bba46242c78c6f02d250bc11e81b90a7a21fc7618a7e895b00249b28009099a3abc13581b9097e115c51984ad0a7a31ba256c4bf037226b45da41b980124d9413581b9097e01fc1f284db0af631bc03185dd0452115c1f285dd085e00240b4939f134626dc2568ab511f616ec0a389fd14be4dc49d9457b935a2e8a291c169099a2cbc287863d1efa459a26dc26b00fe115c1f284c1135a238c03141b980124d9413584bf0012133422b83e5098226b475788e3037113065d184bfa59a3372256c20f14e111de3ca826d28490f3e004887b1a710cd62669697030604ec006916284d7497c00442698486010c3098443207e59c483e84db1ea1002603f83e50012102403180bb080633e2117c4bd0a924e249aa40e98086163c2218f4e8013348c11780e900124e7c03f844307ca09a46378063237a20543f982d900de09aa134c9ad173a2dec0128489247d08be0748009045e4e7c221845704d20cd461b957318de46f440a881b1d4e1fcc7c282d920c65afc11e83cf13424ab44a680071d32300a19ac269273e115c315887f102a1fcc16c89ad22b2070c6378c9519f90b664ef8b9c84d34e7c2218269135a31bc8de826b84d61a645488a6084d728f48d08c0684d32e748ba8a30845f01fc1f28063135a00245d140e981d206d40178009273e08bc637826904d649cc0378baa84d74e7c8ab8c150d3229ba134d39f001206d4074822f18de155c22b826904d64564b80426ba73e08bc6378443237a09a4135881b10ea2e64a988bac84d72e8c83188352d7e542a134c443273e08bc63791bd103621d4134826b14ba54c4538426ba4321a6460b426988864e7c1178c6f237a20547d9802f04d229bc51e91071d5e052453584d509ae41b48a8904284d3110c9cf822f18de46f440d8f85102a3ecc2ab8699182a300c47d8eaf0c3e135426b915104d6214412c8c04845f26b4ab98b7b175628c48438969173103a60da887f102a3d3400480bb18de155c7d98e7d01d207e698f8cea81d318ac0748fc9174503a61f280bb18de03a42ee8457045e2972074c87f102e1df440a8ea70886408429e820f1232019c2dc8003020e04340fc91d722da09a426084bf0b2a03a20dac07f07ca018c05dc15b1df1002603f83e5001231bc03180bb036a0cd416c8d32866b010c956939f066a0f3e6808a91182d0cd602192ad088646f440a87f3008657ec9cf8831220e09cc4a68cfc836b06d405d807f07ca00240318c6f273e34cc60783351a5e441c69a889d229e337c9398a68866b002463780432bf50b6602195fb255a34bc8838d34836b02ec03f83e50012018c637804308864bac8de95fb0306206c4098817108a39cc3fe877d1cf64b0c2558043255a4e7c13981b5066a4c7c67582d91a8649cc53842d98aae0b64939910714d50b6669c84d30a8a1c4c39082d91a890cd602192ad066a09b4672433584da338c8838ce084e7305c60a9107182102ee03f83e50012018c637939f088602ec13984ad066a21fc40a8f4d1f6618ac22183cf2a7211da1e7d39f147a301cb618a48866b010cafd96970306110c7ba95391c4e335a139c07f07ca00240318043295612ac637969703064ab4afd845704e60cd469a857b1a5d0cd698f887f102a3d347d991e084e701fc1f2800900c6440c43f88151e9a3ecc63791a71df2059c76a40bb80fe0f94004806310fe205c3be88151e9a3ecc637939f0886555c3b98c0f180e469c5468c048013056c00490eb0176010c1398ef9066a55cc5374335a2ea33fa139c15b1df243ac2ee812b273e0cd4139815b1df24e7c22183cf095b303ca9c8cfa879f21fc40a87f308860f3c77c847788862984b6191af19d509ce43f88170efa1774221845707ca016c8d0842f180e468c49f40bb801202ec119c15b21d634a205dc093017608cc81d8d34846702ec0d784ad1a5502ee691864b035e48d405d815b1df233e205dc94d1ee603bc3f8400999ba3c6400480bb19b903be73987fd01dd02ee021971b1a5500260ad827308ee1e8c017942f047a1e94671939f220e148c6a480430886337c6018ce102aa00742a4921d097a4a4497a8815100e02ec90f823300111e9610797188f47016c413939f220e1e8c2218cdf19ae33848d0921c8f4745d44b48c0688ef09ccab98a8114b909ce1398477088629d422f427394f21e9453c81af04e6354c3d18d7284e729e466f805b01264e7c13947a594f628fc67f80930f4929ee6818cfa947f016c51f4a7994f255cc537847782b600bc9cf85231a4e187c01785a716de0f8c3498477094929e6ab98a7b14f228fc53e4a7b812655cc9cf8a9714f64e7c5664a97953628fc54b4acd84e629a253dca7b15994ace3bc92f28a7b4e7c29e8c02a50f05fc41a48fb841e28f2471c5dd02560a74217822911c5214e114820f11d9209e6e6917514dd1e966818baa8e1f3a943874699803a) (q (ReplayFast.packedGroup 6 0x132c00493df1a4634ac4968d2489970b5c11dc40b001210242218d251a524f0c43f8a5b2d96000c0a1823a85af002420593df00860b5c20495fb1a4634ac63784cb1a52187ca5d8ceb048a147c3c18e79234a33e477f8c0c8a3f110c3c787ff102a59a2265c44310fe5a5c30994ab0a3e2052205cd8105af33740048a8105ae002443f88150f06408c6378a67249e2e8a16bccdd1a46002443f88151d4e1e0c22186e704824d0c69591a52352021400c8c0d19f2050c7bc90052aaa42bc694426b9b3247545be4213a3fe471cb55418d8df215b4a7191c90c89047e2d585a31b1903a62c796c0801300240748b18821b13348b38501001a0f8a07bc4cb088103b62b8895281d303a414e80ed2cb6008c3d980e901da100c91c809481db349c08f8cf901ee41a497d80ed021a3eac11e82d7181a474c694410d8816110c96540ed823e03dc074801b007a102c14e84432bc61e043c2878304d61ff43be88150a2a4c9c92080611f3e4884076810d03ee084c0c687b084d7102c3c1881527da349207bc0e91a4e047c67c85b901ee19fc6c08a671a46155c1358249274d09ae02184430f021e0c73987fd102a39ec75893a5268a099c0c18d2d04d634aa33fc67f1a4a010cafc467f81ee06e40f1857b8c2609249fd84278f024e9a0f1cba700de29aa0dcc1e3174903de22183e51b02010c0dc8a67155a303401081451eee442c3c18183102a03dc9d28d2c837334946c080432bf62ba42008f791819047e67c81b9023d0b5e6078d330b4e47b483041b981d20a746378d2705ae109c205867f0372348c692924323aa3032213ca670b72109c2bd86e9a27634aa16bc0e9053a31bc693844305ae102c33f8d23243a577cb6b467f8816349c074829d1f5a5b5c3c19007049234a48e9932f181a054467542d785ae16e45338d23084e15ec2a484bd145a34aa16bc2d70b73299c8728d2885af09245338aad084e15ec9958c0d1a56163c16b91a4823f33e40748c6f1a4e16e422183e51b02102c00d811f1746349469490a9033e52248e781a90b4e34acae282870016397417383e3172218641db8f3f047a5b5473f45b998de16e46c0840b0cfe08f43748d231a5242ec30790608dd331bc124867f8b72360400d840b08863d5c30ec5491a45047e124811e8b73047c1248d29265e3e2208fc5b91b02047cb138ba28b73102c6c0459580de2e8a2a1c17124a23c2a1d4c44308be4db440982091ce6213415a40f7884e3f8401583dd09263f542d085a90442157c375871f286e150c1dc83a901ee4a6a2bdc02b22d103a666e8009163203a4221840300463b2a29ed285292903a60748cdc89fb2cbc6a442f18dd21d820e0d4590c8103a60748cf881df1e0c75386e681d3349c10180e91a5603bc0e042698aae0534a4641c1888634a48728a670816006c76540ef9a4e00241f2862b049e03bc0e0826917460bc46378a67155a109c7f08c0d0b1e0514a0942f18c56299c0158aad084e43840238fe107ba303403b80490b1e3c0c9f28dc1033a504c9f3895f129e24cc46b815105e109a631584430a7a13f4134857b21c23492134cd270af6109ca508d2304d230322bdc0ef14cd13f65d181c18c22093c2218043195a09d4ad5878f0f2a4df46ee87831e9a54947c28461010a552436182a905de1ce433f81c0895b1b8c5368f9481d3337410180e9095a33e226dce151c7512b60048d27095a13f426d802b084e4cac1ee85a90b4237a226dca6701de34a2256c44309b612b4872853d98de348ca0b8d2889b7110c533840b003603bc69491d1047a296a074c0e9174512b601584272ad90cd630996df1e1903be221840b0036018a074cd2701de03a467c90e51a520cd466e40e981de002459e800921ca2da4995800901d22cb2077c20301de12b46a78a5d19c65b5c11e91d0895b297412496d681df080c077833519f200242568a6f0c3e47445b7870504b513062a78bf084d71c84424866304d616dc812854481df03bc66e43cf82ae31d2134c54908864d62077cd2704d203bc67c90e5066a34a2134c009165a002458d80ef001209a41e78b66897f0ed412d43cf80122cf48728b6884d7133c7ea932a81df299c10180ef02862202077c2030036102c135864b088603bc2568d731aa235c48e8823d079d03be00d840b0086110c8348c6f095a12fc90e845d0a8e15540f08d6d0f06020407781570ef2352403083b5262d12fe2058443102a204c40b87831ce61df493e44ad8036102c221936910f2296c409829f25450f3e7d594b11eae1e0c9fc8c6e84d709ac0048a2714ee0cd62218e6e84d7102c22182030036018c66e420380122c620dcc7831f5901f678c8b0e80c7093c52d400980fa115c256883503720cd4004820300c643ac30e406384d60f9403f84ad037245d40314203801209ac1f2807f095a06e4031883500864ab48ba8ac4801309ac1f2807f095a06e4031833500fa002441a8203079e130412984bf22ea28e2260c3cf001201f42568203066a59bc5d543cf80120f9403f84ad0372018c2048c6f066a01f402195fb0982094c25f83ce89830f9403f84ad0372018c2048c6f008657ec03e8009066a59bc1e7426b895a09aa25fc705244912b60b48008866b4e7c03f844307ca20d40dc806304d654e4aab8a3c84d70f9403f81b900c609ac19a807d0012) (ReplayFast.packedGroup 6 0x23dc18d88f8904b1b84412839b03064eec19e423ba69208ea4e9c4451a4920660c4814b14f91f3e40d8f852a320a9a11dc10b14ce348c58c89a11a0e042c11d88190f9e211e1148cdd156a23b240cc23b00364e1c42384450a9220646938415243a3d5c4098817047a39cc3be963f0c3e2e744708ea8903312f42a48445217256b42e48267173a51ec40c8fa6908f441c69247cfab5a33e211dc7cf0822006c11d84450a92277c7ab423b908e274c11d8d2717464dac66e423ba1721724133947b0e422e8c696844904763e9a4e9c411213233845d3824113a5211e4238d2713be48ac1338ecf19b9211e2e4947b1a4a1c8442389df84823372423c4111f561e0c696881522811f3e20889df0bba187c0859387174611243e78fa704ce197c2e88847006e104400d90d90bde42ca4efcd2728fe0252423c23d22211496255852490331c4c3c98e731086204c292921d0956100482447a9889239cc41f969d257d147e01b90d68217345408596bf26922b349188d2702161ea4423840f163220649188d2721c23494222851e903331bc40c8d22908f187c69c8cf89033546c93b47a980de3372394d2311559042e0858d148a4f26f40f9410b82162e8a139c55717bd042e9a48acd246209cc6a9861f1a86110425d9273009a441c40c810b1c9e06242a88729256210041fc84ab0a4d1ca66a99107159a48c4139810b1c9e154430f8441102639cc41f8da682172b341399231220e38ec6a98557159a350c939810b04e648c45448819009a062439493eb08024dcc8b887a910664d84a818d45184d1ca63948812903348c46b342739aa61124085861f0882441ca5288131ce620fc1398d2f0aa2369a139c10b1aa611246a19273159a2a248838cdd294a20743d78813081e0134315864b0aae2b443948d9904e64d840b08d7103064f548a28cb128f51ca66a98557107e39cc30f8da70881042e5668d4302161ca45e0410ba692042a293c527108e1e5c64a410b9a862a240858acd1a863634394861f088212ec026910713be10041fc84ab19fa1124293884310324e5c67d49df9a86441c0858acd1b1a1ca49398db5103a1ebc67d8cfd19ce277c66b4527889206242a885269b6b4fac9f68dd29b4f112425d8189257e2f2e29482670e264642394c0271796106c3944bcb8c3e11049399231009a4fbc20d847517960fe26c6c61f088231a47f2942c9a874d245d18d431aa62b346919231163256dc6b9c40f1a4d35c601489189a87441c6a14d45805235126a1cacd1a8633e26a9c10b18dd35168a289189a8701349f7841b07f23c1c82e4d3991c250b264ac26d257d277e2ab89de986f156c2a88e08855737641554c2b85ba0efa58acb15048a33a2056c02924f202b2602d29f169a36d2085d573021513b6809883909d9042e0858d1496c3300c1258c0482174d24085426b82a62a5a085c10b159a2d846159231186e0574014811926fe08c4a1c80af20ce06540c882c529ae0bec173410b96c22b3458c8c2b192a48c45ef8be3081e042c05b943908fe4cb43fa88171e864874135410b881e042ca0c8b7a9a07055ca464c95a462325267fc023081e57b261bcc371a4d32566938449081e30dc014811926fe50e40c1847f238530de20796ec98572d8467c4c1584b619225b0d0e516c22b3420d804d27de0fe402b84931ef6089ca3e90fb0dde096c9124b6196c22b325e5c057044f3c1c612822705be12d25c8c549097a3e2c9aa4b61a85a4fbc20d804d07f2168c15f8dff07912c3e4d08de0959b26846834aad8836417480780571d212a6e222844917952a5e2a58a91897a494a540c61f25fe1102397d4850f621cbc7f44a598232401424d817114b25b740704a7f9116038253ec55329ed29ee26683df07b6003428391668b0b16148a2860694f33a947998ea8946b11fca26476f8c821dbc284411f805604640b88a3509364014259811e94eb425c9a14a6f83265c12536c0af02b2433a0d0c1a1171d186e30d918494933a947554a3f873e15640e44a398a962d82519d25103bd27f6202909893bf06249b049b7a6b63d1c4a68c0a88ef11dc9ad49a3897a153429449a1801234524b5c22911b525a62a68dec927f209c510471d8e4e1c742ba4919815e005a47dd5a30cbd238e5ce8b7b0f3628c2470cfe50881220611488e08bff17fc6e6487f8d261b2438548319062299243dd1070e5e06944cc8011027121e65b18b3d10a31224579484d8e42158c2a04849805a0232418cab519b5209e55a8b0e8f67122492c47b185c23c7479547a5a52a4d123d1c24f2d951c7e1228a5a8dd709047de46e782960514615467f829a052c6d34617a8be028a135c15704d516e612296ca8a3f0904b94440b893a44c21d4c7350af10b5e2628616847739cc40994308407188c82f40fd88f212ca004c2030012102411d801b2356220448c823d01fa0b5c834815718de337467583b107510b5e11d801b001224648d5921905ae33746918d2b0c3e52ec7c440fd801208ec8d5823d0036246490c8d2b05ae337407e8ba285af08ec00493c3235508ee2dc823b0a3e187c20582d700121024692921d2196204a2dcc23b0a3e187c20582d700121024b8990cb10264504696451f8012102c9ef8d2a847708ec20582d70012102422184bd0a3e40f469444cb847a482a16bc40b05ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43a4efc3ed1cd119fe33f8cc4938b110c54d467b8d0e3ce20fac59703e90bae12192c6841b19ec106410f85d6043a4dbc17d160518e621f86389343103ca9a46df8e6a1b7a2c3c2e10b0d266620c96b092cb0ef4b5d44918d0e1242493c3d72d35227e44f9374924754f464b49219e8233e248ecef70521245e1228cd0920f07ec3314905a36631ba481c15720d523f633686710e1523d630f8a4891e7240c4838904864b0e6419243a1980a2d346d64291ac2e0a42117c22f074223cc5c48caa90c71b6c649481f9c8e103c6e8478b9e621cfa117c22f103e32ca3a3c78b10c6483c3a3896491e7154c2a58ca88743156c1d0854f198123c66de854b1b7d23be477854b0aaa357a14fc29f120123be6b7854f1ab9238e3e98760853f23b414f89108e6f257c4b1873712c122365088a0f0e7627aa2acc5591b290c864998929064225821f5c93307d6258243dc41321b11cfe499895f0e7e258a429c96112be1d0c4994849864623d2423c24119fd2086011906a8f6723c447988ee871b0e3443e45598ab2366a3d4c67309691a4e0118f3c8ab3103c6be44fb834a2662195c0af215604fa178c2f121221d82191c32b06464b8a195c9170656248a267d68f11d90a46b6282910cc11166192892106420cbc48b4333871a0e24330431d96ae28e45ac42cd8476271419989e30646279a11dc38f063a271211ac91d11fa0ce41918957149e249a117cda3198d042e1178b0f2692042a0f8c26d099d042e11d8eaf046a042c12c92ed0599042e11d823502163abc26981f0821708ec75782350b9251ec368861f2b5a042c12b8ea9244a2b343a9860b08b20af211ac10b045e2abc11a8d27045e08ec9768d210d7e302c68b8eaf09763d5463681490ab222346a98cf6846b08bc11d8eaf09a6346427d8ba108a600dc11a8cdb1a4e345c3498c6719ee104c4db44fb845e08ec7578d171b2a042c4d68c6d029e1a4c2698d191a2e26b4636854d1a4e12ec67b8821111a302a267c03708a64aac7af8098846b08ec11a823b045e349c68b82571d523abc54090eb1a323f940ad884919ee31b4605841322c10c7e2668440845f4d2411742ab89f61902117c23b0216268411786bf04b20aac6848a631812007418f8d271d52133c8e8858f1a164ccc67a431fa5da344c35f8c09082a450440a87f3129a350c67a42cd899e3252155c23b045e08d68838b4e845f08ec08589a1045e34245318235059a2e7c1558cd9063e441c685431f806e1124b4c8549243a4b9420090ef19e90aaeb8592df05550b368838eaf1a12187c6858549097633a44d684d709aa2ab46378f3319ea053c36986410822007c92a82cd181108d64d0822f0216298c11d8d27082a08d45cf8449006e0aac9ce8cd88557342412b8a81244a342c36c84bd0a92487440a8fb323de43aa11aca631a4e40544298cd8845f441c11d810b055629ac117887b03e21ea4518422f82160aac3d98a3114d229ac2a48a5f04763abc25d87a914ba4d5440a8fb3045e21247728a3d2e2e2982117d355102639cc40d8f85102a3a9c222823d04da4d6c1548007046a0c7c190822e8f5329a42a48eaf0976187c12b90eb244a050c36c967510661ea40c4815b14951ece08582ab14be042c11d8a6914d63abc9aa88151f661ecc4d68a4b029e41b423f87cf9fca4bda3d9c10b14d2349c11d9355102a1fcc7578a61081e25344108a3c855708ec75782ab0b923254a3d81f104ae3aa491289df0c1507c643d81f085570aac11d8ee50476095c085884685b309b45d342ab9a4e105430f82ab05b233ec697801f088a41c4a2d42d98556042c11d87b31a4e105475784bb0f9e212416c47cf8556042c11d87b30452349c75784bb11c61f3c55a8a7919ce08fc46d4a79882a007c53c85491a4929e630f907117151f3e66b8ce10a9229e2155c10b04761ecc693823d055633ec66f96551a5e007c9b78445174a1f3ca5242ab8556042c11d87b31a4e105475784bb18ce0b66601801f18d2152490e8a79102a4dbc3f982d898d333849b78ba69807301c66b8b9d003a4dba53ccd4914f2300a633d39f04750aae11d823d02161ecc75784bb11c626b469382ab18d2319c6398bef0a9229e60aa888c8557349c20a855705561b4c60196eb156a3ea2155cd27082a335c6738ab50555238e11d810b10423aba3d9cd27082a3abc25d901504ae43ac75492250286163c36c884902b61ecc67d8d2f1cb631c23d9c8e318d21ecc5f748e3ac8e238a267c61f0882133c53c4d538476350e017941c9a73042401b9116992b187c2e495a0969f3abc97682590c3e4894ad087010b9e42aa540c61f08823a9412b8a80955b26b44708c6f029e4bdcb888ee894fb2d3cb3a42cd88fe0b320f8ceaf09aa135c30f85c92b423ccc0f886408de732c49e3831683e31bcc0f890aa90f73abc26a84d70c3e42e42e48f33051e47f4320947b062e29f443d8eaf14fa187c31f86f3155920860b0882095032a0456649a99f1a15244d44acd8c863c9ca71482180a62b3426a84d3015e00b48338017228a2082613c15524a50bee17284b505f52b369a390aa8d27187c75784d5005e23841f186410d2612940b08aac83e3173c2c681f111f52ab685585cf0b1a003c0454a7d8262226a4efc6010ea60af247cc38d0d8d08ee11d8d1491ef1cd42b848f591ea) (ReplayFast.packedGroup 6 0x36cc37580ef00a610044369552853306747098207033a0a644d68b648533042c103819d19fa064c14c8d99063a39442f88d6f049627c47df8ac88be301bc564824513e10c7601185550dc2055c520843720d50a66085819d19fa0a64103819d19c205740c98735076251c214cc02304824d0c3c487831f0a21d440a8e3f088e186413793792689078e0f18ce0833b0c7414c85f1033a1c5410387350216499440694d9016a0e1c42284a78e0a513425386970d1a1af41a089ee908b36541cc8844864b222416d90110649211614e826f13ae4f24438431d8be2067442c8d950732211414c8715040e1cd408589ad063a15c45304859908a17c40ce82991eaa2d5c25e885890e327cc1e0829d04de55944ee485988a255a2422c29910b217c23a1c0ef10d917c62f8819d1ab517c6103810b0be21d2482845f1833a356c0ce82072cae081c14c819d00de2a042f88d950f6a345a2f8c2070532211403787150e6a042c7468743279210bc2f88a02908b067414c8715040e014c42288ef1aba12f430c8870908b014c38a87350216534c39889628e873a34143828304aa56720cec2070e6a042c48b88450e62221c44493c90f960674787923b085a588c4ff8a010e8627a2292c0530a9e114438a881b1026195443a883f0b6e3f3c1ff843b0a49245e10387350216211439893c9033a3c3c465c00919e9216630c826f01de5ada422d47505311f2e39893c9033a232a14cc3310532081c0858d010a9e11143e589ad16451f2e01194968533042c14c8e188f1710447ac4299840e0a643e5810b1a021e2c222854f0216477c591820700de042c538841129aa3d623e5c10b1a0233943e58b6b00de3bd4875814310891f2e03784450a9e1f2c5678a8f29ce33423e5c41100123d64b0d82451b211e2e0858d6a8533081c08582991ad63d5439a810b04aa0ec474682bd279221642ee840f0f9620543f98b6b0e6a5b042c7878b0c91216612a8d2700125324a6e8d108533042c680420790b2346442c820714d6245c52e871517661cd40858f551b2a0e644eb93c9053227ca4ebc9dd110e275a535c859122e297454b8a6a9077092c41d4a9797423d6c58b4a6b90b233da52ec20710b2336a48bc33110b321645d389170216081c42c8e3f04ea288614a8910922f081c6b288599442153c22283cf1eaa216448b8b9b07325b6423049178e2a11142a7827508c2206c43a86190ca521661038b99040e288448b83cf1c0211142a78461102639cc42c8a5c944328845b282071442042c71f8ce1174e3d6c67e483b907639e2530ca11110e27aa510c10b040e288466e8b19088a153c2308a5f81de2052510c54f19ca2c8c6808bad004609045f84917879e245c3a68ba4922f081c1e784450a9e337413a8461103621d492e4207840e056c87548459a6a29c460b8411152d081e1038b18867739d47d5433182163862103cd1506760cc469285dd040e042c1e78715108a299a1e7c10b1a550cc667e810b079e1d24510854f26a2373c38a8ce7173a298400d833108c10cee08583cf0e920cec52f89171b32008c69d8d27088e103c38f49178a9e008c3a48917175a53545f84a5f82161cd41e7833b14be1d2454d8a6b1a762e9c9cc8d26953711140858d27081e2a6c38a843514052a6e53894d513e10cee67e8a210675297eb33872b1112511a510cd01122f1c54422433b867633f23a4c7350e0a52ec0bb825507625394b3390b713dd0cee3a48d010e2a11142a78ce7173a2984693801b1cbe0cc6a468bf110360cec19896e88e931cd438294bb298a09541d89667038e1a2c4f743cf879e2c5c1e78e13079e28843a48d95122e3842422c84512c5293e3708902944333dc1e7c3cf021628844228b6528ea2daa510c3cf02161d244228a211b3238fc2238cfd004634bc520c5551a052886a3a8d2a908b1cd4443872b11124f24813866b10a63d2415d4749879e1cd46988a40879f042c1e78d1f14ca34645d08d170bd7114425e8619231a41e21e7c5eb079e17743a4829d108a2b5c5108b1d1636007c20888f184ee4d52422c20714d629a43a6c6190a791d260858b23040e29c22f6c03704fa4b5a2f5c10b149e4d4423088131ce62b321e7c7351482297c1c788f1021617ac1e78d27081e118c40a881b102e1e0c3f988450efa1d3456b8b1114422c8c58e8b1b003e4aaca2587150dc217b43a4474d9cf248f4b60823d0b1e192436c874d1536055c69787151a692a6e6cc871519e5297e39a8a4114be23c66ca88f114ca346458b8d17003e055c3708af491e336f459d88f11b7e1b8425e8a811205297e39a810b14be2a6c42943cf8bd64d4423088151f66339c67e8cfb079e2c4a52fc10b0e6a1abc2f58a5f0e6a4f3a52fc735155929065578a410762042c4448a5e959b34045ce907914c129061d88255155e042c5204aaf82162abc4438eeb0e6d2abe429810b0d5e1c5c556c57111192a6e444873e952718842ed4a818036008c5494a7987c2576a520cf3114823c5a52fc7170ae2483a527c5550a9e374a524cdeb1492370a151c8ed12660a8c4884a4b8a12076c2884a4996be3d845ed4a3d939e110251cca3912c11abe398872b05b619ac3574a3992660cbc48f49e795a230f239ec95312be1cf44b141b582b606d22f4c5dd0bd10bf617e96e693c7131ca22410f837a)) (q (ReplayFast.packedGroup 6 0x26962398a12924f15b40bb83b5124e4b5476c81e881cb3d9caaf80e4933f00aca319591208d249e2b686fd2df516b633785ac8e534fbca168729124d075e6e081d6933b12f40a6854d260d263678e81fd186123ee20c8ff10b6e014c89595ba91ef114c73744f1891213c44a648ef8892566a446c4091be1214e00395f6908b45141fa482180a63ba4a31919d20891dbe7a0956a8edb1124737449d893a125493d47498b92015c82492a911f612d423991f68e0311fc96a8d9c8dc326649df46bd80025c6a35cc4190b9254dc3f546af87920afa32acaed041209d412788690b1e18242db957d10da21dc3c187971ccd010640d8041102517c60048d588ab709d4abe4553804e10848b2437b8832014c1fd85c7005e1672020c0411f0a21d435c4379ac423722103c0091be104861278dfa821b15cc4d48952807f093c308827508aa21a45768ea3193e32b48b782ef0ca207dc9a5803f06f21db205fc1091175011639a810d02162224a3a8009008a043410380bf02160dec09044ed93320ea6a1989ca86a758d498789ca865f50b449393ee817f081c39a857902161cd4086888928ea081c0858735021a222447b86ff017d086e32c85de821b011410d8b6f0e6a169c08682070af215c48e392f7175205dc60a42b5acf641d210dc10b0e6a154c2768736821b153c39a810d0af2254a0e5c5ab0c8104360e5854f008a1cd408583530e2a0ea42d3821b14220ad447b850502190ad60858735008a086c5b7843f0ae20ad45b7843f143e4edc8e389e5149627cc1978cea87530d4c38a83a88aa7011439a810b28023b4cb3986b50d5a5ae496783db05be0b74337800b086612d444783fe87531cd408583a91112258a1d4c10b0e6a0ea44b184ed910e214a1d4c6af12c50d4e2a78953075208f40229087039611142a7810b11ee2dac23088150f063eac8d28c1714b229c205fc5050a021ab4466873f03ba0d4c45d80e1123e02fc62e43a9821601140e590872dca24021bdc5011396344215ac9ef238e292a10dd66711122dba0e5c1cb0e6a042c12a968d0a9e04842bc82b48397042c3a481218e6a153c07640458e6a067402281cb066204846558d5f073e0dec10d8d99078a05a44cf8eed028e31321bdccab045e15dc70e85f10d7e31340a4816713490cc60e58045033a042c0908e2919562d646af839f053309bc12080ef1f8904860e5819d0e6a04842ad82990af217c214cc299033a0dea18ec14b0661072e0e586550531072e0228e13053201140ce87350216048418e8d9909da38fc1d481430296051c57b80af17da3f0c0c1858f088e36641cd855b29e220743d781cb020a0c94515806f00525ab48674325803e0c921d4c0450242042c14c8735033a0c746cc84ed075238fa276c39b0ab62d046ed814b29e2363c40e80210f5e30ccab094fa87532d94198c0231b1d0c96208945a856b095438294e30e6a14244aa96c911190a660ce8735045e06c62bb89528243067465b8045833a1cd408586bd108a06c40228121043636541e28a431a3e1c541928cda84371cd410d4121856a01140d888450aa61af40ce873502160cc438a837b1b2a0f145218299064a048459543258e6a27cc398907f2cce0c92090c23d0e6a290c1e284cd0752042c09042998e6a042cb4689f2824327b4b3388890edd01160d88655108a1af40ce81b1056a0dec6ca839b0aa61cd408586e10e2a0a64037804509da1c04512881902411c0611e806f0046052c04387870f5a53ec0e681831f86226c61d8109153d13b60d8819d0d7a211415a810b06f6365427686e082434e5457881090af227b4090898c89db1cd438a85530af2042c27642998d7a21140d882b5033a0dec6ca8b1705322e82370c39b0aa62d7c0a5829917b601bc55c923d0f0e1eb4a7d81cd030604247e18c5086f71cd418e41b1908a154c0ce87350aee06c42f888450d7a067439a857706f6095c39a810b2d1a154c90a833086f70ad442286bd03623654708837b029e1b84682437b8aa6042c7108b5f097a053c3708820856b1af467b41b1833a1cd42bb88450aa61af408582b511de06c438a837b04b213b6b468a1086f71af4422819d0e6a15dc15a810b11de06c438a855314c20e7c6ae8871165506c62a9810b1c42358425e839f06f62d7c0a688592cc649dc36c8c510f0e1eb451f9053030604140b180af2c6e06c409c834129c50dee25e810b0d7e0964628814909da163c32486430e02059c9fa837b133923be2a987351a9a370c1cf871514c10ad60ce87350aee21142a986bd0216095415a87151c42370c4eb8b5f24e61afc47749d7897a1c542a9814d134a598c0b18c50856b1cd45308a11071e22249e48a0d1e5e0ad248bc167267523be0858e2118a258948b04871a266347242cc023263121160ce86bd194d2066b33872b0da21102406c0231cf248f411e81430c92538c9e0421b8af2086a35ec19d0e6a15e4103465584ae48222f8c3c5148627aa292c0530e2a11142a785248a57052c80345259026149432a883f04ce16dc787852b07fd129e12a89b6863b15e459742999032052caf042078a9e254a0cec19d1a32067410389ad16ca081c14c880d02161cd4a6c838724ca02d42539051033a36640c98d65049600242f88009063a008c27184012b1a37c22f8c89b1c0d0c7600493511bb6) (q (ReplayFast.packedGroup 6 0x159ca7e84d3032e1bdc74f854115ce183c389845f0cf2205440d8f4d0fe621d4a8e894d193e2df21d7d0e1049e1bdc1d784210bde093c73c87890f021e1c3c18f6d1d6620543d28c5d1b3e054c24484ac875f093c1d78873010a1e0c40a8bc1049e4ae420085ee875f5a4c2f88d9a80d300246c48069168e055c7ca86f70f461844b16861c874b0ebc1d282e6939b100440f86552462377a4d2cb5317a236e422480231efe018a446d1d500f1214620093731c9217247214767ad2638ca3a6ce4319fe2f9230ecf950c22373a2f8c0232d264d3c722441b884213749b984b1095e09e62e385cd075609e43924409989212246dd4227821629220f4cdfd07c506862b3841b03d2015c08c8e7113c606820f4d2310e4201342b3841b184a0fe402b876709620eaa08fc11903d101e6ab9807881cb00246f74079817e042c03c832f01ca1b8408f418d80122d4208fcb5501cb01e405f8d1501ca042c197810b21ca089c2e98009023e37e461e818d004208f496284e2844f00246f9411fa286047a072cd15017e01e4872810b0c3a039411387ef0be2359c2048d6314d2307425e854902a62054010920b0f064832072c0bf00f2042c08c80e51a2a290430ec0090c3a1d341138df08e9b0024872810b023203943f78e031c0e2234375461d801211143a682270c3a118440a87831bde490c61e474d888a0024085811901ca1874230881501de174e0048d10844f106c9f7942d0b5626942524111a6e2174cac883e281cb439420d93ef285a309402684970b4639841fe89cd05ca089a03cc0e500f202fc088815f239a2db2088c07916ca01e405f8a6b02162d8c3a68b6a81cb01e45968079167a29ac03c80bf021604440728a6316d903965b294fd16da2d8c072921d25122bca088c079017e2c9453180bf00f229ac08594fd05362b845b18b6b2e36000491f811110a129ae5aa8079a49e01e2534cd631ad61524a5a407980f202fc6968a638ada1be47db4a619402373a17ec449159508c62b68dd480f3337405f810b00f22f845008e3e80f333e468a80bf0216298c5308023088a0464014904d287208c40ca819108fe088c91f807908020bf494d4a639a2a02fc085811114c329843a68a0117bd298662e946b1c6d20de222854926b23032088c119005202dc02d8159287202bc118882f20ce1f4ca6b894f1176257c088895a8fc308f441b40e5808e00a408c94a10fc210ac915889b210607ec0cc87c507563b749ab80e101ca26f473083fe940309d422a8619048203bc44a878f140129760c1904c901b1e0c3f9880c94b32054a214a4ba506510a4fdc87313f635fa439c15710e50b46168836680db0e0403649f993f20212520c9eb1ab528fe13e89a086e305b408c8370946f145c6b341e982de07a2518cc7f14ee042460e49eb8012355a204c4091aad078622289ea817f02fc66e41ad8822078205fc1ad017e33e2516c109185d214e4298814945710042db8ff08bf317e4114403f9f0a21d4739803e942339bc5e04a03849e46922f7cbc1185e373c4348aed0caa00842f78dca8f7b093c5894373803e0dca380c0232e52103c1258701247d06b60d68d288e93154450141ad8e9228443e881c30f7a2ebc0d687bd0fa205d40e18d1514221d2469284450ada28dc00f8411247e184c1219206944b151cb3847498f7a1f446928d15142206b400484450e9228942ee8a2b1e321044b034a2b94e63e446a34a259e820c945394749817e1ef468a87d114221dbc4d7856d02ea070c512874908023c62512ca671f2234aa50fc1c31745284e0048b9e94231ef49b287d0941b1954726467996ee54e457c41ad8386458c0b4800d011e476c38896ad035a0b94112825d068219e415141ad835a5a94b2583890545001e7a7885f000e54fa501d66d268928060008ea28f7b1ef469449fface22efa4f8c55324622f0a4f6c40f1c6527aeb1895f88f7b348c3de8d25097a11144f547bd817e36ec70881c317a6349422984bd0c26090c13687bd000e2bfa41cd25b107225324ecc29513b10e063b483810ebd11ee0048b3888f311e423d813e93d74b449aa49e988a60dea49fc7810f0e5834759862d27e120860048df48e53390c20a8ac28a3f0d6409c437b8036147a05fcd291a2a3494394837b017e24fc4f48e0118de00242a8882093d3380463793530aa233b249fcd15127e0432394c72906f734541bd89af8012341a49fc92b017d2086b388bc68c3b15246f7437b817e523c1bd8d151a4a1874b3886130a7a2f7a1bdc0bf1a2a34941bd892b0452208420089a90ae626ecab79654817f345409086e10e5202fa370c009168d02fe68a86e1001204845a38a27021a2c2405f8419045224fc47640bf9ef2048c05f8af291f7154458446e18dc22db468a86e1001234945638df9088a3fe44d78789083221d447d8be90caa39344f2c9971da123ee20c88fb26be39324d7c01b00c6105472346e19a2a349458c8009049e26bc4f489e50dc22a824f2c24f001211144f2846114c629a440a84bd250a28b43078a7111523ff451882671bb927a64d7824f001227a468386e18dc22fd24f4c4450036187492549dda5261b646f249af94ce08a41278445156a006c4d7924b04ca151c2a489dd0dfa4eaa4f2c549157912e689e84b893bb111455e801b0b7e018a4ebca7d2439) (ReplayFast.packedGroup 6 0x3a7c21d8cbd132e32e221dc01d0aae04241dd840108324bd45f1419782b6065c9368fb888370e1c0a04391a7ba46d4a5a4313945e372a108c3130f6d063e20a824a807704242ab81552cc210544098817103a1df43d790f300ce3a0c0e6803b007208441c89133031d10261248a2e878309242248a2e876b41e48e0968a85671b5c22041d7808e0acc0eb8072817f1cd405f43af88424dcc0268d4485fb05dc3788c9c858745e43c093ac85333e5421d8eb8844f1e5cb0f4223807e280a0cec4451c7d048622282fc81db002460440dfa0ce0b0c06f403f8f1200fc3c0406399ba018c076812102160cba031d5730242042c031819d1a562c648708a01174503b60768d570012356c076c12101da088c8708063008a438410342238446284c07642238242042c04980ed001237dc13a829881db048411390e501da00ac03187352d72088c0858bd3008e43843e5873d0e6e1cfc38283c103ba438c03940ed8446018c39a8bd321c21c5c076429982162882111c0930242042c14a822284f3132c3c742278242042c031819d04f2089c700947d21c200241d78add179e2edc1cc8298875f38041d78a010dc10ebe0048e0128fa2d446c88db7073209b441d422780c604840ce827928fa36541cc8e0121c2042c1138adf05322f6a113c0630242067413c947d1b2a0e6470090e1044e09d41da83af1b590ed665692d90f290ebe41d8b4484f304840858063033a09e48708009052a2444136826f179d09e60908063033a042c8708bd31c3209d48ea84a31a2e10244ec42239a3e09d448841219a5204844958222849755c432b843b2712116a111c7d119b9048666e8d291a2a018c09082230496088c70087351782438438b857104f205cc41a42798e6a1b7c3868a0e84973804049824b04f248c4095892112b509e659a8a20849700240498db10aaa27fa111ce01004e1dbc4d7804d246210846ff8943094625241e6942712b504860908d690242353c0908b2d124a34545da800911de355c86d8a36824304846e681211a2a2da44928be5044624945f280091bea48c45008e488447211c72141218446048459e42239632249468a824b044610849188ba30caa34aa125cd152d2624941d74081aa223c6203cd321202501a60a986dd203a53e43c3843b2c05018eab9807900c601a45b6810b21c22fa46b68a011c9901a668a806302160204197806913d502060348d1500c6042c03c90e113d6092c59693bd010251f4263966521be35245d88143089216e2040d3bd1ad6488440a87830fe64754590932d1836490c6a8406980c6042c034832f1a2a00245a38d1500c6042c0348081001206846fb4081a1ca0cbc9628d2680d301e468a80630216438413c806923aa2cf45738b6b244220543f98081256a48fc35e8ad4810311fc9848b7480d309e403c80631a2a01a4125810b111a020213cc07900c63454034824b04f253f459e427980d2018c0858d1504f201e2125c56708350206870824b095a159c95c88150f06373c13a971b1bba000411e8081028656cc4fd86fb076a0dac3e987688497438401185ef17ce111c271945b047a092c2c7930b177117be0118567089217bc13a922109c6516c3918815047a163c0c1878323fa192491e85410ea654322f7c449004657b4a2d823d0496163c32486fb1b3d09e6026856721c210049b983f9096212bc13c85ef178217c62078be28bdf2804286cdcf081e3912256cbe70343111c37540699a2a00245a38d150012018c085807921c201a45e384490dd6174a034c009021643840348a012b9e2efa034d62d1b6d018e0318d6900c6223468a8079165a35b48708bb513d601a40d084ac80d343845da8069095b44ec6b5406993d643843258bb5183a353c60f8a3680c734a468a806300f201a43708b6d03420cba034cd1500f243843b68be900f2345444680630eda438403481a11f3216dc5c18be7088e0084a944069801243845e340639a2a01e4034806316d237348708be51c9620842248567009a38d426387012752390c21084dd07f612c4257850c80c7223468a807921c2018c00489a516da093c2568c39178a00844e695ec895b2fa4011824f2bda100440f92311419018e58c8d1500f201a403184ad21c22f02286c5cd0b8e1432256c44921c22842031c24f21c25a4c73c87891eda12b4263806327521db4026856721c22f8c21084dd24620fec2588be70b9a2772286c3ab1bca1bd49c9406380123f3401180631cde573a256c76701ca10849188bdf0caa38da034c88d1a2a01e40348e4b09b217fc6e68b690ace12b41da8821009a316c84c8401081e0fe41fd85f11c8512b626c8c291b3a092c00490e10e9a1a4c2ee8df517ca28a442840699a2a01e4870806916da00244d28dd10012016cb4984ad2c0e10845068be880d301e42b3888d1a2a438403483b50a1a2cf43708ae115e611242449539253a2d9c200861c8a1b0ed403c85671a2a43841118677009a093c1da90e1185e2f0401095ed08024dcc1fc85ef0b9e12bc376850c8cef088c25684210c3b13749b985f1896212bc2e685c71a3512b6b4983af8eda2f8a111c0090eda2f1a034c0790ace136444684a31a2a438403483af167a12b426981971d3e4c5493084212752150436784b126e6088c2e685c7075639c41738de50cee1aac34a830a895b)))) (q (q (ReplayFast.packedGroup 6 0x1bc62238e5686c71b5c37885331c921bd437b8e4306c6316a37bc4c70882493480246f5a61a31da378cb690a67131c22091c70c42131c029922b113619641ff84af0a66431437f85088daf10644cc84ed1fe24b9c22085c70de2266422084191fe2171c2e692e709da1b5c7ff84b10c521b245b486ef1c92006c65d8c5b1c9605146c746ef8abe3bc4392418f9a461bbc58c8703031e1bdc1248c791f561e0c40a845d27da34ea0c7c62b29ba226c16f86f50e3e092469d8445031d1c7e973840124d25a1238bc5510b711c0e9868d2b0def18ac22b844703da398c5178cb88deb14e455d46ef8dde10647f885c713321104973862b0de318a433988228ddf18ac36b8999088210647f885c70c521b3c3778d2b0c56115c0f68e631f561e0c40a93450a8e1992377cb6b08ae07b458446d788323fc42e3899908824b9c98694dd05be1ea43144511901e31c21d4c7890f0621d440a957d14564882090c9af174600ec09085111a4634ac26385ed075234a230ecf692571081e20a8be2831f28bc72241218076063c37081211426002489d8df6824300245e382070012039430e8df70242579c230461d8a9e37d43598df8831f00ec0c7851197461ba458c445d882a39121b4d4bb238e513218ac6f90d661914a7191c70a22050c8038783102a117420a8d2684271e143be87811ce600dc9c090f8831f1b5c694818f265e048422b83150426050c58c801b0de1084e3828255042615e437b43158e0a09541d889c7289a0c5424c849322a221ba0c7c61d0dde048422b85bf08be205440987831ce6401c0a1810d04aa115c1d88369031e1c5c37a4369a0fe4f4c37d83688deb0ec40c786f48ddf2b8c5b983b516e11b5e6948b191a461c0c37786d70ddb1bb4359c5470df21acc9ec89be8daf1b5c24d96fe8ddf1bbc381c4190b4e29ec38146ef8036048422b815f099a437c3918547134e47ec7db84930dde454453d84010e3d1c8e77f86d780360484a468461102a1e0c7d590ff0dae36aa323d0d30c8d1c0eb5989ca8e0323ec5b246f7a852143a37ac12108ae16fc2b88bdf006e4e0498146f1a00e52343c188151cbe136a376c70318f6153c63946df8936142a36bc01b17e217b4b7246d58706123235ec053113648ac6f39083034604b48ee45258a4a53c235ccee51de6097234cd15b00a60a4c16e82050d310666029922b1136420c0cc8de72b160b7434cc3ff1ece02f234acf67096a135409d469394de5c1c0ff951e807700ec66e467990be3c3201dc03b14cd195e51d80bc831f095437d88e306d500ee67c803b031d0ace36a82b28c5f304c4d7403b935e00ec60989af0076586c26c84570219159e2d585668b73042479145b58832272c2d391550c19123618b86d514790cd610186c12e06407a0bcc0532456226c14181a3217900ee19a8a8d135e0cd40bc803b088e02ec5c98557272e20547d98f4d1cfa2ee201dc0bb273e2e4c5f295b917722f8c01d8b8282f30cd44d7864b0b72123420c8ee928c616a42d085b502f218ac26c85ef879212943148475088116d62dc80bb0832518c23f8ee90b1e13642da84191dd21684a31862b0c960ac48a98e9e8b6b184426c89a9268a4f9c40a823d1e9a50bc31781430dc62e446cc448d866a2a344d783350b72123422385ef0cad12367728ef5047a18ac26c848d080216d2246d221102a3d3424645b98b7256e469445b98176111c84387290cf216e48de4679876a333a32bc3b5197116be2d797228cab125c3ee4335866a2c6229ed0ab20510cd619a8ba30036111c30c827d1f12225219ac53d0caa0cd457084470bde2c2232ac9af0caa2b8432b861d16d1195629e8447003619541348b928cab26bc32a85ec8caf193c01b967e8a7b14f458c8335888e006cad887890f021e0c7b68815066a118229ec6570a7a2d9c1da8ae08cef286c796453d8c32195c22385ed17c6397c40a878324862dec8ea853d174d17b622385ed1ce6349c4098e5e8caf26bc32acd290c3b10644e58e970b4e002ca398cee8bdf4e5c2dcc8131ce617b22dac5b51dd1159e86988e0831f063c69545558062406c1ee85a70865063e0c79387135d132e9c3800908ae1552256c783102a487469d418f99f22e8c0c78d2a808b115c6d080451b31063e22b810b031e34a221dcda51ead063e0c780090782341c1f3cd2707770f9c1dd418f831e2c621f3c4190fd6172425884af132e197479587271cba3f5430443bb883256bc4f2418f8176063c21d931f08ae00241dd8c6f095a00dc1f3939f18890f9e0858d9d1886053c81c847f093e125c8a591191c090eee1dd84cb273e2ffa1ddc3bb07ce110e9cf8c5c87cf115c085844308ae042c01b841507ce46fa1ddc3bb273e2e1a21dc457087631bc34c8df70aab042c6fa44ad979e042c5e6443b887612b465e84cb88ae042c65d44ad803a00bc22b855702124bd420a84ad1c8a3a5c72444ad8216110e0fc8e4288772f9c1ddc45702162f920fcc4191dd21684a3187eb0d723a9415f418fa63e12b42218449088a07e421d83bb029e063c4e2818b16fd0eee5cb8b79172a40e424b849f2231063e12386e30aae0eec0c7841917d62e140c5c4d3031510ee222844908862f1c5c98155048e1b8c2ab83bb031e106421d8bea895b07e4371824718de199c0a783bb0802241454e91bc8877) (q (ReplayFast.packedGroup 6 0x2542ee8457079629e20d8c10b16d5067e7158b1881d7111c2089221102639cc00f933d006e0dcc87392271ff603ac179828104fe3a1a022c1f50362132c0d8800903da07d401d841108ae067c11782b5008a31bc3f78ad1237a204c11a9157005a10248998c40846b002411a8e0a808b067c17b8257011e226c915828300a6420c1e5845702ce068c02294a885ef08bc0cf84110de20bdc18a842c85ef0f2c17b4315862a2b448de96f118c50bde915828300a610e4a54423580125bcc702422f8012342411789171c6908be915828300a6420c44d89ad033e0f2c22b81a317ba34cc12b808f008b04c42208045111e522a022c45728160ee417b822f0aee08d4022419f88220f2c22b8433033e0f0a216cc650da6334a0cfd30d239e067c21684a3001624ec8ab85fe886700246098d08836307d401d8433082211f49c3845709b6199c2609003009e3fdc14584ad034a397415d91f50361136e9c390a9095911f6004847c8983069c7fb44ad8c562b4a23ed3871a1110ce0f69033007607b40fa82b51a4610441e584330ba6014c91594a9050610e421dcc170da631e221cc053005a058405788910a4e2462219d22110ca33aa204c00918de2b4462243c380121044a0281a71136279c63742b583da26b40fa419fa39e002ca448287033e05b4abb82b484ef10d425189f483eb2e8c0fa82770ded0c565fe8f73199109de01d8d2303da09dc18a8411181a0ed67ef8c6e862b00ec0f68449003e4cf40cb801f082223c469242779dea09dc224801f267a00dc208882b11e231ca13bc449003e10448f5818325d23fec082878f2326541a0fac1f5174508ce5688b8283eb00ec0f68d2303ea09dc2088233197a2b4462e42778bda00ec0f68d2303ea104411982770fea205c189d3eb18dd09de2ee801f0822253413b8bee84674e7c0f641f5846634ac224801f082248844a2923f064a205426f8f4d03ea55220f6c457007607b458c8411021658ea13bc27727d507b61da81ed0076104458c8d2307860c5418985d3182610240a68c78881312b491e43e18796115c35943158626104422391e718dd0c4e4d7831300120c54688831507c2007c20883cb08ae304c1988409247a49dc33f8ccb19aa2eeca364409882212b21f0c0092c3637da18ac411088e479c63780091a0e111c1e58457261a537419894c9047a1e2c2a38549062a34f21e1c3c31a450c4e1e5845706250f0e7248411088e479c65d80092c3637d21ddc435168e4c341e143b59a56111c01d801f08222c6404a9443102a48fc3c1923d076a138486143b5882202541da8bde83db00ec71586e100760eec7158b6b08ae07b4b0d8afc877700ec7158ae716d6007c208861124422c6c56b945b247e20540fa8f4d100e137c3194379a44618940ba922d0ac232748468fcb095e47ca1bbd62b1ef10c6e0178e97291d00ee01d8cdc86274c34359421392fe261c18d898083d313b4299403b8076299a0afd18f013104ee0538c6e82430b4c24c8376814f0424606403b814e00ec67c925f1a45029e05380091b5e04849c3815e814f04840af8b190012115c085803b04260c4c6fa828b03d231bc145800901ca1bb405381831be21c5c61e40a7899a1bb400480a70022002c01a813b187a3eec8c3909c83d300241bc8439034e37bc2638ea50012115c08580a70022002c0288f5d1b4a0f741f18fab08664a847ea87890cc611f47b6853103d10de663780090036069c053800b1bde0de47ae918686f3002422b810b1fa63f4421d431382421bdc090815f00762c64109831306f2274c1458f0f030622a4376840908ae32e426d85b918b10de645489a90b7e2934231431385160bf60d38f0e8427115c9c390a90866400c005828d21524e1c07283dd07be12642498f1d16923f020afc3bb0012115c090810b1b9a36bc0af803b02422c641dd8dc704260f845e0844908121c0a109c5c91782006c22b8449006e184c12495b1112a1e043c182671ce620547fd821303063f0c17e837919262ba461742fda962324a109c44924364ed4649415f877600246d783bb178200ec0908b190776371c22b810b1b9a057c12484490625057e17e82490892006c7d58dc909823744305856d077a057c200821285fb56142e4910f1cba112422b810b245e3eac3c08e731f4e3fec13381831ffa38bc31284af05fa49221e0c613049246b21ddc12100762c644d7845702160eec37a83c117ca0eec103801b17c6184c12495b11f2e28bc3c186d9088a20545f08463098e151c70643c188ae0eec1e086f502161c7c394861d19751c7e22483bb081200dc224870308023de465c8c5915d23ddc0a28e3b0f064f1440a8183274a3f4c723470399720924a5843c187821bde22b83e7821634a21e0c3bb0dea1bdc1f383c1049228bc2228be08def15841f3841508ae042c5d1801b089257b49c183b117a91bd622b810b1c6a16fc00d82492bda2f7a376c49b099a05948a491048daf406459946b3886a0f0ea6e8ff125ce0b7c16e90be86c715b418ac3bd00a64c34a6e94d30d564202090c12119f1063e89f86192ba504864d781210076348c0c786d706c62c64694961b0786067418a86b313bd0f0e22386ed062b115c155801b099a11041e183150af247e40a1948c878708f431d83c31ead0aae24c8493238e431422085a30555) (ReplayFast.packedGroup 6 0x2dca117c045007608bc0bbc05302ee0ffc7b3926482ef0ddc22b804500760a74915810b0cb248dc76b82050cda190c149951f04b60b6c1be870502ee0b42117c447053a2bbc2df8a99163507a6117812101de0a04022803b09b20a741148ab505e607a417b84150c9e20dc71d42f7888e488440986eb22662c72179c4570ae626a447441e988ae042c022803b00a60a74349922a82430a0420c8457008a00ec14e810b2b1903be077930d050256e4022803b053a08a40f48ab5005e0a746919223098e5124b148639238e04842af92f72d720f148569337138226c44d989c3067259220f4c28101de56e4022803b156a4c3422b810b03d21174179881b1f0a0bdc153826705f90bdeadc8ab508ae042c22e930d05e6205c3be8067102a3ecc11e942f02860bdc18ac0a718f10bde19a86c10caa127c25d917b08fe41cc32342f39ede32f20f4c281008a00ec077922b2b722ad41338ee5088e08f4b228a832a5903be140822f03d2348c022803b24560bcc40a80ef16310bce26c820308ae042c029829d2a6648849a284010a8e3fc49738205095e0a4c8dd963927a20df41ed9155261e1d8c69641b1888e06c437542b5803a4ffa141c01b2bda0a0a14dc29d156a08a44764297806e193cb8d8b6a8507006c10384e317cd0a060228cf88343172482492a9096901165338283008a104478c81a1001237d400f804505064dbc0d08e4303420a0400f80450506392495b933108220f4c341936f0b920dcc10590a712b908ce5c9823317bd0a0e02281a108ae0a7450f428194ce115c022829d0342070c7c88ba2843f02840059576836310047eb41a194ce08bc0228447064a163c0d081b10c56087c11e94c2843f111c19284112442206c43a8f85102a007c140923e8363011414d82828343115c08581a11c6e068414b8457021606c435f8f55087506c60d881a1852e011400f84110c56111c9108325247e205440d881710ea1df415a81a10d7e3d543418c0f090a31c4084826f043d0b3e14e8aee856b0a5c0d086bf0822007c22394d1247d06860d08b18843f2adc10f4297808a0a5c14dc23f19d506c60d081b0852f0a0c11741b188ae06c2141c045003e1044315844724420c9491f881510363e1443a82818d0618641408471100d0a061378b5b054e178c10f427faaa231ba11acaf309122d8a118c24109c506860d0822f88ae0f3a0d0c0450822068210fd341100e194c32886c30afa202a108ce37213231720fac0951a8229620f6c2112e0906b60198016833f13340b28186833b44cc81a418d9de2502a0bdc0952b6a29620b8ca4b012903ae9f1923c808b337402280eb1a7e05c20bacf410c6d05c607580450076007c208845702ea042c0bd8171001206343f7819d186e4b9440a87830fe60f441e9847f0b1e067c91e8f77029653148808c20833f002422b83cb06622d4a0cec45702161fbc00481ed168d06360b8817b08ae042c0c6819f035a07d41f6819d08ae042c208878b25ca08f440a8d410f061c1491e93950dcd07d620881f50a4a0c74a788d99102a095442541f5803e10440fa881527da510c72a41f58f061fcc91e83d30296163ca628da0835b0f2c22b833108ae06bc2088579035a20543c195b51cf210fc2de90b0835b4fb4720419f83da111c22b810b033906360bd817108ae0f2c1988b6d08ae042c14d81af003e104437c870125ca205440e87f30f5e0f441e9847f0b1e423c5d481431136060c0e2810917da2bca0b8c17b08ae042c208819f18de1fbc0b880090462115c1e583311a2505c622b810b033e063422b810b02f60f2c0cf8c6f03ea1044217817108220f2c22b8b6d16ca153c5b38391077505c622b810b0df215b41de89270ed21d9483f8171059e06b20b8c56d02e2144c76c8e9483eb0cc459286f912ca1aac83b41ad8012246c598419f82f6115c085801f0822067c10f83e1035a332c2228a5b064a09142c794c5191d06b622b810b02f6067c10f81ad07c2104422b83cb0af210d497392211136205429c95b4835b115c08583cb035a07d210fc45702160f2c198822f04fe32fc00f841129ba532410f823d255e39e47ac847f0f0a151c3fa90c1046909fe22384451cb108d6a5b863d214a11042e384ff1dfa181a117c45702160d8c0fac1ed088e111466541ed8df210446ea854725ca5abc3c5419f82f6067c22b83cb161206b608586b2833f05ec22b810b07960cc40cf83631611067eb0d8b0c82f705ec208819f2cca304c004845702163f440d692e50f16205411e884b162906b60048aa8833f00246098b4682f7131c22b810b02f631bc7c18fdb0ac252240d48f3f0a120a1c984829682f74c3463741758076067c69440eb974603ac0f68045007605d47768411003e05ec084877325ea1dec2a387f307a211fc980417b806e1044afd8c1082eb07b4022803b18de0f2c77a81b481d72e8c01d804503da03ac12b81691efa3ee40c195d50a8e148c74f40eb807601140f680eb03ea094c0ba8d2b035a3a94263801f082205ec44285470abe4bd405481052a8e4f3407041f5807601140f68175008a00ec8f881ad98de029c87340eb81d634a20bad1df24e205d49168561011e327423f823d0db24cc43fc87f31eda06b40fa8bad2a922eaa0fac175193a48b47e58379192106b600f8449035907b601d84111632))) (q (ReplayFast.packedGroup 6 0x48c421083fb0b6e389c0618be6840f00247138bc683f3066c0e980e508ae01f40608041038600ec0fc804d246210841fd85b717be38dc121829683f300240fc824a83a7066c072845700fa030402081c31dbe27ac5da803b084201341fd85b70bba28dc9a2881b10ea09f4abe419b81ca0492020c03b040e456422b803b00c6066c02282810082074c026842107f616dcb3889f10187111c06140418076011456d8271089248c43de846100822d0a140c4570076018c0cd80450012352c026923108420fec6aa85b7268a206c43a96f684973c645e441d3801201144ff40c181ca030403e8d731a46349c092855719ba5484231412588ae066401d40c181ca0114060862f17390306022844901820a0a076ccc317f6165c0128613048e3892072c03b1632009c092938d02da01f41508c6f01ca199c0e9803b050200ec371814f114603b4350823d0495039601d8027271a0392150cb192ae600ea092c16d163201f40928d2302ea00ec140d6c319d505d601d82810d421b8c11e803b00b6349c20781751eda206c1898d80849b053c5f7412582da00ec58c802726ce093467582810076009c9b3804508ae0dc4092842a850335cc7a084f11819093658c816d00fa093401d8027024a023411e8280824b01340138124850327b47a086132e663892126c16d00fa27b445a4207808a371a0cdc0451f3505b60228cf8824b04640b68097833628ca03ec09700fa024601d9287012103064908006812345cc01d4081808a2f0203ec0970122115c11781c301022b8401d923129fa01f2040c0091652020456e409780764d9401d8091045e1b849188b1f29fa00ec0378ae10892516c22f8001004a025c4094091840e030458c8457012204940e1803b004e131c67285d30882183c5f384490486093421093730b8e18a436493a304ba05fc512850e849b01147a0850d236104960228dce81230244943803a812302444d78cdd18de049422b8a1e824b09d44d0803b004e349c21093730b6e0a5c11e93a28123011401d80910502154c21093730b6e0a0c126812517820a5e22382750ab621dc43a87990f2e206c154916f03761182092c0451925024601d828105060494022824d052e2f04022803b08ae09d415084010ab24dcc04885b70f7e21ac2ad42a1888e011491096112a5a587440d85e31f0a02446c14297808a248c9538b8c8507011466b40c18076030458c802713a1030601d936516d600ec03782830182108426e9373096217346758ae1048e09f4150885f0dae55245b686d90ddd0306117803b00de53f415580c10b2e0a5c57242ab966e28fc56c40c1848e584204bce730182025a14bc247052d0a867398ec72b124b5a14bc27d0c2248844299226850700ec9b286e0850301144654271808a11ea117c0451679081e01d8e01163107e62018dee83d339bc6ab41b19cde31fa0ccc06318dd04f60b5813c808b066401d8045135e48c46934199935e00ec022845702161774a4f40458012011468340418fbe0102061d52b26890116197803a800f09b40038e8a8077299c0618045053600ea061c0c303322c62061c281135e030c022803b053a0c6a061c9af018607e414040c3850226bc022803b018618ac017841907be16a42d083dd053a1ae42f74199935e030c022803b050206640d88ff90f0239cc695899703d2099c7fe41b1833206c20f4cfa7174506c6022803b01863fe43c08e73205e2e8a0ccc199050222a469541998186014c022803b1ff244ac1d440c3935e030c53341778e8606c2080c20f0569030e6948457008a00ec14e80c30202042c14a828109da2ad40f4410188ae042c14081012b7200bca0e80c31a4e011401d8ceb1a562e8c090c23f233d043e1378be68203030c22b810b008a00ec14e829502022ad411488dd0332081c12082828203040422b804500760a74061810b052a0a04b1a810f0ae626a4091890f045e22e2087c281139658d41e48e970016169c20c810108ae011401d829d0186042c14a81772c961ccc48882f9123e043c302915507f9043e022803b12b61a1414e85cd0bf2089416f82ff060a0484499873f11760a840878901119a0d8412d4177853a115c0858295053a183414f82a3060612fc815410181860a040bb8100840f117413a820682030404022803b08ae042c55a829d052a07a611488dd04da2e8a080c457008a00ec14e810b052a106474b96350b4e272c005812307f60fe42e684af12de45541a9869b03d2250c14b822505d20bfc488895b1176257c4b0893314720c54080836f1e5209c444981070fb10a5e46e88ad045f0c5413a8989172507a6b1a82090b6905de022803b01860a040bb829a83330a5c5704177853a115c085829508323a5cb1a85a71396002c1fd83f90b9a12c4257915506a604860d7891112be30544b08319074a3ca449940c3818634a2077c29d142e097c55a896a81870a0407780c308ae042c090817705564bda0bbc02f2b720c3c0b490ae8243348cadc804500760a7411484d908ae042cadc829d024226a42b98ab5137504860178198818703bc140812103d2011401d829d04522ad422b810b00a605dc179922b210656346f3869905ba582c01883d9289a0b2c1df88ad11ca096c24688df1092030c46d8b61166505de22b810b008a00ec117817708ba0a747288aef1532) (q (ReplayFast.packedGroup 6 0x33e466e8ab5003e104c9ff41c394ce33e47c08cdc821f09c4048864b004e05d410e8d2719f233748688d068123192c04881c3021e349c66e8a671a0e103444e41c38452192c0e9829503862372048c09102e909c692f8269a4e24e7c1c241f983f211b2126c3fb2a76002c98e424b994208ce4f782cd1b4108c613a8cad228e5402117c55d2d99087610b9375083e4dec99283f483af348c0eb8c6e8433294c103cc9b080e324a0fcd4630a063be20fad39f004e0884740946483c7108c73541e1944e2cf42038b4683af364c0ba400980122fda0e9c0091061070e0048bb283370024aae41998012385a0c7c0091c3d05ee0048e2282ef00246f04175801234520b8c0091a3105b60048d20824b002460540cb8012347a03ac07526f6032a087c02f281e105c98e937b092603ec99284b4821b002453240eda1d611ac12b81db057a19dc15c40c3aa12503c017931d018356443574091906a571c212846681030024708407d8012356a022c009194d01060048b54807710944cf400981220024076803b02ee26ba01dc07d1745002622b803b001201bc031817122b20432004c07d008204941398447008a00ec0608bb500124d145e3881b009a108443a9552808301f4020803b024a020406080c3004e51245da8bb917c244749a94081807601140ba8421009a0fec2db8041024a03040b684c7088e01f422b810b0186009ca2484410c1e043c0408bb882eb002403e8bc6824b01f401d84570182018c5c940c1808201f401d927315c10206a7f9550808b024407680c10012115c0228081024a111c07686eb0181020604080c1004603b403e85f1046103060b880ed0182115c01d829d00c60104085804502ea2c64013915920c620d42b98ccd283a075c49883970ab224f435e842a82eb05c407680c10102111c03e804104e617c4061845b10363e140ba86bf2e5505d6040807d0be205c4076845700760a74031823282e300ec9b28b18818303b422b803b053a0662040c0ed0182297c04080ed018200240228457244204960bb83a0818305c4076829d024a030422b803b00c60104022822f004e02048ac9063106a15cca0e81d712620e5c673417180764d9411740ed81da33720b6c07d176903b601d807d0b29030e03e8ae0810301f404040c1808a5be204bca2919d501f6048807d0892025c0b6802304d20304691407d8182025c2248041007601f458c80271a464e5cb8a941d19d501f603e8cdc818301f40608a0119b9030604b80c101861d2469240c380fa025c6709523018503064d7803b009a0304210804100fa025c0d784c709ba0fec25785c71632009ca248441218a1bfc0b485232a1e466c254868d078a27bc69640c3812e05d467040c182da025c693944310363e1401d804100fa06bc58c80272892337413f8cea80fb01f4048c457079e010203ec09700fa0304224816d004609a4691407d82da030401180970892024c4d78091195e2fc4a4681450076030c03e8d26818708f4020840f03ea1c140cf8c0c8123010437c809108c2203440a4091808200ec02685470aa237546928401081e024469340c1818600ea04bcc6f01da025c06084570076018c0208d3119d6042c5148d2a8183010402284570076018c69880090892042c6808cf5271a00640c7409788ae01040858d2b007603b42248093012e03040b6802302e2103c91f847f1a4650e4a684171808a115c01d80630012025420083a113da38ec02684bd0a9237fcb318c58818305b4224802308ae00ec03180930082349c207944b288648fc0b895ed0b1e205423f8143047a1e0c6a094c50182086460640c18076046453f80c0812f03b40bd816d0046115c01d80630892024c69389af081e013491f81710286025ca688d22812f115c01d80630052046404b417b808a115c01d806301da024c02084c728fa15842a18ec5033635cc0bd419b889201140c740ed854231ba061ca5700830104694409187f62d741fc40418076115c0b68925174600ec4d7804102da57ac91886e880fb05141d78c0c8083030c22b803b00c62c6403e80ed012231bc004819b124a01049a98813038600ec22b892522662e920cdc0090335070eacb8bac8337011401d8b9d0aa633d2048cb1901860242076c0410892030c01d807d001203b49a988131ce605d48cb851719b105d60c4958681db00ec0618457033101060208d2481872c6403e803b004e4e344d7407d808205b458c8d27018611147a0807d0076115c49281250aa2078499a8b988187349c03e8457007624945d389a105b2338203ecd27018600ec22b892502ea01f4076964f17de07845bd40ed881e009496487f5102e4fb490e8cb50076009c4e88cea80fb05d406180ed03364e7c2078c0f049a01f2076c40f016e009441c92c90fea205c9f680ed03374d9401d4175881e030c01d829d004e05d46cc89d107d234bc608894d0fea205c01d805b03c64fac63941758186066c6088eed02ea34ba0cdc597081e00ec22b8925004a51845d340c38186349a072d2472025030e01d802726ce0394061803b004e4d9c7008c0d19d6103c41c8d228187349c2cb840f0076009c9b38d991c02030c072c1190182087453640c3982213c469740c1808a00ec22b8e2c80fb1b8c4eb404181ca115c03e80c10082070c01d819b03a607e42ab8207009a) (ReplayFast.packedGroup 6 0xf4c3fb8eb31a461224630415f89462da458482351e262ef45b38597140e2fcc4fb413d813a04f4b61846908d610042a38ceb181a34a46878d22827b2bcc04e8b6316d208d40a49479177a25348b087f716ca3acc7f1915f16d9027604e936515e6009409e815f28f2380465c8cbb18fe19f464d415f96d200945968b4728f2057a09ed36516d22d1c5968025027a0ddc0afc67d16cd04f6021802516ca443413682430cfa1e545b38f8502be513c5b6409d88d2314c6c99479194611ac200826916122bcc0128b4716da2da45b38b650b2e06241e987f90fe23db473987fd013a49fc13385b70cc64fdc36b8f1b027911162449678882b07ac8b543bf94ce0ccea1f817480af015c20e932508290bee1c2931a852329dc89a94531581080688487891eda39bc89a84531c7505a68b89034824f0ec40b7816880b3016413f40f58c3e169c0ea4059821615bc2b2861f08820b2c2b5841708460efc02c83f511fa58f42eb82e10d8d016630f810b0ad615942b78441082e108c1df8ea901ea0b2c2c484250d92016409340f589ce0d5c1484059839641941ec80af06ba246410080dd01ea0162093c2fb021615bc2b284170c3e108c1df8ea90876109480d83e3024e00348c896c51e6e04e217dc10b0ade159420b861f08460efc75484250ad6106412a86c7052323f4b1e41d59fd21ec443e411b82163d546c98d8719323bd430f86c91e4e1bcc7548d8b02b655cc12b800d052204e4093833302350646085861f088232646c382cb1eaa0a0413f8ef5244a190412b90cd0b0217cc2d894850e5e19bc48e86f3070a0bec6c5815b0452003409c833303aa06447604291a9460a4221dd3d71e36464221cc6c904aa3e7478f87b702b20382144cc9902150a1630f82851d52190415794a323210a1613f84390862042c2b78289290a3bda08dcf532321044e085856f0ad6187c23484390862044c0ef811b1d52190412a828510fe0382142c6c91e3d046e0858469087210c42b78289290a1c22089c61f0226046c142865f057617449354289821615ac30f91912d8a197414487b70b9e20bcb2f80e08873042c2b7856b1b520eea171c61f0bee17f4a3d8f2b0d1e1902093c6c711f20b8c16d812703bd0eee30f83bb0e5e3aa412a88fd2c7a2c04363443590fa27ba153c20f054d0e160138835070a076492b44338946002450241b59dea06d2153c243054d10be22787d50c1e432a216c66f2bf903060319435018109362e4824c818300ac6d480c1042d10ae30982490dba3e5a210d17904f5106650d8f9c854f09b415343638ad60d8a20ac1a10cde412a02bc41d00ae17248768e930c09104680f954a881f187c47095088813090484f436f884611941b786270e3a1982113c7210ac6089a175c20f05d50fde2e4841d07ee19749549088854f0a9c3e087bf0f863a9c739877d1cee4aaa201c61f088211a4235825707c23aa491285a50b3e18042f988f5057a1d6c16543e18c3e1104234846b04ae455c2188ea9244a002c1f083ff0cba3cac3a8853687535b0411e83a887fb0e943c043fb990a43f463e43f98c3e3ccc7f443f58c3e3aa41b0864087db187c39743e98c3e11042638f45039711d40e543e18d2216042d843cf8c3e110441a84f905010f0eb2c810a877f3fa43d886c68777187c3978640877300c420b954b07be125c2b343af899a110420596fe83974c3c0e584a481f3187c22084d7220e02bc0b086f301f10ea62c78ea8874b114c739883f1796026a07cd505066603e21d1c61f021657247998aa30ae90e8630f91ff04aa33bc16592250d2245f21c8c6d91d6d0e1620f905a86fb158c387437384da062422984bd013640f43c740a986e602a21bccfb30dc6295480b43778aba57221a5c41d0342412402a84792bea1a52054c4cd02ca3f0c894895128a202a41b180e1224615a41a543738aba0d8a1b8c55d0dbd089ead49059087e2014113854086df00c421187192bae0f72179c6e30dba0bca198d39f1d3e0cc497b9463084649321b1c4cd0152142a1a9c24910b90ce6390856326710cd6918889e866356448a9432f885208841d1911a864b45240cf4075906a00b4a3c841f009a01d218ec845042d057e214918081f700bc9f980c2816700c49f94003805e4fcca848417263a503c9bd849701f646ec25a400188aa09f40598249000600040af431b84fa02cc12480030fda4e9a189d0ab08810c3e2008f648183105c98e80c107bd0ade15b82bd06fa195a17ed0cd05a61a6c97b40f181e2246217bd1151ff50bceadf8da083eb50fc21481f485df49cc07642e982e649ba16cc2750c22327c31982ef055248a43f3871a85a317747f680948537016c14d42cd80b628c2126c41704990b2e21f95a0836b3bec0da42b5a7b6042a155c2dd29c10a8626a9312852f1ddc085428388ca042a140c46b021509fe234810a84e7053c412421d8c26186a0f2c4991bd1075e2009324832b1b2438340f181e20162024c1950091074e2d5849f203505a664681e5020a060c00d91d8810f0944043409183ae2c640488273099a05a40ba81af043a299c0ba81d319ba09d40d7864b0246029c14a897c83a7074c1344273812251e40ba421da3e23d8c58289510aba5b341a787c683f30df461541d3884607e2087c01f082659da048cba304e2043c693809114ce))))) (q (q (q (ReplayFast.packedGroup 6 0x85202bc0070c3e015c0da80cd1c62200c0a440cd8342348a02bc0070216024c02b8d9309460334072c10b0c3e0612066c2351291015e0128037000e042c30f81b50322110425d819b00ae1b6c65a8c7f2012039465c40578216187c084805703820fdc0668e3102f638ea066c01f1a72584c06641c19be234e46f7419b80b6100c085419183362c2202bc61f00ad05a694b90cb047a1fc40748ea8813b15341fe4025981a001c085809d19320274003802502d2064455e8abf034312f40a4c489213205249474191800e042c30f943f28f2361c13f83ed08023aa411e9419252e37ba0b4cd930215009604e8025000e042c30f80931b2605a40c2c11b1b0e11040c8827f059617dca6041698216187c5138b65046a2d8ca1f94791b0e2ef45b684eb07da421204ec007220e02720a4c54708020a0a04ec007021606840da809d02d2052436d8cb7196a326c25e94bf24ad052608581690c3e3ddc0a287810f0e3acc0a48e311be2122487492570b1e151c0e04149907e39cc085861f030a111c92b8dee813b187c5298abf157a06242a68149097a0e9404e4169839a2d940b48b08839b0bec683416996c62d1c20f8168836b4d2400341a1800e010c9a481a1027a042c0da8cb7196a12f44fe96631972151cae441b58086042c30f8ae91eee38c43c089fd21d239cc71d858f1cf6572432082670aea1d448c841a1808606845298abf088a2af20d0cc6f0086042c30f819b24e62a2441a846908820a040a184010976151c9298e311ac637b46cb419b96ca08d4b3c8b62830b151c30f818910060e9204ec4890fe220cc809970d09e501a6a658772808b00dc107939a800f33e40038d288083402423f91fa800f303400381751932010404e805b0246011426c8489094601a420983b480d35a2465c404582ea0104003809d1a4e3afc20987fb0efe1dcc6518cb48083001c04e804102ea01140c2924321321e1c2008eb32622514c0a984891bf201a48af87e51aad01162038f7109ca4264b1d8d628083001c04e8185008232642348401076901060c28007013a01140cb8040808b122426c805b008a128c091819b116d0616003809d02ea326465185dd0a2a192ca298cb51bde101c227801f02121dcc8ec877b0ef206143f98e730ffa0f4c1e88e7b24c65a1c2c985c0831f579475f4007800e3032034c24f00d105ee209879a800f001c6924057ab2a4aca004cc7f1f0232e2003c453000e015c69184bd001211a2072c3f71936101c21791e8817f20e46754009880206d2003c12502e2015c04e8009053a00dc05f8aff006e05ec22982431d4240fc23b8007098a130c1cc83950b32164c334400980ae027402d81a101ca165c2098009025609da072c453031e12f47a080e48343114c02b809d00fa0734040805b0802101c97081a10c1610b42b88e1b02da1b7421941cd810212f40dad2471299015e04e8057036a073401b8d9318ae5af45fc41cd836a027402b81cd1ee23e0447b8e3b28a637c20e6c1b51b2606d402b809d006e09a40e682d72cba38ea16bcd751902104c84e41cd80b6024c6b28cb72c7604240a28f77080258043c3918108ca1eb47208547039a0e6c1a5816b19d509a60da809d00ae00dc574826905ae597465c42d79906104c1fd4269863e183c229807f003e024c0d8963b0492225420084070676099c8c08c9b030617249dc834b0cc600440b58f1b10a906d6092809d00ae06d447b8170836b06d408b807c836b00dc0228ae902e1015e04e805b036a3e040ba826905ae316414e805718790b5e04e817504d2101c22784d9003e364c5fc82d718ad09a604e81b51f02349c04e81b502ea0bdc14e805b1b2609a402b8df084d30a7400f805b00ae326c0668269080246046fc42f782ea0efc04e426982120624a0391132b0506d604e81b502ea0bdc60e826915e50bde66e8d2504d2114c6c9801f01262d1c584810903120334200841308ca2d9c2a382f702860d2a0dac09d036a30341dfcd251b26101c00f80cd18dd06d60da812485af0624a03918b0f1e1e442cc85930fe620041e8926305ae55320dac09d008201f40b88407003e03340da804486ef10040afd5271eed04f655f8ae914a502765338cf9077e02740ba815f027a0ddc61e444788a606242a684bd2d3a46621bbcf611839057e0ba809d077e04f40af83771bea355c64d824f11ee37c4b418df3224e165c2008f3b0f1a37ba1bbc13d05e604f41bb8447089e1124884824f0f0a1fd450c81b12d063f8c7198e47091201a2224cd6318fe27f4b418d66888f113c0d8878d080213921bbc13d088e3d846b18b211aca054c1bb44479ec2364c63f4377a1d2490c25e893e82bf0efc683809d02ea04f40af82f39ec235a20afc14521ee057c1798f611acd0bce7bb87871d6605141bb842905e612248af93111a590bce7b08d6282bf010c5748f611ac904f6523963a813b0efc0ba813d013a316ca3c8c1d18b230f42028d7a813b05d41df9479027a02740af8e351ad2390c6fa84052129057e0ba83bf02be51e409e809d05e6111c224957319351126012867d2ae632e2223d57318fd0bce41a844708d211ac200854722c2228c0b382f2888f51e46b196151af638ca0afc13d165a2da4a3c8bbd1af62d9a09ec09d027a057ca3c96c308d211ac200854719d63034a2e8d29004a) (q (ReplayFast.packedGroup 6 0x337410792ab0ef61e0c3f981488153001c012808907ce01246d48a66810f009404483e728a6349a02bc05708d5021600380850091015e14281128093015c8838049010e02a4011808907ce009465d8ac31c6a478c3c2877d28a6390c20980231586390cb1d92ab041e35a202bcc6f0112012404380a9021604fc012861f01120f9c75783f71a4a501c07c8e7300ae38ca09fcabf01f22af2085ccbb158638f44f48e34815302241f38007012602a2043c089010d03c60448d28810f021c1f34089811200940ba804928a6008c99187891eda44d46934089804a05d400380891b52012408b8a7728a6063c6b3408982160094024817501120a74078802326461e0473987890ee23db4003829104da3714960830d0306521a085c025009a001c01480490112008c99187890ee2093c20a891881e301240448175004a514c10040898092008c04480f10216359c30982492b621e247b68ebc821705d4012943f02ea0124315963b08024c940118613049256c43c487871eda3acc533965d262238cc72386dd0c6a32e40a683cd22bd03c604481750092008c0128007012602a40788d6508a6042a078c0f1004609ec315963b080239cc09f965d1f6904fe5298abd22e22afa078c029063a4dd2044c08902e9026e55a8a668113514c0124087a87e0092024c007273e2c62016d1790dba19e2012c007005a009404380491aae47546f884531b5e008c9a1826d04821e0444b8e731542297404d4049800e05d401680f106c6009404380af02b201246e68d4f0c3e110453a80190036037c08c8a948093021c7b08025010e03c401680071ad201240b44025810e03c40168175000e364c04491d50c3e11046c382cb04fe135426b83a1027e0eec01296c507f217ec3209599087104fe30f844109ae47542358d870e123c6cb8240f1800e00b48ea808701e236bc6f8811708a607a2078c0f119f101262008407080a29dc0248d6681e3021c016811701e2008c227800723aa3d84085cd651ac612f421040f1800e00b41b18174809300a4024904c810f00b400380859dea2c62016c085005a441c0438dcd1bea0bcc044cdf51b9a01fc0ba80072bde58ec721832f25b5021e0ba8085220e00b40438c9b089e04fa043cd07005a024c00381750152021426980871b8e03c46be86e304a235f40168093000e05d40548dc7029a021426980af220e02249d381830f121e1ca4387e30f5a0c34139833d1ba20e3c1be40878126001c0548f61000e134c01180f10086113c8838ceb02960944043910b0f12060c3f19487061a05ec08586e3067a06ec14c410b9ac638e4a33963a81e358dc0c18249011102160168175010a03c465d8c9b0c3e324c00380930152110425d84d709aa32d4011861f02d2100420384050506294c65c85471e660e8c3208c890db2240a078c085005a05d40038093015203c4085802302c2187c0b484410802101425d84d709aa0a0c2a3818b01f22164b9a8e3a831738c4b0a885d047a0bd2085cdcd1b92042c6e341618086113c71e90d71c6902a69a480a8810b18ac0168175010a32dc64d8453027f06c4649807f000e57bcb1d8cb9080e0cbc5294085800e05d43158093015200b40428f7101e336bc6f880f91bdd02264fc8eb1029a1e3c86a8dc6810b00b400381750c56024c054808919d6052c12880850f021e1c7398eb301e206246278eb11bdd03c603f8175000e37246f88d652bde58ec71d832f2c01022600381750c56024c054802d011203c46d780f91be103c60a6844f01e212ec1249179084d03c6021844f0c5601fcb1b818313f2442c01192168113371c71883531bdd00b6049800703222c640168161015e134c74f818b106a022409f8625068e0374b0581f301e106460ba8007273e2d945848b4703222da4523861f008606242298007221a039c3c9871310860ebc4d18b62832305d4003939f16122d940c48b471d62001c9cf84530f1e064493a8b628323001c31580930151015e209805682f7052c3b5410b8a9a042a0b4c61f02d105261d48e7882170534021844f031212f4886827913f103e668e883f1ce64034307844681cb113c02190f0813b1afc01680f8804b3aa47939224800f001c883809d004a001c30f8c2f1b92114c072831f0882371c26a84d71a72054c9218c930f021e1c7398eb302162cfc6a7410b9b92042c6c383a11ba231d46be40e5804a3724617809d000e024c59e80e5192606d469c8dc6813b001c8838025000e042c30f8a95185e37240a48b3d013a50fca3c8d870502364c1f685471b8e3aa432084bd047a0e4204ec02502922cf46e48c2f000e324c0c481b5013a371a0a4c0251b92001c0858093079e49cc544883505f603946e38d4f1afa050c6d789691925027625e809d2485015e3c087f107523eaa012c007220e009400f80070216187c02b814918ae05ec5fc819118aa110426a84d7033630740d08c3d07ee3164209820f03e1068630f84070e9e4a5c107823d05ea31620cdcc57097a042c2358d87074233ac2a38a4f18bd064602b80070c3e042c012814918ae05ec0c2cd9317f105ee229837b063e31520a4c057004a007c02d80070216187c0498c5715e6114c072844117f212eca0381890f221e4c4008843036a31542a685290e2619742db9687187a0fdc62c83e108262c2c60e40cd8afe) (ReplayFast.packedGroup 6 0x44c6fb802d220e37d2089c1751a5600b49ed81e9005a044c1e18d28822700b488396fd1c8501a60ba811303be131c2ae81e703da2b140eb806883db1574263802d264a100403481e9a20e2b0a0f3c4c71bee00b47578df483bf044c0a2814903be381c55584530312415a0efc14900862ba471f41138226012602480251b9e01240ef81e90042079a0f4c175008613345748dc90aba0ddc99241e783ba371a0efc0491b5d077690891e2839b00046b4413d99ba341c0a2908a8093073409e8d57027a07347bb87811ce601041e5804900862ba40ee915d1aed07760ba8041079601247bb878103ba39cc7588183098e157427293a10a7e10044339181083504f60ee8f770f021ff402083cb009205d40ef804325f22ba409e9457080a139471f413d808604f20efc1dd1eee1e047398041079601240ba8df71946077c6f8413d82ea024c04a8401264a05d4020813d28f238ea0eec1dd1eee1e04739915d02ea37bc523909883bf09f48cc41dd80820f2c0248175016e291c10841cd84da3ddc3c08e731cf601041e580491eb637da0e0c0cb036b00b41f34041808205d2080c02d1a5503ae2098e4281cf151c23640b99c7a045c6e44041808211a2038cffb209e115471f404180e2010421180e71c8600b40008e448083010407380251b9a00046e7407188d60104073840100e2151c2b5856f0aca02e420b80eb1c6a37d471e81532486361425e87810b7610bc72440eb805a03ac0a98e371bde38e471886110a7503ae01685dd0802448407586b524760b746958d071a4a34b42ec88a6817300846e88dcd1b8e372436e8ecc8083039c20080710796001cb1d81b50ad602e4020939921fa35e2020c04100e102e6200963b0796001c05c8101083a35ac7248f711bed04061e580071c8902e60da84012c761154080827501721004b1d841d1ad2355c7d69525097656d20dac4012c7642641e580071c6e115408082751ac503aeb47837f0bcd039e07580e70337009469540e781d6100420b84230336341c64c807100b634ac30f8d87083221f4073419b80e2066c683844f0362312c3bc8e73036a2cfc6b541b58c3e1d3a0d8c20f19b9066e6f98d671c8a187c55a874e81d703ac20b842300e2349c83c879110024f74683410180423f1c42d878f0f061fcc3ac923c81d7100404981010bba03ac04a8cf881d704042ee807119f242647ad8d630ad6066c075410180e206c40da8dcb0202353a0dad3991eb6359a0d8c071006e024c64c8d8703624e6404a41b19b92374413e86192b7901c6038817514ce06842128cf8834311a40ba4191ab9a4e44086862b035e09d40c88887279248ec444838712162454489836d12110646a1f95cd272204340c890e51b9251d46e8419184ea11b40498ee303423744723942b26e206420d0c73f12223cd4a9741919286257c2f2895c821b4f6c01240979a9e507c6b2407180e2025c08b8ac300e2064422a810d19322afc0d0840108da1e342a381b515790686038810d19322afc6c38d93158e09ac55e4097812e01c453b419b82a213f204bcf5b032101c60c88071012d02e672182231acd025e7ad8cdc80e306440ba80b90442066c200841f00e2499c04b963b19320f2c0038d232832068411e856f077a531c0f38edc83430f2c0039419129a08f43f8968d0ffa4e2c0d0419b8172088422a83cb000e5734771819b193250fc236878d045a151c0d88e3b1c6606d625e81530fc24a320d8c3cb000e25042f094850e5606842029721271506861e580b7094637e46f78df10912282a0cdc1171a5102e60ba80b900f657341e5800708da51e40ee8edb057617a469340b9880258ec04b80b919e233aa05cc2452bfd025eb1d80b70172025a0c8c3cb000e34aa0c7cfed0331062e0c995c5214605641d881ed03bd05ee7ec881082d30d343d3416188a212f4864415f873e0e5c37240f981f2348a0a4d349027f00b469440f99a4a31bc4f48a66811318ac194912f1c71021e07c8c7e805b022403f862b005a285c12f802502ea021cb2c822911b603c604d8cdc810f0224016862b02ea009419a8d071ee23372016c02502ea04fc0af8089010e500c64c8d87005a006c691842b1a59021e044862b278605d409f815f2c0a1e243c08f6d1ce6021c0a4801b0c26348c7868f9508561b6467583391a59021e3098a53010e03c20afc025011218ac9e181751b26058401b8fab0f0239cc0af8149264a105c6834149806e05220afc15f061e4c920b0c13f14cd057e739814998de4434692413f804a044e9ed8174805b2af45508abf158e113c25e802c81f3358ca568d64810f184c1248abd010e4e9c36e8f8e81e32af455f93a7201a1e02054ca4502be2a82044c025011202ec58c408982ea2c64012802f0c5602a407880f9022600dc0128c6f1a46337457f8aa71a4a34b43dc808882272af45298a7706e62a9c0438abe81f351e435c803a81e300949ed939f08d210047728ef908d608f412981430a8e33ac533803718de348c60683790ef643ca054c0250c5609c4a474089804a2a9c043808907be4c442c782eb1c8d022620082a7004a105c2008df3044e391a043c025158e4c4420082270d3d0216309920480af187c470402599f2001e0248007051203c2003c007004a02241f3804901e2514c0ac8057010a008c04380a90826))) (q (ReplayFast.packedGroup 6 0x40cc0044085a73e0182034c003005a1774030817509b200ac64d939f018500ae05d8060800705d40018085005637d40348e488057021400185dd00c205d40158087197a103c64d408780c205d426c80931dea021c03ad40300e9021e07d8df68057021400185dd00c205d4049802500e237dc65e838501da2b140158d6a810b000c694819b07ca1774637806102ea024c69580759dea046c30f83e91b0e07543204003800634a403a85bb0fd2101467c40758b760f946378061210e00bc32585dd09b2024c77a8111052a337413a89da8007192c2ee806102ea1364042807500063bd407d8d068007326c00180c280eb192c0308175010e33e408780971936294c03a82fa812f043c0308175012b299c1c28d06810f31bc32585dd00c205d404982ef19b9021632585dd00c205d426c8df519760e1477a8ac30186128c2ff8dcd021e35a41748d87025651743868e4b06522822015c06120121224015407b8b7612f430886e32a8a549441987ff10da13bc28c83f0809b01347778ebe80c3000458c40558dc6091c042404b897a1844025404d8b2e544a025d14d24b500fe20383d2806f09b411f8397254900ae77a8c16804310146458007839e1ffa000c1750002001c0158c990042012c83c878f0f06479463740018002348a010c00714cd00060008007004200dc1d78a44806f00fc3c8877d003600dc003802b0002008464c93250802018402680a717f10136945819e807f41e40254001800e00ac000803f009a06646b4855d00aa37340c7963a80ab01340038001005606642ae80210dbe316a020c6c91a1900fe0258455000e008413a8041049e225c5228041009621a42c78001200a012c22a8275049e225c14e8007152a00fc8844041800e2b0c0cc804100aa012c00095431eb6373202ac02118b501060258241233e390a000c007000200ac010804d23aa316a01fc04b000e00fc53b4001800e012c0ee804b0082000471a40418096010402591c523c90136000804b800e00ac01081c11a5600b40128c9900962b0c65d8059006e006c1b88e35280605348f28df50f02113c739910b1f8e060c13384d3290e58dc1b78ea519620c5c2c386628097001c01591071a55001e00381c1021a34aa003c17527b633e40108c0d000e012c11080930bba025420094e900f6192c014811515160ada025c3331a0e010c13e8e7b0f222004a2b8d26800f012c1e58007009a032c7ad807c809b337404b80870096008c1e5800704824d0c7b0826d0f121e046fb87711ce601346d48217197a466402a8e3f046e12c4257860f20dd025e7ad804a810f012c1e58007004231747ad8c1c80af02d4855911e80ab07ac6b8404b80aa0704025805500e2015c15a8d2a80af01c4010805700b101c60128dce80c732ec0168cbc80af571c24b81012856571c34b8e49223238f202ac04b004201545008d6500fa353c60e8c7f1fea358cb20831b1ad10156025802100c6025c02a807115da21a4104858f285630bc6d4811900ae01ea038cdcd283e38f202bc425085237346d782311b95015601080551b9230bc2b293911b5257242008daf113a372a025c0210a2a05d402b8d4f183a1094a1595c71fea163c23f8d63010e12f406081191bfe355c9f280ad00f6012c0fe810d1ad601c46b490e52822359a038c10d1ad6008460e954510be424c0898d6d19d615bc1d5811e80af05d49ed805680b331740168c5a80af00945304055884a0642024c43f030d00ae53380492bd200aa024d3c300560154024864b00ae33e401880b32c6a474c2d381710aaa05dc04083df092e100402c823d292605b470d85711032485202cc4551f56225c3c087fd27f619349bb405780ae015467c4057805605d4692801b006e1154325802100ae100420b8d272dc2341c9ee8e9b01ca20140c4877f0f2e1e7a02bc02b00923de407c803107be168c7bc817503a6192c1dc853d030601c43c78d231a0e12f48c140559a4a015401585eb1a4501561e5802b0042024c02a8c571402359402b80b9293258ec6f884012c65015e02a802b140235940b8802118ae11546c98cb7094e36640a5956120ad01560158a0100aa0624ab08021030a049202ac0490056192c038878f0676015c6758059067608f44db845520ae050c04981cd293258ec20080011bea0154b5040598fe608f422a80590ad602647a58093022e049c16880ea813315ac7d1847f2986163c1ea405980fa045c4db819880af28a4015cd2b004a06d4015813f0c3e024c02b864100b211aa024c021181900ae016802b0292042a015d34901f100860248a670042026467c80370056572c84e40218042075ea298174827b34a469696091a4502a6b2c8d26813305d4a01802080d3500c012404982ea50fc0104041800232ea010c02100570104637402182ea010405b813d009201a43258021013202a401a80430d3e37c45508189285600ac0f1898d00ee3ebc6f98f0111a623542f288d881532ba46928021804205d40eb92fd02ea012401093e90aba131c05b9325080202a20eec001158500860ba8049004202642348425157902660348455006e077489c809883bb09f4034402180d207740ba8049004200dc9ed8aa0804300848f187811ce601a422a8fa083bb00840ee41138c22094474e4069809201a4089817500824f6c07c41138092) (q (ReplayFast.packedGroup 6 0x4bbc62e91b919a9049e093812d9fde0002093c00109a6069c008804f0282022472e8e5301d10496609800082430394637411f99723fac65d411b883e299a08cc1530585044e209801b23c60534a574111a1061b2c051410f821e064c0ac821f2b81043e537899503264ec2086c66b187d042eabc846b28060aac2348c530516400c052800b188e4fdc95083e282070aac37d825523fe0ecc80094f30c4608ac183902c82031c541cd89f3055e275207fc31f0992471c04a40fba9ea11a207cc6c90f7503b62b486f9010d03ae30f8a9281d312340d2838301490106020940c81ab0354239908c81cb32640ba40d18f0a1fd43c0801b089a570c81b40c7956a338a061c01f080e52cc1f78c4b067e0f441e981f7090d03062358174816319d4058938e816702cc600814b15f502ce0a38151161902b675d8cbe813b48f45598ab6813710fc4ca8193002202940a083831dcd026621f865b0012151204bd2011d0a3aa204ac56707c5024e21f8193014a1d2c23481cb07ae29bc32193d70c810246172804f0c2d02260d594de810f41ec11e8e7929d61e1421f87f501d21902042c16b091902060d387a727961b54052407b89a6069c42640618e5a06ac0304079a74e3ad410a4037a0820fb4754402f897a5512016c05b024500860ba802f0002421c034831927e6022c0108ee50452500c03c92f7056226b43ce802d05fa01ec091846b0c8215d430f80370222029409784592ca2177c6b3809b18b232e44c28ac080f718f428381cb088101e6772863b11c100de0008c53005e022c84380772cf60284a8f80110562050421f803680ef027c30b812d03fe005a010c02f00023efc7f982b5084a008203ac38b10f901c631184d70881013630f8eaf051a0b2ca06804c80d3245c6754063a4261ccc030c38b0149016661a8c39114e30b2026d2a10c81012e4d68000808b1b245934043907a52e201dc1f92ac900b626981a702ce3f9c220400180022e8a010c04700de0e246528076803b007401040038006358c00081b8804f500c029908311360aac20e92e701fe12d4a418e5d0cde1aac2d940258a222c6a001cabd004e00940008ba5010200b46938047053a192c7f99083052608140689375000500b6315829d0c9605d4214941b190e37ea013cabd004a00ec6998175005a011c14e864b1fe6420c149820526ea009c47f8d270b763422013c29d0c96011c84180d11f7e01142208043290a18fc235846912c2009c297832d04b61ccc4a4831912c6493c09b86810aea24a439a83108087192c14e8ff3008e420c14982052836010a022cff3008e420c1498205283618ec021c95d11da5a044ad403b82ea51e455e4027906a011c0138fbf1fe6506c84181d100e60a4c9cf80d2805b00045ef402b8d561832012cabd047a418c16740039bde040c6e34001800600b400040039a52000c9a480008007000c6914001800600040498d23012234aa010c109018d000e0108d2b00c2009400181af0126027409f4025805600b469480610056009426c861f088200de0e587ce805734ac010c02b19ba008400181af00c213649cf9273210e048c2518c0d14ce33e408494d1116d00860158d2908aa192c00181af00c205d466e903319d61b8c01b943f27b607d46838cf90042349a01bc17500c24e7c6068003035e136453381231a72029c69288bf1fc61c32015c06102ea00ac01b8cf9005e00ecacf941d1a4e0484675403ba05e1e3c7a6800308aa05d426c8d2906e6090c0228d271a4a1ee409e4037806e299c14e8f9300c100de001817500c2299c013941d273e0bec683803719d500ae32582750796024c14e829500c213649cf84a329a22432004c4d12be1001e62c81091581000e6378003000e34a40308f550c96024c0ad90eb052a018477a827d19d630340aa88c4800701840ba80070006024c0048e431c8a01d4012400982ea34acb2c8024800f04040308c6f000e00ac01d80092b025862004cc6f000e0024015803b08aa000c030817509b22a146cd90632bb208f404495148077184422a918d205d00ae004800700c231bc25e802b205e1e3c3ca8f4d1f0a21d404382d88013001c637936310be39cc8178008805755cc0cb8abe801355d403040078c221154030817518de3bd4001800919d61b8c6938c0d02aa326469284bd009610f467c847f000d00261748cdc800f108ca31400382ea018426c80030c5600b4004844f008600ac0318007192600ec25e8331196d00ee00180090056113c021862b00c6001c64985dd00c205d426c917714a64e7c01d402b8086113c0308175009a01a402c8401081a4e440158a951b9220d40a1817300f635f2034c061017601c202cc05900c2010c80587ff1e9a01a43718ceb05d23e1c0e140698c221774a898633047a3b944904059aae60182026c0610086113c1f28405000e55cc31580611dea016424484d90796128c2cb85dd086204ac4fa4007880a001ca2b4009800600b4030806900123bd40268df7187a36bc308859700f240c4371823d010a3622026c06102ea0e1402681c2810f08f4675808582e6023a026c17500c23bd431584d905d233ac6c3870d012a1364251862b0bba04ac49086e3141233e4315804d09120162004c069000618ac2ee806102ea13640318c9b192618442cb808517f24c6c03c8a5309d2) (ReplayFast.packedGroup 6 0x500c05893af000d02c60008093011202f402b8095280644f42358193001e15d4037819f02460aac14b831f111e09c440c8a6712da2c940588b1516622d2c5a880ff02025502058cb6713c22daa003ca67000e4a04b728b15074e453c87f400794ce1e043c387fd0f5a07140848315000e4f7461e4095800201bc049819308d602240078575033e02f402b82ab052e0c7c447827108d255e4a7a804987fe3d9c000806f02f206b2007c0010126064c04480bd00ae11a42358547052e18ac155806f18a6003c21894f52456025422084bb026214e487583ff066e190c320823d055a1b643ab80b1009202fc675814b099e2dc205fc14f19d501264618048816300040378a6718e22c2408b8cea812b0004234806f017a015c007843107ca53d462980e90126064c0d18089080211ac2a38297055610fc310888f07fe3d9c25a8ef1224a19bc0a185b1012a4e7c034825705a6192436c80b1196e2fe40a98a91192502c6000806f0246299c058821302120c546828c56816b316471d91611b9502c6b878212812b000423494f50556060405880d719d6018e22c863d109101267198b671972054471d88711b95003e0008c530126064c05e805708d20a5c15594030bb2003c1eb8063012a074c24b80490262447a024c001017a024c0c98c53001e015c14b82ab2806176423483d700c602541ec802108d618ac03780490c821d5c05a85df24d6222c06e40b599d600040378a67053a05245b3409580420604892843f0395018e0008c530126068c0448297017a0aac00a80af016a465425283c91de20b9c353806305e1003e0498089280644f4150800f001a0252007c0010126022405e8057280644f41508297055617640108c53032611ac05f901b07c60604005800f224a028c8ca843f09ae47f43208063055e1d5c17840bf8542159a049c001011202f402b846908d60a5c155806f113602842ec80110016004c8ab80bf01d204e40a084310126361c42a81d302060cb40754103828210fc2c695d0812700042668575012603ae7f283e2817f02fc000889b017a015c03783692af102fe00080bd00ae033c12a846b017e1914311809b0ae902fe00080bd00ae0284067846b00de095400882ab01d60af493580be81d70d1428f40cf80020a5c0378102817f480c2ba40bd80020a1c0d280a480af0004a299659017a02840d18995011211ac2a38297055601bc53382e71cba3c5407480bf00ae15d477886ab19d6502c11e80eb0b0a24640aa830b019e061c25d84d700c604643b04155858e035c0c38049065612ec2cf864102331b6408c8b6516d62d8c584814f1a090466691811782ae0462075c1231d59015e18f83af0c42188c075803303e6005c05a80571e661aa205fc001017a02840d182ab05ce397478a8995011211ac3ce8257031a15d205ec001009e004423582ab05ce397478a80bf01d202f46c38193076e050409c843f09aa135c0ec8f330c823c7c3858689061502f6000804f05560b9c72e8f1501d2004423580bf011215d477882bb013e050421f84d709aa3ccc32086d90272050c25d940b047a151c0378a67017a045c08cc01b29d9045e00080bd009e514c14b82ab00de299c1738e5d1e2a33ac05f8cb51c6e37bc0bd852a817f000478a80e900220224a2984b908d60aac18f84cd23b603ac0a08503013e0a8415d85912acd02f60059157163102e6000806f02aa02e47218cbb2cb226b44ca81932c36062c6e692db16d20044005804f014a316ca0c82872da202f205cc00102aa02fc4d6819301723fdc7228b6b2cb2045c6e740bf82aa022465c8cb72cb2324c08c888316124e7c81980bf17f10466000965900de100410c846d004e15d205cc001011201bc53389ad2c3602e4b2c8b671be638ec00d818b089a12f408c8c5881730004b0d89ad0c22022403780b9167a07845b2818b226647a457940b98002586c0448117017236bc9fd824903161e0480e8c2e82ab000465a8e351c6626b4b2c8b63022e371a0a9c0011bde586c65a414982ea105c2118d67029205460008e45052e390a0a4c01b080205d42118d671be600f40a48cb901ca38ec3da8d931c650526122801b25ba31640448e3b0f6a0c9471941479e121da209fc5a7045104de05388b2824f000414582ba824b3f7400040818102000206ac00100de22aa04cc00109a611040d394690a8a02642b18387114902164b8898b0376260a03dc00102ea04dc09280d5051e02148ac807b220e022426981a701ca110404c8867257a0504246963702ce048c45d8a6702120b34b7780ad024e25b206ac001026e0a3c26981a7027e219c0a080d526ba0c5c339813d835212da06ac001034e134c09e813f10ce050495e807f02ea0214883808901ca06041a680d5120104fe000813709a6069c09f413d800204dc26981a7027a04fe34e8544827b00040728867257a04f40b38b08827b000409b81a709a60504147848c826f3c9400041278d6e315206accbb04921dd2042c00109a6069c2ae93a1244651a45c7869d0c4a3e9404280d4811305d40938001025a03ec00081a7014a0a2c096804f0016134c0088089017a020495e814100a600d40378a6701ca11041598fe3091a196c396816306a20d0c1a484ab096e3cfc091866f07ba1ab4200830b13de08240568b25003601943bc87fd1a26)))) (q (q (ReplayFast.packedGroup 6 0x26542ba407180f601c4338862703ca11041e482cb0da200c4b6287192806175a038c07b00e2311c2ba4071800201c403d856b24665964a01959110fa026cb1e407180f640142ba806f800e043c000406b800e000403d8eaf0c3e13d40e5810f0ae90196003825e80ab001c2fc4043872e016c2ee820f000e2202020cca3196d009e39986cf01ed003e00d8042800f05d40038d29001e314c6918065004e02240208b19206633ac692844b097a3a3c627404180ca009c044814d1a4a00040378a670036112c25e82c2804f00040078c530112004c00380bd0556010405c80552cb2009c6f78df11b5e3bc41738e5d0d56049c5c08df7080206744418c3d273e2d1a013c00100a64ee420e802680ab00046298df31c66500c9c380271b96100444180b5273e2d9a020c065001e314c0448013000e01c40358055008237bc25e8df08083000400380130112003c032807100d6015421b861118a601bc5338053280648ac020826707fe34942db84bd0ca250546e3407180024e1c683406b98a601ac6fb8401004d0156325805480d738dc71f8df72806373c03591610885015600080891a4a01540298d0680ab000405182670c22003c629845100aa37bc020957f07fd015600084510c2201940378a6700e240cc02a8cea80e3000405182670142060c22887d710821f542db84ab0f020ffc8f28b4680cb003c6c38c6e809f26444ba85e3131d0106009800f000e022401384b507e619bc33a80410625009e00082ab25ce3fc425a802717ad003e0008089001e0a2c0528193009e004c00380bd05560b9ca6793e100ca0124131406580020a2c00982ab017a0b9c9f094cf000e09c4131404f80024e1c037810b00ad0106000805314460ffa007c0bd01121cc4003800f0bba5964020804f0002022400980bd00de11ac18080650aea26540c981d90022029409c8e5d00020aac15e93d72c5e27ba032c00100de004c2358301011202f43a581231ed604a489482bb057a0c249eb84348083019400785dd0112001c02080b9035e594c2ba895280830004032800f0082596405e80890e62001c0378a670e9609c4a2980711c7a32ec7248b691bea373438a92f91182316c0b288d1029606f46ce83ad127101c6234840100d651d45b288831b9101ae5b588831b9d019600796590bba0224003804f9c8237447258e4d08a21844027827108d252f45b6404f80020224003806f14ce02e40248e3916da12f486391e4809300044d680568083000405e801305560b9a009c001009e068c050400f800201bc007889b01420044005846b0082004c38895790a060f8a009c0010082003c05280a108d6004c00580110556226c2ec80bd01121cc4003857501f60f8ca008065087e135c2c68b27009204e4537815d03b607642f7869b20ea0c2c15682328093000400780a108d6010400580bd01120aac44d85d90aea03ec1f180070022029403284d7164e50040d7804f00de04cc4e783b124064d341b582ad0bbe0122032c14105663b9a020c001000e003c050801100823b4c23580bd01121cc4220831f09ae15d44d68065027229bc0ae81db219a098c12540658002022400780a108d6001c0088041063e15d44d681af113601bc2208ed30556176405e8133139e0ec4901806b0cda062c0ca926b00c901ae0008007001e02840088041011211ac18f857503160004044800f014211ac003801100820c7c2ba8441017a273c1d89203026626b40d784d51da6004c00582ab1136176403580f900cb10d459280492bba264a024c0070171010621f858328760502007c0010082003c0c981a30112001c155806f00ae0c7c19291292246012436691cb09690106000800f0326068c003806f02460104032831f08d2024c18f800700e2043435640938002002ca7a924d07c501c60008271000e028c09282ad055e098c185835d284101960448056808300040378193034602241559111013e010402bc57508d5010600082ab017a02243988007063e09c4235888f024a04343568041075a1cfc000806f0246299c0568b25278622ba020c001063e0434356924d01d20104169823305fe2852007c0010326022423585750a06015c00891db01d2000403782ab0112064c0d18f05001e11ac2ba850300ae027c01a846907b2022c1eb90050a021004a0080bd0e62299c17383ad057227bc15d823d015a0824592801b2136019202bc00100de0aac044819303463c14007846b0aea0c7c23483d9000e015c09a858b002d015e00081a3017a001c03782ab0112064c782800f08d615d409280a30a0611a41ec83d7200a1404a0185d928021cc402b800101160aac03884352b260abc47983272c1d01c6000806f14ce368405980ad01a9015ea0083ad13de0d9c17c85df1c8d003e00080490aea26f423685d5001e10c2024c001063e55e444794da800f000405e82ab00de0a5c235846900ae0224049819300e2001c0678575063e5314a268621111e0afc1eb9579001f53d41ff40078002025414b80bd00ae02240498193001e0aac2358575063e223c003819f04e2326c00080530002500c04480bd00ae0a5c024409580020a5c05e80570112024c0c9800f055611ac2ba831f111e001c63d881918f231cc4538cb8800f000423580890126064c0078575033e09c40c180bd00ae151c14b806f012a) (q (ReplayFast.packedGroup 6 0x5174475414f894604ac43189231371052e01688ac827f04f405d808d2b0204fc0494149ab02059c0454147800e33e20a0c093072e22ca09fcab50136236a09ec093048634a209dc047023a022209cc241163103f62fa809a81b7004c06d82e68077157400380e501fa1be401d814682530b7416d80ce80b7011c051403380b600ca05ac05b0169026e02d809a80e701cc5334115822a299a08ec11d14cd00a60148a66808f011c5334083829a020a026c04d050102060948180809302040244079829a01e204ec09d0125048e204809282270a6c049410590c2024a004c0091031035655b8092806300c40ba40cd94a2024a039c04700e5032ea3c8a66814b014c1ff40958196001c6e7406185fe02fa004c00900c1024629685350d3a0292041d1e50f0e3acc3c08113019a4fea03ec43f216a434a021c04301a9019e00381748087001c03e403182fa1bf41174021887e16f4235940d0c8100667578134801b233c17688c6800f024c006800716310036b2c93db14ce2ad404d8091035e00341e580211dca3be4a0185ad08d20f5c04a88e511ce006418c8ef306b6048c46f88ad0cf61f3424840199dca008405d4007acb2001c9ed8018800f024cb2c8d27027200340188083000e1a5c2498d290b464312003c0310272019ca2693db001a001c04881af0246299c07e80c7020a010c61140fd8ad203f2082c1af022e031c4b940fd899a46da033c031010634a2018c0fd02723de420093db14ce006c0068031020a019c3bd8783264634a424d85a30b562f6485a90c4806304e4018849b1d9103f609c800d2ab603f422085830276126cb2c85ad226e170c25940fd898e03f209dc49b2ab6003485685c3026504e669193db14ce024409d800d0272001c0d7813d014e048c4ba413d801a168c04893db14ce552c208847f0406003c692413bacb2349c04893db14ce006c683833f0ef61e0c8f18d22827334a49ed8a67001a163c7fc87891eda3a2a041c13927b6299c12793fd010630f209cd3db14ce3fe43c2877d049e024400d96590212017c01e8d270106341a003c007027d0006583800080ef001c03b800081d303a4000406180c2000201dc007007504d60038617000101360268000826712e4000412982d20002093c51d0001049600395648233001c60a4117800e290a088c6650001043e0038ca4821b0b54000410b932a0002081c0071ad90406a34800081ff001c59040fb9fe2000207cd083000103de003951e81eb167400040f1a5ce0002077d4f5000103ae003835481b70a3400040d7926a0002028c051000101f6003807c81ab001c6a740cf800e0a4a063c007078902fe00383c6817b001c12d40bb800e097205cc00704c902d60038224808f011c00040a5814a0002050c0a10001028e05180008163069c000405380a60002054c00719bd024663780bb0121027e00381b0812311a4003842327b6299c048882727b6108c04d88ec812b000409e84b8812302a40488409000e02441f2801b18fe02546b581b11d35025600380e5001a163c6c380f5078235a2041c001082e4b9c00d800d0b1e020c3c48ecf1eda099c3188f0f0c1e14e42204091a806341a027c007196a2c2465e8cb702c231fa006d6591a4e001c23580b10ade027ca158229001a500c04a804f05620004003846b016215bca158229001a500c04a85df0fa6027c027803120363b6450e82db01660b743ab875d2b4e001c0978163182a096c0488364816702bc06e404f800e299c09182cd009d02c60008007013e50ac114800d280602545338d270bbe500476d957b07c6013c00589950599027ea15829b14cd02560008aa50bb201440514093800e3372048c00713910226088800080eb0004003809080e3000402881fb014501ae00382dd05c20f1a02ac9552ca631ba022c001071a01d4052400d88d6001c00680211256001ca15800d00423b9412e8a671de6048c015c13b1175006600380f0801b01ec0069005003215d404b800d00e2058c003808880330004003800d00621c64038901b01b6127c802807b02de076c9198d87091a21f4abd806b032a0984119400d8002001c038807b285600340ed92331b0e0744b2c887d0142002c1f1940100d601144f78d6d01de299a006c00700e250ac006850309f20f6c757825f0846027a006c007000250ac0918071028601ec2ba818106320fd404985dd08461c6412683db04be0034005801927ca13ec02a860d0c1200acb2887570d46172ca4087a080ab001c23f85750e6a048c533820905f201540038a1704be02545b48b0916c62d945a3896d089612f430980b1101102569408785012a02c66f1877d12ee25ec02f912d05d90256637970f0212267462b4093800e50ac114807103020fd403d942b012602541a6809f942e048c4bc800714ce03bc1664095800e0604b2887d30aea1d5cb3e409380020254ac8809307be105c14685d71429024e1ec8092812b000403883e30016028c05081310882086c693405580aa0c1c3aa89070449024e94c8d2680e301c4a1596590136025c0498094812f001c04b409b800e08a204ac00714ce097c50b80c711b5024e003862b142e37ea044c26113922402038c001000e01eca15807107b64ca41f18423001608a4146908310fa02240498625063d024eb1e85d717524f3c50a40898002) (ReplayFast.packedGroup 6 0x4f403289008057011c07c8135021e00ac03940238012014c081839700a2002402c8e4100460156023812c8047002402a80530206015c93b87851bc61df40a6802307260e5c1ce8c0d09120424030801d054a45fa030c009020649dc3c28de30efa053401184891e76042400e80c9000a02ac342805f0582082c744405980aa014c02b899b0012306202bc009000234da02ac00900a900e601c8dd080ab001c6e84053809a31ba028c00b16310116a4d87810ffa192c2ee945319365b4c225954f2d0d003e8f287850fea003c00d8481010600fa005c0690095002639a8175001204f4005823d244a0114049805302ea002c39a805107d5014e086806b00c2033c14f40498482024a005c00b001204e4049400b8002002409e86c9009a08f439a808d011e01a4005804906be0c6405190a1064501160008044809b0004026400980020024026c175008b00e40a34009800224040ba873500a6011402c804d00120154364870b0d121cfa02ac175009a1cd400483ea809b00040ba873500ad011648080bd00a62404022812100a62ac40494045809a011400087350aea05d4003874700c61a2445090b706c20d3c07087db0941011639a8044809b015439a806d009a0112036c0550e6a035c022405580021cd402a836100da035c2ba406d800205d4003873500da03fc431839f0e8e232449888a1037e22ca036c00102ea001c251894b125e1d044a3405580021cd402a857500c7018c49c89370e7224c2031c06312ce1d144ac40638e761d044ab4055809a035a029c90102ea1cd4063806f06ae0c0c028805300021cd42ba805480b3096402540538e6a240407580d680a30114004c009012211aa026c00101ca0202024c359018d010634387c88077171c07d403180ce33e2015c1ff1232034a000c00100960194000813d1201009e079964c8043014c0ba4011805201ca000c01100020c6402440118342008401880930e6a05d4000870519460114008861f24021714a60865d01fa2ad43d94011804200ec0ba803101261cd46c980010e0a009c09a801100560184092813f053d00ae03a8735194601146c989ef023e42dc09480f706ce59340be802a807705d439a8ca3008a364c000870505ba01ac4f7902b2899009e0ba8ca30e6a364c0008705004d00c639a81751b26000438280cb00b6328c234811b017e01340358124804f018c03580be804305d400087050042010c081856900a21192010c175000e00041208021004e00c465184690802046c0268ddf146a4aba018c021004e09040ba800700623744000870510f6163c9008d46806300840138e4d0b8a349a010c021010d009e62981748043192c1208175000e00043828021004e00ec2b48465080203b4020803125a605f42058495093a423c33885810b3e01b40528a1c808305d40038c06807700841d78c5e804f192c0ba80070002011c065805b01f2328c2348c53001201d409496c71c82100408d944d075e502402c4021800205140b588cc800305d40108007004e1574911892d04064c942e180e9081600040778099024e044401d94ee804f01040138117035e031c4994063800e03bc2668018804f018c0108569015a1d7c1c08027017a4892056c021015a018c0038100814b0b7c25a80a52db5040608c80bd0d16071a056c00100c6008423485fd0231018e02081af00423bb46518c53018e045c03180cb005a04da031c06908d2001c0d780ef017e022c056802d028101060ba80631b260102074c0070aba170c2058f090201018e010810b00c65ad4220406382ea042c06085690b8a000485b8d93018e00840a481290d62169408c806901d2018a0a4c1750216024c06085690002364c063811f88d2180c151410b810e05d46c980c10ad2031c28a8021017f001c234804501de27bc05194c102521ad2043c0c102ea15a46c98cbe80a31004043402182ea11ac27b8441215a18f406086430dfe141407493f4800306840ba8c53083a0084235855d0266000437f84f70a025034856863d0c0e01c400c8011150d00062e2855d1b26031c00089ef1b4203a41904021804205d420e85c51cca176c02880a2804318840ba80210881022e05180a12b02022c03b81311d5d01be08680be80c3043403040539b2600e603780392b4901260348b188073001c2518049035e03946948d231a4a303425e94d10a96042c02380530072291c613806880a7011c2ee80ef0826027c04d89b4809318ac0248d230126008c0858053008e3fe43c287f51a0e40dc03794d08093012458c40398126048458c8d87008a291c08f8d2728a611a40998d93003e258c4a7814905c651ec4af85fb0be623b4754920112b608f421d8e7912521e141ba820d0efa00e441441499c6e007c1209343255e43643c0868308de38fc6fb821d27f5047e5238d87008a18ac00f8d2728a604cc4b1894f04824d0c30c826f255e43643c4868308de1dc411c82370d8a07bc405404b82ea0126025811f019605240a780491dda00b405388ba829f051c0a4811f08d210040658c531a46052e3cd92348293012c637413f86825a52095d45318d5047e0a4811f2b02022c0bf813e823f0524776804b1a52001c049812b005a052c08f8c928297026c0498ab5115a23ac7a08a2c8293012c003939f025604fc0a48093156a026c0a5814f145a))) (q (ReplayFast.packedGroup 5 0x43649578cb71a4e1a0c022804e800f0004691400382ea000c00e80170096000c00e8029008e246400a8003003a00a400680190022008c0008003003a005400c801100b607fc006801f002e011c05080f90052001c09780130f8a038c05c8ee10a3608ea012c015004702cc83390dc803300a401140178002011c050802900b6001c057801703fe006409880df0047045409d401f801a33aa00ec00d00a6024c1cb801f003a026c104800728a6008c025813d163235f42908d8880470004038820900d211a458c84010c02006c7548135006a3e7c3bd87832d3d0076029800d01260e5c00e401f80a600340498397003e240400ec0bb00d202f2006c01d0226002400e8319000a000c05b85dd001a008c37d8027123e0bb44af86a50049009e00e800d003e24040018053035e0b141ad88cd036606f446b802711750096a2980051fc604cc1c7846900a6024c1518003035e1aac17185fd00ea1904b26807d117606f40db88cd11ae036403b400d80121774029801d0632001400180b700e202d435582c5060a009417688b1037a058c0064025803a01c405a83050006014c45e81bd02c6233a011c0031de6014200fc093054a23b200ec00300a606bc00e8163003d007602d82c50039007e000801f000600a402d800700a606bc99f811d003b00a400e401f800600a416480af02c6004c09d80dc803b011c07c80db0055002e03c862d27f500160048d2c800700040018023000e014c0d7838f094600b400e8563014e00140588084800b000402981470016007458c8003181a4be40118563000a001c1c780ff09120e5c6cb8def083a00ec07880fb095e12c42e68d1a803b002c58c814700a60074606899b1a4900760a380050016014c0018001000e315497c8def0066107401d80f4800b002c58c801f000a00040038dc6800b0004001801b1a4e027c029801f00860e4c1cb839d000e06bc005848f23c61e143be8de3145a30bc02f800525e20314020801c803f349c00580530006007c20980250f362baa012c0011635007e02980030126007c01281bd25760352012c0a70139002e0298093072e002a001c0470006022c02540038002015402380a10306008c003805300a218ac234846b0802046c2a3803700ae21e407f8397004a018487a858f29a2000c71b92010df6365a030c0010012014c07f839300b24e9c3c0883f1b9230bc6d784bd00f24fec241848b08961aec294815f0c2a226202cc0011b8d00960008053035e21e40a6802480af000400384a3129100de000800709462524000823d00a211a408d80cb00aa011c0038053035e03fc15288ed0b5e01c401b813480a3) (q (ReplayFast.packedGroup 4 0x1ec00a40178046005c004862b00962c642bd8006803f008c04980090c56012c58c8ff90f02001c090801f002e26ac00a401f8046024c0048ff90f02001c0108cb71356326a00ec01d003e008c0498009000e009c58c8ff90f0200b4203802a804f2c64011809300123fe43c08007004e00b604a8017005e0052013c0930012093c00392af21b21204013802b8046024c0048ff90f02001c6fb95631be1009e0108007004e32f40418e3e804f024c0048ff90f123db4003861101a24a4a011c09303ae0a6a00fc0090c56012a004c009000e014c58c8031029610040d0401d9fc605d2001c0030391005e0338dae802b019c6e4400f80060aa2000c0010151003603380588013001c0048d2d02ea003c006804d0092005404f8d27025605d4007800d0126526c3c287f50092005404f8d270412006c00b83d3003a1074683401d82ea000c2c784650c1a1d74499401782ea000c200805d01ce383a00ac0030126215ca4d400f80ce000c00680931b5e075c693824102090036000800900ce05d40068d87007100360048093007a006c03f8d29000e00348f287810f0a1ff43be87f5019a00c420392f3018600fc81b81070b1e1a0c0078e6d105a213c2cd857d26ee34ac04b8d2c801b019c1f281231926019c0ba800101260904103807f0242) (ReplayFast.packedGroup 3 0x6050c0028001009a000c6eb8006800b004c0048005005224640578019011200449228024800700c400580010006024c91e87891f0a003a001c04900032c640258009000a022c58c800d00020054006804300a603042a3814d000649da006c01500a603042a3800d000e0534a4d80039e42000a006c00d002a014c0608547029a000cb5187aa802b060c00a400b84ce002a00ac0090141002e002805a8013011c002c005001218ac0258b19003e005400b809300123fe43c287f50036007401f8d25012600247fc8781049e002c003401d8046341a00bc07b0039005600e801f002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38186 : (runProg 6 (evenMask 217) (s38186,get4 s38186 0) p38186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h82 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have good : Claims4 f s38186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R (R Z5784 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,Z7201,Z1818,Z1818⟩,⟨Z2689,Z7786,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3839,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1168,Z6829,Z1168,Z1168⟩,⟨Z2122,Z7429,Z2122,Z2122⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z558 91),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z6935,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,(R (R Z7529 u18 18) u82 82),Z2367,Z2367⟩,Z3202⟩,⟨⟨Z723,(R (R Z4998 u56 56) u120 120),Z723,Z723⟩,⟨(R u91 Z1586 91),Z7045,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z7692,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,(R (R Z6717 u18 18) u82 82),Z1034,Z1034⟩,⟨Z1854,Z7239,Z1854,Z1854⟩,⟨(R u101 Z2732 101),Z7806,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3881,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1203,(R (R Z6849 u44 44) u108 108),Z1203,Z1203⟩,⟨(R Z2164 u108 108),Z7458,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z612,(R (R Z4836 u8 8) u72 72),Z612,Z612⟩,⟨Z1504,(R (R Z6956 u18 18) u82 82),Z1504,Z1504⟩,⟨Z2398,(R (R Z7545 u18 18) u82 82),Z2398,Z2398⟩,Z3245⟩,⟨⟨Z760,Z5146,Z760,Z760⟩,⟨Z1629,(R (R Z7087 u18 18) u82 82),Z1629,Z1629⟩,⟨Z2570,(R (R Z7717 u44 44) u108 108),Z2570,Z2570⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3752,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1098 21),Z6753,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7260,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7826 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4750 u8 8) u72 72),Z472,Z472⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z6865 u44 44) u108 108),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u37 Z2284 37),Z7474,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4863 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1528,Z6996,Z1528,Z1528⟩,⟨(R Z2432 u103 103),(R (R Z7562 u18 18) u82 82),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3274⟩,⟨⟨Z793,(R (R Z5412 u56 56) u120 120),Z793,Z793⟩,⟨Z1654,(R (R Z7130 u44 44) u108 108),Z1654,Z1654⟩,⟨(R Z2616 u59 59),Z7744,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3546⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3811,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z6796 u18 18) u82 82),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7280,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z508,(R (R Z4788 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1387 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R (R Z7507 u18 18) u82 82),Z2336,Z2336⟩,Z3174⟩,⟨⟨(R u77 Z702 77),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1546,Z7015,Z1546,Z1546⟩,⟨Z2465,Z7665,Z2465,Z2465⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z825 u72 72),Z5596,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1762 u97 97),(R (R Z7153 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2650,(R (R Z7769 u44 44) u108 108),Z2650,Z2650⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3663,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z989,Z5805,Z989,Z989⟩,⟨Z1824,(R (R Z7206 u18 18) u82 82),Z1824,Z1824⟩,⟨(R Z2696 u120 120),Z7790,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3858,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1183,Z6834,Z1183,Z1183⟩,⟨Z2135,(R (R Z7437 u44 44) u108 108),Z2135,Z2135⟩,(R u121 Z2973 121)⟩,⟨⟨Z576,(R (R Z4814 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1430 91),(R (R Z6939 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2376 u102 102),(R (R Z7533 u18 18) u82 82),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3206⟩,⟨⟨Z733,(R (R Z5017 u56 56) u120 120),Z733,Z733⟩,⟨(R u91 Z1596 91),(R (R Z7068 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u82 82),Z6725,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1863,Z7245,Z1863,Z1863⟩,⟨(R Z2748 u85 85),Z7810,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z406,Z3891,Z406,Z406⟩,⟨(R (R Z1225 u8 8) u56 56),Z6853,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2169 u108 108),Z7462,(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z3093⟩,⟨⟨(R Z616 u108 108),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1509,Z6973,Z1509,Z1509⟩,⟨Z2406,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z2406,Z2406⟩,Z3257⟩,⟨⟨Z768,(R (R Z5187 u56 56) u120 120),Z768,Z768⟩,⟨Z1641,(R (R Z7091 u18 18) u82 82),Z1641,Z1641⟩,⟨Z2581,Z7723,Z2581,Z2581⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),Z6762,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1962 37),(R (R Z7265 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7830 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z485,(R (R Z4757 u8 8) u72 72),Z485,Z485⟩,⟨Z1352,Z6869,Z1352,Z1352⟩,⟨(R u101 Z2307 101),Z7480,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z684,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),Z684,Z684⟩,⟨Z1532,Z7003,Z1532,Z1532⟩,⟨Z2437,(R (R Z7636 u44 44) u108 108),Z2437,Z2437⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z801 u8 8),Z5441,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1658,Z7139,Z1658,Z1658⟩,⟨Z2626,(R (R Z7749 u44 44) u108 108),Z2626,Z2626⟩,Z3563⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3817,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1149 21),(R (R Z6800 u18 18) u82 82),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7401 u18 18) u82 82),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z512,(R (R Z4792 u8 8) u72 72),Z512,Z512⟩,⟨Z1394,Z6902,Z1394,Z1394⟩,⟨Z2348,(R (R Z7513 u18 18) u82 82),Z2348,Z2348⟩,Z3186⟩,⟨⟨(R u77 Z706 77),Z4910,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1550,(R (R Z7019 u44 44) u108 108),Z1550,Z1550⟩,⟨Z2475,(R (R Z7670 u44 44) u108 108),Z2475,Z2475⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z829 u72 72),(R (R Z5713 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1786 u33 33),(R (R Z7157 u44 44) u108 108),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2657,Z7773,Z2657,Z2657⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R (R Z5849 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1831,(R (R Z7210 u18 18) u82 82),Z1831,Z1831⟩,⟨(R u37 Z2703 37),(R (R Z7797 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3863,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1195 u85 85),Z6839,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2141 u44 44),Z7444,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z589 u44 44),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z6948 u18 18) u82 82),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R Z2380 u102 102),(R (R Z7537 u18 18) u82 82),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3210⟩,⟨⟨(R u77 Z751 77),(R (R Z5047 u56 56) u120 120),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1609,Z7074,Z1609,Z1609⟩,⟨Z2544,Z7703,Z2544,Z2544⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1046 21),(R (R Z6734 u18 18) u82 82),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1868 u108 108),Z7251,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7818 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4738 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,Z6857,Z1232,Z1232⟩,⟨Z2214,Z7466,Z2214,Z2214⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u77 Z648 77),(R (R Z4852 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1514,Z6983,Z1514,Z1514⟩,⟨Z2414,(R (R Z7553 u18 18) u82 82),Z2414,Z2414⟩,(R Z3262 u123 123)⟩,⟨⟨Z778,(R (R Z5348 u56 56) u120 120),Z778,Z778⟩,⟨Z1646,Z7108,Z1646,Z1646⟩,⟨(R Z2591 u82 82),Z7735,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z6785,Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z7270,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7835,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z498,(R (R Z4767 u8 8) u72 72),Z498,Z498⟩,⟨(R (R Z1357 u82 82) u89 89),Z6873,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u101 Z2316 101),Z7484,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z688,(R (R Z4884 u8 8) u72 72),Z688,Z688⟩,⟨Z1536,Z7007,Z1536,Z1536⟩,⟨Z2444,Z7646,Z2444,Z2444⟩,Z3293⟩,⟨⟨Z807,Z5462,Z807,Z807⟩,⟨(R (R Z1734 u33 33) u38 38),Z7144,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2639,(R (R Z7753 u44 44) u108 108),Z2639,Z2639⟩,Z3574⟩⟩,⟨⟨⟨Z187,Z3822,Z187,Z187⟩,⟨Z1155,(R (R Z6804 u18 18) u82 82),Z1155,Z1155⟩,⟨(R u57 Z2070 57),(R (R Z7405 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4797 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),Z6909,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),(R (R Z7519 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194⟩,⟨⟨Z710,Z4928,Z710,Z710⟩,⟨(R u27 Z1559 27),Z7023,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2482 u108 108),Z7674,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3326⟩,⟨⟨(R u65 Z872 65),(R (R Z5748 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1791 u33 33),Z7191,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2667,(R (R Z7777 u44 44) u108 108),Z2667,Z2667⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨Z1022,(R (R Z5865 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1847,(R (R Z7214 u18 18) u82 82),Z1847,Z1847⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7801 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3873,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1199,Z6844,Z1199,Z1199⟩,⟨Z2160,Z7453,Z2160,Z2160⟩,(R u121 Z2981 121)⟩,⟨⟨Z602,(R (R Z4827 u8 8) u72 72),Z602,Z602⟩,⟨Z1500,(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),Z1500,Z1500⟩,⟨Z2388,(R (R Z7541 u18 18) u82 82),Z2388,Z2388⟩,(R Z3233 u59 59)⟩,⟨⟨Z755,Z5125,Z755,Z755⟩,⟨Z1621,(R (R Z7083 u18 18) u82 82),Z1621,Z1621⟩,⟨Z2558,(R (R Z7713 u44 44) u108 108),Z2558,Z2558⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6745,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z7256,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,(R (R Z7822 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z460,(R (R Z4744 u8 8) u72 72),Z460,Z460⟩,⟨(R (R Z1251 u72 72) u120 120),Z6861,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7470 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4858 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1518,Z6992,Z1518,Z1518⟩,⟨Z2421,(R (R Z7558 u18 18) u82 82),Z2421,Z2421⟩,Z3267⟩,⟨⟨Z784,Z5384,Z784,Z784⟩,⟨Z1650,(R (R Z7121 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2597,Z7740,Z2597,Z2597⟩,Z3519⟩⟩,⟨⟨⟨Z139,Z3789,Z139,Z139⟩,⟨Z1141,Z6790,Z1141,Z1141⟩,⟨Z2016,(R (R Z7274 u44 44) u108 108),Z2016,Z2016⟩,⟨Z2845,Z7848,Z2845,Z2845⟩⟩,⟨⟨Z503,(R (R Z4781 u8 8) u72 72),Z503,Z503⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6890,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2329,(R (R Z7503 u18 18) u82 82),Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u77 Z698 77),(R (R Z4888 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1542,Z7011,Z1542,Z1542⟩,⟨Z2451,Z7655,Z2451,Z2451⟩,Z3303⟩,⟨⟨Z816,(R (R Z5555 u56 56) u120 120),Z816,Z816⟩,⟨Z1753,Z7149,Z1753,Z1753⟩,⟨(R Z2645 u123 123),Z7759,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3579⟩⟩,⟨⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R u21 Z1162 21),Z6823,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2102 121),(R (R Z7409 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4802 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),Z6915,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2359,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z2359,Z2359⟩,Z3198⟩,⟨⟨Z714,(R (R Z4962 u56 56) u120 120),Z714,Z714⟩,⟨(R u27 Z1572 27),Z7038,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2486 u108 108),Z7685,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3351⟩,⟨⟨(R u27 Z954 27),(R (R Z5770 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7195 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2682,(R (R Z7781 u44 44) u108 108),Z2682,Z2682⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),(R (R Z5785 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R (R Z7203 u18 18) u82 82),Z1819,Z1819⟩,⟨Z2693,Z7787,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3840,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1180,Z6830,Z1180,Z1180⟩,⟨Z2124,Z7430,Z2124,Z2124⟩,(R u57 Z2954 57)⟩,⟨⟨Z560,(R (R Z4810 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),Z6936,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2368,(R (R Z7530 u18 18) u82 82),Z2368,Z2368⟩,Z3203⟩,⟨⟨Z724,Z5003,Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z7693,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z6720,Z1035,Z1035⟩,⟨Z1856,(R (R Z7241 u44 44) u108 108),Z1856,Z1856⟩,⟨(R u101 Z2734 101),Z7807,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3883,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1206,Z6850,Z1206,Z1206⟩,⟨(R Z2165 u108 108),Z7459,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z613 u108 108),(R (R Z4838 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1505,(R (R Z6957 u18 18) u82 82),Z1505,Z1505⟩,⟨Z2402,(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),Z2402,Z2402⟩,Z3246⟩,⟨⟨(R u77 Z761 77),(R (R Z5153 u56 56) u120 120),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1634,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z1634,Z1634⟩,⟨Z2573,Z7719,Z2573,Z2573⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1099 21),Z6756,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1959 37),Z7262,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7827 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4752 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1330 u25 25),(R (R Z6866 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2287 37),Z7475,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z671,(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),Z671,Z671⟩,⟨Z1529,Z6999,Z1529,Z1529⟩,⟨(R Z2433 u103 103),(R (R Z7564 u18 18) u82 82),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3277⟩,⟨⟨(R Z798 u8 8),(R (R Z5413 u56 56) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1655,Z7135,Z1655,Z1655⟩,⟨(R Z2618 u59 59),Z7746,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3547⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3813,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z6797 u18 18) u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7284,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z509,(R (R Z4789 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1388 91),Z6895,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,(R (R Z7509 u18 18) u82 82),Z2341,Z2341⟩,Z3178⟩,⟨⟨(R u77 Z703 77),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1547,(R (R Z7016 u44 44) u108 108),Z1547,Z1547⟩,⟨Z2469,(R (R Z7667 u44 44) u108 108),Z2469,Z2469⟩,Z3313⟩,⟨⟨Z826,Z5606,Z826,Z826⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7154 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2651,Z7770,Z2651,Z2651⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R Z5813 u56 56) u120 120),Z995,Z995⟩,⟨Z1825,(R (R Z7207 u18 18) u82 82),Z1825,Z1825⟩,⟨(R Z2698 u120 120),Z7794,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3859,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1184,Z6835,Z1184,Z1184⟩,⟨Z2136,Z7438,Z2136,Z2136⟩,(R u121 Z2974 121)⟩,⟨⟨Z579,(R (R Z4815 u8 8) u72 72),Z579,Z579⟩,⟨Z1446,Z6940,Z1446,Z1446⟩,⟨(R Z2377 u102 102),(R (R Z7534 u18 18) u82 82),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3207⟩,⟨⟨Z742,Z5022,Z742,Z742⟩,⟨(R u91 Z1597 91),Z7071,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2532 121),Z7699,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1039 u82 82),Z6726,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1865 u108 108),Z7246,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2753,Z7811,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4733 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6854,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,Z7463,Z2170,Z2170⟩,Z3096⟩,⟨⟨(R Z617 u108 108),(R (R Z4847 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1511,Z6974,Z1511,Z1511⟩,⟨Z2407,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z2407,Z2407⟩,(R Z3258 u123 123)⟩,⟨⟨Z770,(R (R Z5189 u56 56) u120 120),Z770,Z770⟩,⟨Z1642,(R (R Z7092 u18 18) u82 82),Z1642,Z1642⟩,⟨Z2584,Z7727,Z2584,Z2584⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,(R (R Z6779 u18 18) u82 82),Z1109,Z1109⟩,⟨(R u37 Z1969 37),Z7266,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R (R Z7831 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z486,(R (R Z4762 u8 8) u72 72),Z486,Z486⟩,⟨(R (R Z1354 u82 82) u89 89),Z6870,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u101 Z2310 101),Z7481,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z685,(R (R Z4875 u8 8) u72 72),Z685,Z685⟩,⟨Z1533,Z7004,Z1533,Z1533⟩,⟨Z2438,Z7643,Z2438,Z2438⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z802 u8 8),Z5443,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1712,Z7140,Z1712,Z1712⟩,⟨Z2627,(R (R Z7750 u44 44) u108 108),Z2627,Z2627⟩,Z3564⟩⟩,⟨⟨⟨Z175,Z3818,Z175,Z175⟩,⟨(R u21 Z1150 21),(R (R Z6801 u18 18) u82 82),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7402 u18 18) u82 82),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4793 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),(R (R Z6903 u18 18) u82 82),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3187⟩,⟨⟨(R u77 Z707 77),Z4911,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1552,(R (R Z7020 u44 44) u108 108),Z1552,Z1552⟩,⟨Z2476,(R (R Z7671 u44 44) u108 108),Z2476,Z2476⟩,Z3317⟩,⟨⟨Z830,(R (R Z5734 u56 56) u120 120),Z830,Z830⟩,⟨(R Z1787 u33 33),Z7163,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2661,Z7774,Z2661,Z2661⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u18 18),(R (R Z5853 u56 56) u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1834,(R (R Z7211 u18 18) u82 82),Z1834,Z1834⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7798 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R Z1196 u85 85),Z6840,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2148,(R (R Z7446 u44 44) u108 108),Z2148,Z2148⟩,(R u121 Z2978 121)⟩,⟨⟨Z592,(R (R Z4823 u8 8) u72 72),Z592,Z592⟩,⟨(R u77 Z1476 77),(R (R Z6949 u18 18) u82 82),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2381 u102 102),(R (R Z7538 u18 18) u82 82),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3211⟩,⟨⟨(R u77 Z752 77),(R (R Z5084 u56 56) u120 120),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1614,(R (R Z7075 u44 44) u108 108),Z1614,Z1614⟩,⟨Z2547,Z7704,Z2547,Z2547⟩,Z3386⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3742,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u21 Z1055 21),Z6736,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1869 u108 108),Z7252,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7819 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R (R Z4740 u8 8) u72 72),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1238,Z6858,Z1238,Z1238⟩,⟨(R (R Z2217 u108 108) u123 123),Z7467,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u77 Z654 77),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1515,(R (R Z6985 u44 44) u108 108),Z1515,Z1515⟩,⟨Z2415,(R (R Z7554 u18 18) u82 82),Z2415,Z2415⟩,(R Z3263 u123 123)⟩,⟨⟨Z780,(R (R Z5369 u56 56) u120 120),Z780,Z780⟩,⟨Z1647,Z7110,Z1647,Z1647⟩,⟨(R Z2592 u82 82),Z7736,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,(R (R Z6786 u44 44) u108 108),Z1135,Z1135⟩,⟨(R u37 Z1973 37),Z7271,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),Z7836,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z499,(R (R Z4774 u8 8) u72 72),Z499,Z499⟩,⟨(R (R Z1358 u82 82) u89 89),Z6881,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7486,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z689,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),Z689,Z689⟩,⟨Z1539,Z7008,Z1539,Z1539⟩,⟨Z2445,Z7649,Z2445,Z2445⟩,Z3294⟩,⟨⟨Z809,Z5463,Z809,Z809⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z7145 u44 44) u108 108),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R Z2641 u123 123),Z7754,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3575⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3823,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1156,(R (R Z6805 u18 18) u82 82),Z1156,Z1156⟩,⟨(R u121 Z2093 121),(R (R Z7406 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4798 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2355 u38 38),(R (R Z7520 u18 18) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3195⟩,⟨⟨Z711,Z4941,Z711,Z711⟩,⟨(R u27 Z1560 27),Z7025,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2483 u108 108),Z7675,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3327⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z5749 u56 56) u120 120),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1799,Z7192,Z1799,Z1799⟩,⟨Z2676,(R (R Z7778 u44 44) u108 108),Z2676,Z2676⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5869 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1848,Z7228,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7802 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3875,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z6845,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2161,(R (R Z7454 u44 44) u108 108),Z2161,Z2161⟩,(R u121 Z2982 121)⟩,⟨⟨Z603,(R (R Z4828 u8 8) u72 72),Z603,Z603⟩,⟨Z1501,(R (R Z6953 u18 18) u82 82),Z1501,Z1501⟩,⟨Z2389,(R (R Z7542 u18 18) u82 82),Z2389,Z2389⟩,(R Z3234 u59 59)⟩,⟨⟨Z757,Z5136,Z757,Z757⟩,⟨Z1622,(R (R Z7084 u18 18) u82 82),Z1622,Z1622⟩,⟨(R Z2563 u18 18),(R (R Z7714 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6749,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z7257,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2786,(R (R Z7823 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z463,(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120),Z463,Z463⟩,⟨(R (R Z1252 u72 72) u120 120),Z6862,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2276,(R (R Z7471 u44 44) u108 108),Z2276,Z2276⟩,(R u57 Z3110 57)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4859 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1520,Z6993,Z1520,Z1520⟩,⟨Z2427,(R (R Z7559 u18 18) u82 82),Z2427,Z2427⟩,Z3268⟩,⟨⟨Z787,(R (R Z5399 u56 56) u120 120),Z787,Z787⟩,⟨Z1651,Z7124,Z1651,Z1651⟩,⟨Z2600,(R (R Z7741 u44 44) u108 108),Z2600,Z2600⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,⟨(R (R Z1142 u82 82) u85 85),Z6792,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7275 u44 44) u108 108),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z2847⟩,⟨⟨Z504,(R (R Z4784 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1379 91),Z6891,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,(R (R Z7504 u18 18) u82 82),Z2332,Z2332⟩,Z3166⟩,⟨⟨(R u77 Z699 77),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1543,Z7012,Z1543,Z1543⟩,⟨Z2455,(R (R Z7660 u44 44) u108 108),Z2455,Z2455⟩,Z3306⟩,⟨⟨Z819,(R (R Z5577 u56 56) u120 120),Z819,Z819⟩,⟨(R (R Z1759 u97 97) u102 102),Z7150,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2646 u123 123),Z7761,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3589⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3833,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1163 21),Z6824,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2106 121),(R (R Z7410 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4803 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),Z6916,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,(R (R Z7525 u18 18) u82 82),Z2361,Z2361⟩,Z3199⟩,⟨⟨Z715,Z4963,Z715,Z715⟩,⟨(R u91 Z1580 91),(R (R Z7039 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2487 u108 108),Z7688,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3352⟩,⟨⟨(R u91 Z967 91),(R (R Z5775 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7196,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2683,Z7782,Z2683,Z2683⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z5800,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,(R (R Z7204 u18 18) u82 82),Z1821,Z1821⟩,⟨(R Z2694 u120 120),Z7788,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3841,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1181,(R (R Z6832 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2126,Z7431,Z2126,Z2126⟩,(R u57 Z2955 57)⟩,⟨⟨Z565,(R (R Z4811 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),Z6937,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R (R Z7531 u18 18) u82 82),Z2371,Z2371⟩,Z3204⟩,⟨⟨Z729,Z5005,Z729,Z729⟩,⟨(R u91 Z1591 91),Z7049,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),Z7696,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u82 82),Z6723,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1857,Z7242,Z1857,Z1857⟩,⟨(R u101 Z2738 101),Z7808,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3885,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1212,Z6851,Z1212,Z1212⟩,⟨(R Z2166 u108 108),Z7460,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3089⟩,⟨⟨(R Z614 u108 108),(R (R Z4839 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,(R (R Z6958 u18 18) u82 82),Z1507,Z1507⟩,⟨Z2403,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z2403,Z2403⟩,Z3247⟩,⟨⟨(R u77 Z764 77),(R (R Z5174 u56 56) u120 120),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1635,(R (R Z7089 u18 18) u82 82),Z1635,Z1635⟩,⟨Z2578,Z7720,Z2578,Z2578⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1103 21),(R (R Z6757 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1960 37),Z7263,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7828 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z480,(R (R Z4754 u8 8) u72 72),Z480,Z480⟩,⟨Z1345,(R (R Z6867 u44 44) u108 108),Z1345,Z1345⟩,⟨(R u37 Z2290 37),Z7477,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z682,(R (R Z4866 u8 8) u72 72),Z682,Z682⟩,⟨Z1530,Z7001,Z1530,Z1530⟩,⟨(R Z2434 u103 103),(R (R Z7565 u18 18) u82 82),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3280⟩,⟨⟨(R Z799 u8 8),Z5431,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1656,Z7136,Z1656,Z1656⟩,⟨Z2621,Z7747,Z2621,Z2621⟩,Z3550⟩⟩,⟨⟨⟨Z165,Z3814,Z165,Z165⟩,⟨(R Z1147 u82 82),(R (R Z6798 u18 18) u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z7290,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R u57 Z2917 57)⟩,⟨⟨Z510,(R (R Z4790 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1390 91),Z6897,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R (R Z7510 u18 18) u82 82),Z2342,Z2342⟩,Z3180⟩,⟨⟨(R u77 Z704 77),(R (R Z4902 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1548,(R (R Z7017 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2470,(R (R Z7668 u44 44) u108 108),Z2470,Z2470⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z827 u72 72),(R (R Z5649 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1765,(R (R Z7155 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2655,Z7771,Z2655,Z2655⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,(R (R Z5847 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1828,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z1828,Z1828⟩,⟨(R Z2699 u120 120),Z7795,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3860,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1193,Z6836,Z1193,Z1193⟩,⟨Z2137,Z7440,Z2137,Z2137⟩,(R u121 Z2975 121)⟩,⟨⟨Z582,(R (R Z4817 u8 8) u72 72),Z582,Z582⟩,⟨Z1447,Z6945,Z1447,Z1447⟩,⟨Z2378,(R (R Z7535 u18 18) u82 82),Z2378,Z2378⟩,Z3208⟩,⟨⟨(R Z747 u13 13),Z5041,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u91 Z1598 91),Z7072,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2537 u97 97),Z7700,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u82 82),Z6727,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1866 u108 108),Z7248,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2758,Z7815,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4735 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,Z6855,Z1228,Z1228⟩,⟨(R (R Z2193 u44 44) u59 59),Z7464,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u77 Z645 77),(R (R Z4849 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1512,(R (R Z6975 u44 44) u108 108),Z1512,Z1512⟩,⟨Z2411,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),Z2411,Z2411⟩,(R Z3259 u123 123)⟩,⟨⟨Z775,Z5211,Z775,Z775⟩,⟨Z1643,(R (R Z7093 u18 18) u82 82),Z1643,Z1643⟩,⟨(R Z2589 u82 82),Z7733,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,Z6782,Z1110,Z1110⟩,⟨(R u37 Z1970 37),Z7267,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2819,(R (R Z7832 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z488,(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),Z488,Z488⟩,⟨(R (R Z1355 u82 82) u89 89),Z6871,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z7482,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z686,(R (R Z4876 u8 8) u72 72),Z686,Z686⟩,⟨Z1534,Z7005,Z1534,Z1534⟩,⟨Z2439,Z7644,Z2439,Z2439⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z803 u8 8),Z5452,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1726,Z7142,Z1726,Z1726⟩,⟨Z2630,(R (R Z7751 u44 44) u108 108),Z2630,Z2630⟩,Z3569⟩⟩,⟨⟨⟨Z181,Z3820,Z181,Z181⟩,⟨(R u21 Z1151 21),(R (R Z6802 u18 18) u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7403 u18 18) u82 82),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z522 27),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z6906,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),(R (R Z7516 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3188⟩,⟨⟨Z708,Z4912,Z708,Z708⟩,⟨(R u27 Z1554 27),(R (R Z7021 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,(R (R Z7672 u44 44) u108 108),Z2477,Z2477⟩,Z3319⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5737,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1788 u33 33),Z7165,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2662,Z7775,Z2662,Z2662⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u18 18),(R (R Z5857 u56 56) u120 120),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1837,(R (R Z7212 u18 18) u82 82),Z1837,Z1837⟩,⟨(R u37 Z2712 37),(R (R Z7799 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3866,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z6841 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2150,Z7447,Z2150,Z2150⟩,(R u121 Z2979 121)⟩,⟨⟨Z593,(R (R Z4824 u8 8) u72 72),Z593,Z593⟩,⟨(R u77 Z1483 77),(R (R Z6950 u18 18) u82 82),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2382,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z2382,Z2382⟩,Z3219⟩,⟨⟨(R u77 Z753 77),(R (R Z5098 u56 56) u120 120),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1615,Z7077,Z1615,Z1615⟩,⟨Z2552,(R (R Z7705 u44 44) u108 108),Z2552,Z2552⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6737,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1870 u108 108),Z7253,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2778 u38 38),(R (R Z7820 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R (R Z4741 u8 8) u72 72),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1249 u120 120),Z6859,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7468 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u77 Z656 77),(R (R Z4856 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1516,Z6986,Z1516,Z1516⟩,⟨Z2418,(R (R Z7555 u18 18) u82 82),Z2418,Z2418⟩,Z3264⟩,⟨⟨Z781,Z5373,Z781,Z781⟩,⟨Z1648,(R (R Z7111 u44 44) u108 108),Z1648,Z1648⟩,⟨(R Z2593 u82 82),Z7737,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z6787,Z1136,Z1136⟩,⟨(R u37 Z1974 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z7845,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z501,(R (R Z4779 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1365 27),Z6884,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7488,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z690,(R (R Z4886 u8 8) u72 72),Z690,Z690⟩,⟨Z1540,(R (R Z7009 u44 44) u108 108),Z1540,Z1540⟩,⟨Z2449,Z7650,Z2449,Z2449⟩,Z3296⟩,⟨⟨Z810,(R (R Z5505 u56 56) u120 120),Z810,Z810⟩,⟨(R (R Z1737 u33 33) u38 38),Z7146,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2642 u123 123),Z7755,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3577⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3824,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,Z6819,Z1158,Z1158⟩,⟨(R u121 Z2096 121),(R (R Z7407 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4800 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),Z6911,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2356,(R (R Z7522 u18 18) u82 82),Z2356,Z2356⟩,Z3196⟩,⟨⟨Z712,(R (R Z4948 u56 56) u120 120),Z712,Z712⟩,⟨(R u27 Z1566 27),Z7029,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2484 u108 108),Z7678,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3337⟩,⟨⟨(R u27 Z941 27),Z5755,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z7193,Z1811,Z1811⟩,⟨Z2677,(R (R Z7779 u44 44) u108 108),Z2677,Z2677⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5870 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1850,(R (R Z7231 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7803,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3879,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z6846,Z1201,Z1201⟩,⟨Z2162,Z7455,Z2162,Z2162⟩,Z3052⟩,⟨⟨Z605,(R (R Z4831 u8 8) u72 72),Z605,Z605⟩,⟨Z1502,(R (R Z6954 u18 18) u82 82),Z1502,Z1502⟩,⟨Z2394,(R (R Z7543 u18 18) u82 82),Z2394,Z2394⟩,Z3239⟩,⟨⟨Z758,Z5141,Z758,Z758⟩,⟨Z1623,(R (R Z7085 u18 18) u82 82),Z1623,Z1623⟩,⟨(R Z2565 u18 18),(R (R Z7715 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z6750 u18 18) u82 82),Z1095,Z1095⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7258 u44 44) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2788,(R (R Z7824 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z466,(R (R Z4748 u8 8) u72 72),Z466,Z466⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6863 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),(R (R Z7472 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4861 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1524,(R (R Z6994 u44 44) u108 108),Z1524,Z1524⟩,⟨(R Z2429 u103 103),(R (R Z7560 u18 18) u82 82),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3270⟩,⟨⟨Z789,(R (R Z5404 u56 56) u120 120),Z789,Z789⟩,⟨Z1652,Z7126,Z1652,Z1652⟩,⟨Z2606,Z7742,Z2606,Z2606⟩,Z3525⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z6794 u18 18) u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7276 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z506,(R (R Z4785 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1380 91),Z6892,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2333,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z2333,Z2333⟩,Z3172⟩,⟨⟨(R u77 Z700 77),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1544,Z7013,Z1544,Z1544⟩,⟨Z2463,Z7661,Z2463,Z2463⟩,Z3309⟩,⟨⟨Z822,(R (R Z5583 u56 56) u120 120),Z822,Z822⟩,⟨(R (R Z1760 u97 97) u102 102),Z7151,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2647,Z7762,Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3835,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1164 21),Z6826,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2112 u97 97),Z7424,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4806 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R (R Z6932 u18 18) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2362,(R (R Z7526 u18 18) u82 82),Z2362,Z2362⟩,Z3200⟩,⟨⟨Z716,(R (R Z4975 u56 56) u120 120),Z716,Z716⟩,⟨(R u91 Z1584 91),Z7042,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R (R Z7690 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨(R u91 Z971 91),(R (R Z5779 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u97 97),Z7199,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2687,Z7784,Z2687,Z2687⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R (R Z5803 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1822,(R (R Z7205 u18 18) u82 82),Z1822,Z1822⟩,⟨(R Z2695 u120 120),Z7789,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3854,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1182,Z6833,Z1182,Z1182⟩,⟨Z2134,Z7435,Z2134,Z2134⟩,(R u57 Z2956 57)⟩,⟨⟨Z570,(R (R Z4812 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1429 91),Z6938,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z2374,Z2374⟩,Z3205⟩,⟨⟨Z732,(R (R Z5008 u56 56) u120 120),Z732,Z732⟩,⟨(R u91 Z1592 91),Z7051,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z7697,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u82 82),(R (R Z6724 u44 44) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1860,Z7244,Z1860,Z1860⟩,⟨(R u101 Z2740 101),Z7809,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3888,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6852,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2167 u108 108),(R (R Z7461 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3091⟩,⟨⟨(R Z615 u108 108),(R (R Z4842 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1508,Z6971,Z1508,Z1508⟩,⟨Z2404,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),Z2404,Z2404⟩,Z3251⟩,⟨⟨(R u77 Z765 77),(R (R Z5183 u56 56) u120 120),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1640,(R (R Z7090 u18 18) u82 82),Z1640,Z1640⟩,⟨Z2579,Z7721,Z2579,Z2579⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3757,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1104 21),Z6758,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1961 37),Z7264,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2804 u102 102),(R (R Z7829 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z481,(R (R Z4755 u8 8) u72 72),Z481,Z481⟩,⟨Z1349,(R (R Z6868 u44 44) u108 108),Z1349,Z1349⟩,⟨(R u101 Z2304 101),Z7478,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z683,(R (R Z4869 u8 8) u72 72),Z683,Z683⟩,⟨Z1531,(R (R Z7002 u44 44) u108 108),Z1531,Z1531⟩,⟨Z2435,(R (R Z7566 u18 18) u82 82),Z2435,Z2435⟩,Z3283⟩,⟨⟨Z800,Z5432,Z800,Z800⟩,⟨Z1657,(R (R Z7138 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2623,(R (R Z7748 u44 44) u108 108),Z2623,Z2623⟩,Z3551⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3816,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1148,Z1148⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7400 u18 18) u82 82),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 Z2926 57)⟩,⟨⟨Z511,(R (R Z4791 u8 8) u72 72),Z511,Z511⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6899,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2345,(R (R Z7512 u18 18) u82 82),Z2345,Z2345⟩,Z3181⟩,⟨⟨(R u77 Z705 77),(R (R Z4903 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1549,(R (R Z7018 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2471,(R (R Z7669 u44 44) u108 108),Z2471,Z2471⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z828 u72 72),Z5661,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1773,(R (R Z7156 u44 44) u108 108),Z1773,Z1773⟩,⟨Z2656,Z7772,Z2656,Z2656⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R (R Z5848 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1830,(R (R Z7209 u18 18) u82 82),Z1830,Z1830⟩,⟨Z2700,Z7796,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3861,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1194,Z6837,Z1194,Z1194⟩,⟨(R Z2140 u44 44),Z7442,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z588 u44 44),(R (R Z4819 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u21 Z1449 21),(R (R Z6947 u18 18) u82 82),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2379 u102 102),(R (R Z7536 u18 18) u82 82),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3209⟩,⟨⟨(R Z750 u13 13),(R (R Z5043 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,Z7073,Z1606,Z1606⟩,⟨Z2541,Z7702,Z2541,Z2541⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1043 21),Z6728,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1867,(R (R Z7250 u44 44) u108 108),Z1867,Z1867⟩,⟨(R (R Z2774 u38 38) u56 56),Z7816,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z4736 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1229,(R (R Z6856 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2207,Z7465,Z2207,Z2207⟩,(R Z3100 u123 123)⟩,⟨⟨(R u77 Z647 77),(R (R Z4850 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1513,Z6979,Z1513,Z1513⟩,⟨Z2412,(R (R Z7552 u18 18) u82 82),Z2412,Z2412⟩,(R Z3260 u123 123)⟩,⟨⟨Z777,(R (R Z5323 u56 56) u120 120),Z777,Z777⟩,⟨Z1644,(R (R Z7094 u18 18) u82 82),Z1644,Z1644⟩,⟨(R Z2590 u82 82),(R (R Z7734 u44 44) u108 108),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z6784,Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z7269,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),Z7833,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z496,(R (R Z4765 u8 8) u72 72),Z496,Z496⟩,⟨(R Z1356 u89 89),Z6872,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2313 101),Z7483,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z687,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),Z687,Z687⟩,⟨Z1535,Z7006,Z1535,Z1535⟩,⟨Z2443,(R (R Z7645 u44 44) u108 108),Z2443,Z2443⟩,Z3291⟩,⟨⟨Z804,(R (R Z5460 u56 56) u120 120),Z804,Z804⟩,⟨(R (R Z1733 u33 33) u38 38),Z7143,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2632,(R (R Z7752 u44 44) u108 108),Z2632,Z2632⟩,Z3572⟩⟩,⟨⟨⟨Z183,Z3821,Z183,Z183⟩,⟨(R u21 Z1152 21),(R (R Z6803 u18 18) u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4796 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z6907,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R (R Z7518 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3192⟩,⟨⟨Z709,Z4914,Z709,Z709⟩,⟨(R u27 Z1558 27),Z7022,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2481,Z7673,Z2481,Z2481⟩,Z3322⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z5747 u56 56) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1789 u33 33),(R (R Z7188 u18 18) u82 82),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2663,(R (R Z7776 u44 44) u108 108),Z2663,Z2663⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3691,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1021,(R (R Z5863 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1845,(R (R Z7213 u18 18) u82 82),Z1845,Z1845⟩,⟨(R u37 Z2714 37),(R (R Z7800 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3868,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z6842,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2152,Z7449,Z2152,Z2152⟩,(R u121 Z2980 121)⟩,⟨⟨Z596,(R (R Z4826 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6951 u18 18) u82 82),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2385,(R (R Z7540 u18 18) u82 82),Z2385,Z2385⟩,(R Z3232 u59 59)⟩,⟨⟨(R u77 Z754 77),Z5115,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1620,Z7080,Z1620,Z1620⟩,⟨Z2553,(R (R Z7712 u44 44) u108 108),Z2553,Z2553⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6741 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z7255,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7821 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z459,(R (R Z4742 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1250 u72 72) u120 120),Z6860,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7469 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3105⟩,⟨⟨(R u77 Z660 77),(R (R Z4857 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1517,Z6988,Z1517,Z1517⟩,⟨Z2420,(R (R Z7556 u18 18) u82 82),Z2420,Z2420⟩,Z3265⟩,⟨⟨Z783,(R (R Z5378 u56 56) u120 120),Z783,Z783⟩,⟨Z1649,Z7119,Z1649,Z1649⟩,⟨Z2594,Z7739,Z2594,Z2594⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z6789,Z1137,Z1137⟩,⟨Z2011,(R (R Z7273 u44 44) u108 108),Z2011,Z2011⟩,⟨Z2843,Z7846,Z2843,Z2843⟩⟩,⟨⟨Z502,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),Z502,Z502⟩,⟨(R u27 Z1372 27),(R (R Z6887 u18 18) u82 82),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7502 u18 18) u82 82),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z691,(R (R Z4887 u8 8) u72 72),Z691,Z691⟩,⟨Z1541,Z7010,Z1541,Z1541⟩,⟨Z2450,(R (R Z7653 u44 44) u108 108),Z2450,Z2450⟩,Z3302⟩,⟨⟨Z815,(R (R Z5538 u56 56) u120 120),Z815,Z815⟩,⟨Z1752,Z7147,Z1752,Z1752⟩,⟨(R Z2644 u123 123),Z7756,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3578⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3825,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1160 21),(R (R Z6822 u44 44) u108 108),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2100 121),(R (R Z7408 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z548 91),(R (R Z4801 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z6912,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,(R (R Z7523 u18 18) u82 82),Z2358,Z2358⟩,Z3197⟩,⟨⟨Z713,Z4953,Z713,Z713⟩,⟨(R u27 Z1570 27),Z7032,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2485,Z7680,Z2485,Z2485⟩,Z3341⟩,⟨⟨(R u27 Z945 27),(R (R Z5757 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7194,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2681,(R (R Z7780 u44 44) u108 108),Z2681,Z2681⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1033,(R (R Z5871 u56 56) u120 120),Z1033,Z1033⟩,⟨Z1851,Z7238,Z1851,Z1851⟩,⟨(R u101 Z2729 101),Z7804,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1202,Z6848,Z1202,Z1202⟩,⟨Z2163,Z7456,Z2163,Z2163⟩,(R Z3074 u59 59)⟩,⟨⟨Z608,(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z608,Z608⟩,⟨Z1503,(R (R Z6955 u18 18) u82 82),Z1503,Z1503⟩,⟨Z2395,(R (R Z7544 u18 18) u82 82),Z2395,Z2395⟩,Z3240⟩,⟨⟨Z759,(R (R Z5144 u56 56) u120 120),Z759,Z759⟩,⟨Z1626,(R (R Z7086 u18 18) u82 82),Z1626,Z1626⟩,⟨Z2568,(R (R Z7716 u44 44) u108 108),Z2568,Z2568⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1097 21),Z6752,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1901 101),Z7259,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z7825 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z471,(R (R Z4749 u8 8) u72 72),Z471,Z471⟩,⟨Z1307,(R (R Z6864 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R (R Z7473 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4862 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1526,Z6995,Z1526,Z1526⟩,⟨(R Z2430 u103 103),(R (R Z7561 u18 18) u82 82),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3271⟩,⟨⟨Z790,(R (R Z5408 u56 56) u120 120),Z790,Z790⟩,⟨Z1653,Z7128,Z1653,Z1653⟩,⟨Z2613,Z7743,Z2613,Z2613⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3810,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z6795 u18 18) u82 82),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7277 u44 44) u108 108),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z507,(R (R Z4786 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1381 91),Z6893,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2335,(R (R Z7506 u18 18) u82 82),Z2335,Z2335⟩,Z3173⟩,⟨⟨(R u77 Z701 77),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1545,Z7014,Z1545,Z1545⟩,⟨Z2464,Z7662,Z2464,Z2464⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z824 u72 72),Z5587,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7152 u44 44) u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2649,Z7768,Z2649,Z2649⟩,Z3599⟩⟩,⟨⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z1167,Z6827,Z1167,Z1167⟩,⟨Z2117,(R (R Z7427 u44 44) u108 108),Z2117,Z2117⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4808 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z6934,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,(R (R Z7528 u18 18) u82 82),Z2365,Z2365⟩,Z3201⟩,⟨⟨Z717,(R (R Z4987 u56 56) u120 120),Z717,Z717⟩,⟨(R u91 Z1585 91),Z7044,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),Z7691,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3359⟩,⟨⟨(R u91 Z973 91),(R (R Z5783 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7200,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2688,Z7785,Z2688,Z2688⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38186 ok38186)
