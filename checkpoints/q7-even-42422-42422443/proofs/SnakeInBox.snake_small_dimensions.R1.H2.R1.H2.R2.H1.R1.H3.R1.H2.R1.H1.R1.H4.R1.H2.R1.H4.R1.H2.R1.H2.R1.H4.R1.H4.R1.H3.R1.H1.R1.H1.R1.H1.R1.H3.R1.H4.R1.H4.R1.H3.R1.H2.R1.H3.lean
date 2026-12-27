import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s16833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080973873409556526) (lf 57349) (lf 57349)) (node (lf 12416622761) (lf 1062970471626801222) (lf 12416622761) (lf 12416622761)) (lf 15906676901) (lf 3211553)) (node (node (lf 1216014783430647814) (lf 98415821291534) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1459221260487139394) (lf 110621361578709332567638062) (lf 3408249)) (node (node (lf 14832607389) (lf 1071960074534895624) (lf 14832607389) (lf 14832607389)) (lf 14430134419) (lf 1040503) (lf 109964250431534)) (node (node (lf 483375) (lf 1071978766501003358) (lf 483375) (lf 483375)) (lf 139103053717661) (lf 9408965512754617893054) (lf 1144040762276560998))) (node (node (node (lf 1597603) (lf 8855446067257749012544) (lf 1597603) (lf 1597603)) (lf 1126004372998078618) (lf 16711999717) (lf 3350935)) (node (node (lf 14295441555) (lf 135804585345118) (lf 14295441555) (lf 14295441555)) (lf 13490512069) (lf 1974385) (lf 878294296514854936)) (node (node (lf 999886538786652302) (lf 90170289389594) (lf 999886538786652302) (lf 999886538786652302)) (lf 118211661586583) (lf 16980599019) (lf 954870336271843392)) (node (node (lf 925743) (lf 882808891392950298) (lf 925743) (lf 925743)) (lf 123710025195679) (lf 70926889525313) (lf 9150449835259330035736))) (node (node (node (lf 1543577607) (lf 1144031966519083094) (lf 1543577607) (lf 1543577607)) (lf 4228341791) (lf 16174882985) (lf 3162451)) (node (node (lf 1237015) (lf 135805525327940) (lf 1237015) (lf 1237015)) (lf 1925339) (lf 2056437) (lf 1135014318951071772)) (node (node (lf 1335331) (lf 130851279847456) (lf 1335331) (lf 1335331)) (lf 1549304248956272724) (lf 141304224768237) (lf 131954818244720)) (node (node (lf 103916265447589) (lf 140750105870368) (lf 103916265447589) (lf 103916265447589)) (lf 6510338141) (lf 141304224751841) (lf 9298275989428408090648))) (node (node (node (lf 1122313) (lf 9150593984532266614870) (lf 1122313) (lf 1122313)) (lf 11806492703664705568800) (lf 16846282987) (lf 3424613)) (node (node (lf 102815008792731) (lf 129751768432648) (lf 102815008792731) (lf 102815008792731)) (lf 16040714439) (lf 8389566565) (lf 878304193193394216)) (node (node (lf 11745435815) (lf 891820487754694724) (lf 11745435815) (lf 11745435815)) (lf 9224371956933029675162) (lf 9445872513900345131228) (lf 1080981567642140758)) (node (node (lf 1564839) (lf 1071965575582695494) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 3227913) (lf 8264925063722461151272)))) (node (node (node (node (lf 1204357) (lf 9298167915131978907694) (lf 1204357) (lf 1204357)) (lf 12953526425) (lf 130307497435301) (lf 3457321)) (node (node (lf 13892837519) (lf 16577233036) (lf 13892837519) (lf 13892837519)) (lf 1026930679425286276) (lf 132507192058031) (lf 3187075)) (node (node (lf 52229017165851) (lf 693632417336082446) (lf 52229017165851) (lf 52229017165851)) (lf 6241820741) (lf 2089207) (lf 1080971124630487086)) (node (node (lf 909359) (lf 1153052355886841966) (lf 909359) (lf 909359)) (lf 1135028616763703452) (lf 70927023841377) (lf 1135039060579942512))) (node (node (node (lf 9463472261) (lf 9150666030031676768320) (lf 9463472261) (lf 9463472261)) (lf 106115557138589) (lf 16175128745) (lf 3178821)) (node (node (lf 14295474329) (lf 135805659086958) (lf 14295474329) (lf 14295474329)) (lf 13490512009) (lf 16175194349) (lf 963877532842246168)) (node (node (lf 35736342749213) (lf 990876589812842522) (lf 35736342749213) (lf 35736342749213)) (lf 1108007568553853078) (lf 17114816731) (lf 1080969473014235200)) (node (node (lf 532521) (lf 8781650062872800903194) (lf 532521) (lf 532521)) (lf 140202833862863) (lf 70926620958785) (lf 1080973871933161496))) (node (node (node (lf 4764917767) (lf 1144037464077221984) (lf 4764917767) (lf 4764917767)) (lf 12953575599) (lf 1080990369708572840) (lf 3178845)) (node (node (lf 14429659287) (lf 1153030368271532102) (lf 14429659287) (lf 14429659287)) (lf 1695823) (lf 2056439) (lf 109961767116830)) (node (node (lf 125906229436579) (lf 120957286056028) (lf 125906229436579) (lf 125906229436579)) (lf 6376104027) (lf 139105067180221) (lf 139651399639166)) (node (node (lf 16443220149) (lf 122058408493150) (lf 16443220149) (lf 16443220149)) (lf 70925010329633) (lf 141303956250817) (lf 900822190524940316))) (node (node (node (lf 1188972293469052932) (lf 9372026976508780085344) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1153027620231151800) (lf 139104396091621) (lf 3424615)) (node (node (lf 8043618171440365453450) (lf 846754804398145544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16040714383) (lf 7852433461) (lf 954870334661230632)) (node (node (lf 15503581351) (lf 1071964472849842244) (lf 15503581351) (lf 15503581351)) (lf 68725987057693) (lf 9445872510601273245884) (lf 1144031966183538774)) (node (node (lf 2023591) (lf 1071977670210601052) (lf 2023591) (lf 2023591)) (lf 15772442787) (lf 3211535) (lf 1144024267790204968)))) (node (node (node (node (lf 1204359) (lf 1080973873812209716) (lf 1204359) (lf 1204359)) (lf 16711622809) (lf 16040911075) (lf 3424565)) (node (node (lf 1155209) (lf 108861046964275) (lf 1155209) (lf 1155209)) (lf 12027664488512300269574) (lf 140203773452463) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 882783601685987342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14832804037) (lf 13872528070710259515448) (lf 109964250480692)) (node (node (lf 131404458745999) (lf 882808890587643918) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 70927023808577) (lf 1144050657881211000))) (node (node (node (lf 1155205) (lf 9372062987713613070400) (lf 1155205) (lf 1155205)) (lf 9298023808194401697948) (lf 16712081637) (lf 3342661)) (node (node (lf 14295474309) (lf 140749501890592) (lf 14295474309) (lf 14295474309)) (lf 1646729) (lf 1974509) (lf 1135014318682636312)) (node (node (lf 35736342732825) (lf 1153006176398475290) (lf 35736342732825) (lf 35736342732825)) (lf 5839167513) (lf 9372081034554964132026) (lf 1135012668542779456)) (node (node (lf 434227) (lf 122056797306912) (lf 434227) (lf 434227)) (lf 140202699579551) (lf 141304359002337) (lf 8265096191712208519192))) (node (node (node (lf 11208302727) (lf 1135039060915486832) (lf 11208302727) (lf 11208302727)) (lf 12819325087) (lf 1925227) (lf 3342685)) (node (node (lf 14429642887) (lf 693631317556019208) (lf 14429642887) (lf 14429642887)) (lf 7449862223) (lf 2056403) (lf 1080950781316562974)) (node (node (lf 1026919682362613922) (lf 140748495356032) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14832853203) (lf 141304224719037) (lf 1008922877850550356)) (node (node (lf 1515699) (lf 1071978768111616094) (lf 1515699) (lf 1515699)) (lf 8657838113) (lf 9482770506747171700928) (lf 1135017067730141212))) (node (node (node (lf 7379454317793297612932) (lf 9298276037806919712880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 565315) (lf 138554371817700) (lf 3342703)) (node (node (lf 1279072873855819802) (lf 1062934183581794312) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 1974473) (lf 16712114357) (lf 1035935127954047016)) (node (node (lf 1333096278779019272) (lf 129755660779590) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 12839492372788973043740) (lf 115457138711704186634616894) (lf 1135030260728823904)) (node (node (lf 3825639465) (lf 140753327587456) (lf 3825639465) (lf 3825639465)) (lf 195720855199842) (lf 3326223) (lf 9298275998224501112872)))) (node (node (node (node (lf 1335435) (lf 1080973874617516096) (lf 1335435) (lf 1335435)) (lf 138001394393243) (lf 15503777959) (lf 3408183)) (node (node (lf 1728659) (lf 120958292688988) (lf 1728659) (lf 1728659)) (lf 8486466157489772093634) (lf 8855513644349823500462) (lf 3408255)) (node (node (lf 122608365592731) (lf 129751902683150) (lf 122608365592731) (lf 122608365592731)) (lf 1761367) (lf 2056315) (lf 109964250529850)) (node (node (lf 130854635823246) (lf 1153024868230365198) (lf 130854635823246) (lf 130854635823246)) (lf 105785658228184424664186958) (lf 70926889590897) (lf 8264925054926368129048))) (node (node (node (lf 1613957) (lf 1135023667752697940) (lf 1613957) (lf 1613957)) (lf 4362592315) (lf 16711983273) (lf 3342663)) (node (node (lf 954862087519273106) (lf 107764757454916) (lf 954862087519273106) (lf 954862087519273106)) (lf 1794255) (lf 958563) (lf 1008892087766876188)) (node (node (lf 10625756950164884652056) (lf 108861046964256) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8120967253) (lf 14020102025499227619420) (lf 117661167542358)) (node (node (lf 1466531) (lf 120958896275488) (lf 1466531) (lf 1466531)) (lf 9371954918371161129118) (lf 141304358969537) (lf 8855446045267516456984))) (node (node (node (lf 13355835527) (lf 1144052857240010876) (lf 13355835527) (lf 13355835527)) (lf 17114325151) (lf 16040960235) (lf 3277151)) (node (node (lf 12416393353) (lf 882782501905924104) (lf 12416393353) (lf 12416393353)) (lf 1827023) (lf 9224480056518695862450) (lf 1144021518340046878)) (node (node (lf 1026919682362613892) (lf 122058408296542) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16846151899) (lf 139104664527069) (lf 1135023667417153620)) (node (node (lf 2023609) (lf 1071964476071067716) (lf 2023609) (lf 2023609)) (lf 17248821469) (lf 3547567) (lf 1008916278297755678))) (node (node (node (lf 85771370446980) (lf 76974941167624) (lf 85771370446980) (lf 85771370446980)) (lf 1630403) (lf 62129856897071) (lf 3391859)) (node (node (lf 14832345243) (lf 882808890184990728) (lf 14832345243) (lf 14832345243)) (lf 102157552558725185994768402) (lf 16443547861) (lf 1135014319756378152)) (node (node (lf 12416524453) (lf 129757137174620) (lf 12416524453) (lf 12416524453)) (lf 121510733455517) (lf 9445881521099734106334) (lf 1135032463510175844)) (node (node (lf 4362543129) (lf 8781641078763290329156) (lf 4362543129) (lf 4362543129)) (lf 15369789637) (lf 3375389) (lf 8265006131814288850990))))) (node (node (node (node (node (lf 155653) (lf 1144024268192858158) (lf 155653) (lf 155653)) (node (lf 12416622745) (lf 1062971572614840412) (lf 12416622745) (lf 12416622745)) (lf 16443547845) (lf 3244321)) (node (node (lf 1216014783430770703) (lf 98416626597914) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1459212463387459588) (lf 110621361578709332299202606) (lf 3424633)) (node (node (lf 990895282651873420) (lf 1153024867827712008) (lf 990895282651873420) (lf 990895282651873420)) (lf 8043744303020015894674) (lf 974951) (lf 1008913530592428078)) (node (node (lf 1342130966965370914) (lf 1153043559793819742) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1135030266232520916) (lf 2105473) (lf 1117024658312331376))) (node (node (node (lf 7158066364012550996100) (lf 9150593972437638709312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106115557187765) (lf 15504023753) (lf 3408193)) (node (node (lf 14295474323) (lf 15839158412) (lf 14295474323) (lf 14295474323)) (lf 110514274869385) (lf 8657969263) (lf 878307490654584856)) (node (node (lf 999903581552459926) (lf 103364428922906) (lf 999903581552459926) (lf 999903581552459926)) (lf 1108007568553951430) (lf 16980599003) (lf 963877535526600768)) (node (node (lf 4362461225) (lf 999902481704796186) (lf 4362461225) (lf 4362461225)) (lf 123710025162959) (lf 70926889394241) (lf 9371810764144247308312))) (node (node (node (lf 2617319431) (lf 1080987069293920352) (lf 2617319431) (lf 2617319431)) (lf 4228243487) (lf 16711753897) (lf 3211609)) (node (node (lf 5838675991) (lf 1071964475467087940) (lf 5838675991) (lf 5838675991)) (lf 1794187) (lf 2007267) (lf 756691608145297438)) (node (node (lf 11208532131) (lf 140746884644896) (lf 11208532131) (lf 11208532131)) (lf 1549291054145634328) (lf 141304224768221) (lf 131954818703472)) (node (node (lf 12685090997) (lf 129755525972000) (lf 12685090997) (lf 12685090997)) (lf 53332690051105) (lf 141304224751809) (lf 9372080980121890029592))) (node (node (node (lf 1188963496369373188) (lf 9372026971011221946454) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 141300197744829) (lf 1126030764565946594) (lf 3457381)) (node (node (lf 6862900449933387776138) (lf 1071933686255829000) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13893165199) (lf 8389566549) (lf 864783496760524840)) (node (node (lf 15503532199) (lf 990899679557025860) (lf 15503532199) (lf 15503532199)) (lf 1810525) (lf 9445872513900345131196) (lf 1080981571400237142)) (node (node (lf 1564823) (lf 1153030368875511878) (lf 1564823) (lf 1564823)) (lf 15369789603) (lf 3260681) (lf 900825489865179176)))) (node (node (node (node (lf 1335429) (lf 9150666020136072118318) (lf 1335429) (lf 1335429)) (lf 16711688377) (lf 9003074083391570215076) (lf 3195179)) (node (node (lf 7600842271574514024582) (lf 12617932940) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1026937276495052932) (lf 140203907735759) (lf 3219847)) (node (node (lf 52229017165839) (lf 78074721075214) (lf 52229017165839) (lf 52229017165839)) (lf 7852433477) (lf 2023655) (lf 1116999921649516590)) (node (node (lf 3154436111) (lf 846761401870663694) (lf 3154436111) (lf 3154436111)) (lf 1135030266232471708) (lf 70927023841345) (lf 1144046259834699888))) (node (node (node (lf 1122437) (lf 9298239982621621616704) (lf 1122437) (lf 1122437)) (lf 139101174472885) (lf 16711999689) (lf 3195205)) (node (node (lf 12147957893) (lf 140749501988992) (lf 12147957893) (lf 12147957893)) (lf 1646789) (lf 1974511) (lf 1008913529116033048)) (node (node (lf 35736342749209) (lf 999883789067599898) (lf 35736342749209) (lf 35736342749209)) (lf 9076798001593970114710) (lf 17114816699) (lf 1080971125838446656)) (node (node (lf 925737) (lf 107763145932832) (lf 925737) (lf 925737)) (lf 140202833862815) (lf 70926084087873) (lf 1117002668952191000))) (node (node (node (lf 4765048839) (lf 1144039663100477540) (lf 4765048839) (lf 4765048839)) (lf 12953575583) (lf 1117019166727536808) (lf 3195229)) (node (node (lf 14429642899) (lf 129757137494108) (lf 14429642899) (lf 14429642899)) (lf 6375989319) (lf 2023651) (lf 109964250300446)) (node (node (lf 99517145063557) (lf 122056797683806) (lf 99517145063557) (lf 99517145063557)) (lf 6241869851) (lf 139105067049149) (lf 139651400097918)) (node (node (lf 9002857885867424759972) (lf 15839232164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8657838173) (lf 141303956119745) (lf 900825489059872796))) (node (node (node (lf 10268778631) (lf 9298276029010826690656) (lf 10268778631) (lf 10268778631)) (lf 140750441922748) (lf 1135039063399416036) (lf 3539303)) (node (node (lf 8043618172539877081226) (lf 7231763262812585050120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1843407) (lf 16980582645) (lf 963877533915988008)) (node (node (lf 15503515783) (lf 1153029266142658628) (lf 15503515783) (lf 15503515783)) (lf 68725718556701) (lf 2089087) (lf 1026943873429831776)) (node (node (lf 2023575) (lf 1153042463503417436) (lf 2023575) (lf 2023575)) (lf 8634112179769926238370) (lf 3244303) (lf 9150593959243499175976)))) (node (node (node (node (lf 1335431) (lf 1144024268595511348) (lf 1335431) (lf 1335431)) (lf 1531963) (lf 15504007367) (lf 3473717)) (node (node (lf 9530605704) (lf 108863664783430) (lf 9530605704) (lf 9530605704)) (lf 12027736546106338197510) (lf 140203773255855) (lf 3441021)) (node (node (lf 87421577519247) (lf 891790800940744718) (lf 87421577519247) (lf 87421577519247)) (lf 16443482325) (lf 17249018101) (lf 1080971125033140276)) (node (node (lf 104465350049934) (lf 990895281644732430) (lf 104465350049934) (lf 104465350049934)) (lf 69825498701855) (lf 70927023743073) (lf 1144052856904466556))) (node (node (node (lf 11074117765) (lf 9372081002112122585152) (lf 11074117765) (lf 11074117765)) (lf 1135011022429913244) (lf 16175112393) (lf 3162439)) (node (node (lf 14295670941) (lf 107764153352260) (lf 14295670941) (lf 14295670941)) (lf 745551) (lf 17248952557) (lf 109961632899100)) (node (node (lf 53328528777241) (lf 11007000608) (lf 53328528777241) (lf 53328528777241)) (lf 8120967255) (lf 2072701) (lf 1135014321366990912)) (node (node (lf 483379) (lf 15839035424) (lf 483379) (lf 483379)) (lf 9371954918371161194702) (lf 141304359002305) (lf 9150539907251877609496))) (node (node (node (lf 13355786375) (lf 1144046260170244208) (lf 13355786375) (lf 13355786375)) (lf 17114325179) (lf 909419) (lf 3162463)) (node (node (lf 1253401) (lf 76974941011976) (lf 1253401) (lf 1253401)) (lf 6375989263) (lf 2056371) (lf 1080971123556745246)) (node (node (lf 1026913085091496068) (lf 107764757135428) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16846135515) (lf 141304224653533) (lf 1080980471888609364)) (node (node (lf 1564857) (lf 990899682778251332) (lf 1564857) (lf 1564857)) (lf 15101321437) (lf 9482770506746634698944) (lf 1144024266984898588))) (node (node (node (lf 1155211) (lf 9372063014101892137072) (lf 1155211) (lf 1155211)) (lf 581699) (lf 138554573168868) (lf 3457393)) (node (node (lf 156136825421853) (lf 90169080545288) (lf 156136825421853) (lf 156136825421853)) (lf 1974497) (lf 16980549861) (lf 1080956278874701864)) (node (node (lf 92919941079177) (lf 1071965572361470022) (lf 92919941079177) (lf 92919941079177)) (lf 139103322218715) (lf 141304358985951) (lf 1135030264486920288)) (node (node (lf 3825639449) (lf 1153052359108067438) (lf 3825639449) (lf 3825639449)) (lf 195719848542276) (lf 3162395) (lf 9372062974519473537064)))) (node (node (node (node (lf 1597579) (lf 1117002671636545600) (lf 1597579) (lf 1597579)) (lf 855787295844221082) (lf 131407143297191) (lf 3506487)) (node (node (lf 14161240211) (lf 120955675271260) (lf 14161240211) (lf 14161240211)) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 3441023)) (node (node (lf 122606218043535) (lf 1071934786035892238) (lf 122606218043535) (lf 122606218043535)) (lf 6376054867) (lf 8523849851) (lf 1116999922454822970)) (node (node (lf 1071961176664227982) (lf 8781532962685419290638) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 105784551419033653416149022) (lf 70926889590881) (lf 9150368770466037219352))) (node (node (node (lf 13221798021) (lf 1144030867007455316) (lf 13221798021) (lf 13221798021)) (lf 4362592303) (lf 15369576617) (lf 3162443)) (node (node (lf 954862087250788484) (lf 135802840907844) (lf 954862087250788484) (lf 954862087250788484)) (lf 1925327) (lf 1007715) (lf 1116978478823964700)) (node (node (lf 10625756967207516225564) (lf 120955675050016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6510256153) (lf 1711438235534573660) (lf 123158725681248)) (node (node (lf 1466515) (lf 122058407919648) (lf 1466515) (lf 1466515)) (lf 9371954918370892693662) (lf 141304358904001) (lf 9150593950447406153752))) (node (node (node (lf 13355901063) (lf 8265105231896812109908) (lf 13355901063) (lf 13355901063)) (lf 1581121) (lf 15906726115) (lf 3318163)) (node (node (lf 101165338640520) (lf 891789701160681480) (lf 101165338640520) (lf 101165338640520)) (lf 1958095) (lf 2007157) (lf 783718703467708456)) (node (node (lf 3154452519) (lf 15839232140) (lf 3154452519) (lf 3154452519)) (lf 14967070875) (lf 139104664527037) (lf 1008923977362178134)) (node (node (lf 1564851) (lf 1153029269363884100) (lf 1564851) (lf 1564851)) (lf 140752589668572) (lf 3383707) (lf 1080973872335814686))) (node (node (node (lf 1171471) (lf 98415687041032) (lf 1171471) (lf 1171471)) (lf 1728707) (lf 69826572574767) (lf 3424627)) (node (node (lf 121508719730843) (lf 990895281242079240) (lf 121508719730843) (lf 121508719730843)) (lf 14430150867) (lf 16443547829) (lf 1144021519011135528)) (node (node (lf 11342749833) (lf 1071977666989375580) (lf 11342749833) (lf 11342749833)) (lf 139103322218709) (lf 9445881521099734106302) (lf 1080990367493259366)) (node (node (lf 8120705081) (lf 1062971571004227652) (lf 8120705081) (lf 8120705081)) (lf 15369789605) (lf 3490077) (lf 8855301942174068244526))))) (node (node (node (node (node (lf 155655) (lf 8855446057362144362542) (lf 155655) (lf 155655)) (node (lf 16711622837) (lf 8781650099156684619868) (lf 16711622837) (lf 16711622837)) (lf 16443547813) (lf 3277089)) (node (node (lf 10671480967) (lf 12013633568) (lf 10671480967) (lf 10671480967)) (lf 1459221259480481796) (lf 140203907735787) (lf 3449251)) (node (node (lf 1302559) (lf 1062957273326321672) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 974935) (lf 1035935128356700206)) (node (node (lf 1433647) (lf 130857722544238) (lf 1433647) (lf 1433647)) (lf 1008927827197329564) (lf 70927023841401) (lf 1117024662070427760))) (node (node (node (lf 1089541) (lf 9298167925027583557696) (lf 1089541) (lf 1089541)) (lf 106115557187741) (lf 15504023721) (lf 3522881)) (node (node (lf 10537345157) (lf 16577822860) (lf 10537345157) (lf 10537345157)) (lf 1646791) (lf 202318730371182) (lf 109964250251288)) (node (node (lf 999903581552459918) (lf 882790198755754010) (lf 999903581552459918) (lf 999903581552459918)) (lf 1108007568553951382) (lf 16980598971) (lf 1008913531800387648)) (node (node (lf 7583686697) (lf 129754989805594) (lf 7583686697) (lf 7583686697)) (lf 140202833862871) (lf 70926621089889) (lf 954873082366558232))) (node (node (node (lf 4764803079) (lf 1117015866312949856) (lf 4764803079) (lf 4764803079)) (lf 8523341855) (lf 1117024664420122824) (lf 3227993)) (node (node (lf 5838725143) (lf 1112519962998456388) (lf 5838725143) (lf 5838725143)) (lf 1925259) (lf 2007251) (lf 878294296917508126)) (node (node (lf 15235063971) (lf 107763146522692) (lf 15235063971) (lf 15235063971)) (lf 1549304248956272664) (lf 141304224768189) (lf 136352865214584)) (node (node (lf 12416622757) (lf 999920069864292384) (lf 12416622757) (lf 12416622757)) (lf 8657838175) (lf 141304224686273) (lf 900806797361922076))) (node (node (node (lf 1188972292462395396) (lf 9150666047623862812768) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 106115624304824) (lf 139104396091627) (lf 3359079)) (node (node (lf 8043492070650799079562) (lf 1152998479548645384) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16040845519) (lf 8389566517) (lf 878307491728326696)) (node (node (lf 15503515811) (lf 999906878811783236) (lf 15503515811) (lf 15503515811)) (lf 68725987057749) (lf 9445872513900345000124) (lf 1117010368419266646)) (node (node (lf 2023615) (lf 999920076172542044) (lf 2023615) (lf 2023615)) (lf 15772475619) (lf 3326217) (lf 8265006128515753967656)))) (node (node (node (node (lf 1597573) (lf 9372026949020989390894) (lf 1597573) (lf 1597573)) (lf 12416524441) (lf 1892455) (lf 3375413)) (node (node (lf 1171597) (lf 107764153155652) (lf 1171597) (lf 1171597)) (lf 1630279) (lf 140203907735727) (lf 3375485)) (node (node (lf 52231030448159) (lf 90169484083214) (lf 52231030448159) (lf 52231030448159)) (lf 14832804051) (lf 2023639) (lf 1135014320159031342)) (node (node (lf 7449468943) (lf 103363622731790) (lf 7449468943) (lf 7449468943)) (lf 1826911) (lf 70927023808625) (lf 1135043454868357240))) (node (node (node (lf 11074084997) (lf 9372026958916594040896) (lf 11074084997) (lf 11074084997)) (lf 139101174472861) (lf 16711999657) (lf 3227973)) (node (node (lf 14295441541) (lf 882803942785318926) (lf 14295441541) (lf 14295441541)) (lf 13490495625) (lf 17248952559) (lf 1080971123154092056)) (node (node (lf 53328528793625) (lf 129752707989530) (lf 53328528793625) (lf 53328528793625)) (lf 6510272597) (lf 16846250171) (lf 1116998270033264704)) (node (node (lf 925761) (lf 108862657576992) (lf 925761) (lf 925761)) (lf 122610245099679) (lf 141304359002361) (lf 1144024266716463128))) (node (node (node (lf 9597689991) (lf 1144040762612105318) (lf 9597689991) (lf 9597689991)) (lf 17114341567) (lf 1117024664419893416) (lf 3244381)) (node (node (lf 10671546503) (lf 129757271711838) (lf 10671546503) (lf 10671546503)) (lf 7449731143) (lf 2023635) (lf 963877533244899358)) (node (node (lf 125906229436549) (lf 15839035532) (lf 125906229436549) (lf 125906229436549)) (lf 6376087579) (lf 141304224719085) (lf 963886881576763476)) (node (node (lf 417831) (lf 129755526758468) (lf 417831) (lf 417831)) (lf 6510321697) (lf 141303419248833) (lf 954873082634993692))) (node (node (node (lf 11342651529) (lf 9372063005305799114848) (lf 11342651529) (lf 11342651529)) (lf 140750441922744) (lf 131957302051044) (lf 3285391)) (node (node (lf 1286173) (lf 8117206978352254140424) (lf 1286173) (lf 1286173)) (lf 16175079625) (lf 16712114405) (lf 1008913530189774888)) (node (node (lf 1384489) (lf 990900779068653638) (lf 1384489) (lf 1384489)) (lf 12839492374438441861204) (lf 70927023726687) (lf 1080987068958376032)) (node (node (lf 9076653869361316282518) (lf 1071978769722228830) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1876069) (lf 3260687) (lf 9298167911833444024360)))) (node (node (node (node (lf 1597575) (lf 1144024268998164538) (lf 1597575) (lf 1597575)) (lf 11585104751532957909018) (lf 16040911047) (lf 3522869)) (node (node (lf 1237139) (lf 135802974732358) (lf 1237139) (lf 1237139)) (lf 127008023060679) (lf 9372026984762366017742) (lf 3539325)) (node (node (lf 105014032031887) (lf 990869992743075854) (lf 105014032031887) (lf 105014032031887)) (lf 16443416773) (lf 16712114361) (lf 1116999922052169780)) (node (node (lf 130854635823270) (lf 999902480899489806) (lf 130854635823270) (lf 130854635823270)) (lf 52232641437727) (lf 70927023743041) (lf 900806797093486616))) (node (node (node (lf 13221601413) (lf 1008922878186094676) (lf 13221601413) (lf 13221601413)) (lf 1135012671898681500) (lf 16175112361) (lf 3227975)) (node (node (lf 810733705035399300) (lf 135802840711236) (lf 810733705035399300) (lf 810733705035399300)) (lf 1486246157188972610) (lf 2105585) (lf 109964250284060)) (node (node (lf 53330676293661) (lf 12617613344) (lf 53330676293661) (lf 53330676293661)) (lf 6510272537) (lf 14020102025499227619420) (lf 1144021520621748288)) (node (node (lf 1482931) (lf 130852890460192) (lf 1482931) (lf 1482931)) (lf 8265145767599913156766) (lf 141304358969585) (lf 8265105198911463276568))) (node (node (node (lf 10134610055) (lf 1135043458961997944) (lf 10134610055) (lf 10134610055)) (lf 12819226783) (lf 876643) (lf 3211615)) (node (node (lf 2214797321) (lf 90169349832712) (lf 2214797321) (lf 2214797321)) (lf 7449731087) (lf 1859795) (lf 1116999920575774750)) (node (node (lf 8412526037914533249156) (lf 108864268763206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832853147) (lf 141304224653501) (lf 1117009268907638868)) (node (node (lf 1515687) (lf 999906882033008708) (lf 1515687) (lf 1515687)) (lf 141302345490653) (lf 9482770504547611443392) (lf 900825489194090526))) (node (node (node (lf 1171595) (lf 9372081028500401651824) (lf 1171595) (lf 1171595)) (lf 680003) (lf 1957999) (lf 3482023)) (node (node (lf 10537361549) (lf 103363220078600) (lf 10537361549) (lf 10537361549)) (lf 131956429406408) (lf 16980549845) (lf 1080971124227833896)) (node (node (lf 11342766217) (lf 1153030365654286406) (lf 11342766217) (lf 11342766217)) (lf 123709890977949) (lf 141304358887647) (lf 1144037463741677664)) (node (node (lf 8120639541) (lf 1062958376864497732) (lf 8120639541) (lf 8120639541)) (lf 195720855199812) (lf 3195163) (lf 9372080988917983051816)))) (node (node (node (node (lf 1335443) (lf 1135017070146060352) (lf 1335443) (lf 1335443)) (lf 1126004373065261234) (lf 9076870067985174806694) (lf 3522871)) (node (node (lf 10537345171) (lf 135804451127388) (lf 10537345171) (lf 10537345171)) (lf 8486430125394151096454) (lf 9372026984762097385646) (lf 3473791)) (node (node (lf 122608365592719) (lf 1152999579328708622) (lf 122608365592719) (lf 122608365592719)) (lf 6376054855) (lf 8389615675) (lf 109964048818240)) (node (node (lf 385065) (lf 9445732842930482954254) (lf 385065) (lf 385065)) (lf 123710025195735) (lf 70926889590849) (lf 900825488791437336))) (node (node (node (lf 1105927) (lf 1008923977697722454) (lf 1105927) (lf 1105927)) (lf 4362592287) (lf 16712081609) (lf 3195211)) (node (node (lf 954862087519223940) (lf 120958896988252) (lf 954862087519223940) (lf 954862087519223940)) (lf 1794243) (lf 111830139851395718072385586) (lf 1116999920441557020)) (node (node (lf 10625756967207516225560) (lf 122055186694176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8120868889) (lf 1711436586065756252) (lf 125357748936804)) (node (node (lf 1387172460663054386) (lf 15839232032) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 9371950412022486253726) (lf 141304358772929) (lf 9298167903037351002136))) (node (node (node (lf 13356032135) (lf 9150548947436481200212) (lf 13356032135) (lf 13356032135)) (lf 4362592289) (lf 16846266603) (lf 3342687)) (node (node (lf 32437673631771) (lf 990868892963012616) (lf 32437673631771) (lf 32437673631771)) (lf 1695887) (lf 8389599349) (lf 878297596123529256)) (node (node (lf 6912548903) (lf 130854501318766) (lf 6912548903) (lf 6912548903)) (lf 14698569883) (lf 139104664395965) (lf 1026938375871692886)) (node (node (lf 1466535) (lf 990900782289879110) (lf 1466535) (lf 1466535)) (lf 6913040483) (lf 3178761) (lf 1144024267119116318))) (node (node (node (lf 1215997190170861574) (lf 76974941724680) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1859779) (lf 69826438291503) (lf 3539315)) (node (node (lf 12684861581) (lf 999902480496836616) (lf 12684861581) (lf 12684861581)) (lf 14698586323) (lf 16443416757) (lf 878307492130979886)) (node (node (lf 12416524425) (lf 1153042460282191964) (lf 12416524425) (lf 12416524425)) (lf 123709890928797) (lf 9445881521099733975230) (lf 1117019164512288870)) (node (node (lf 8120639513) (lf 8781650085962545086532) (lf 8120639513) (lf 8120639513)) (lf 16443613413) (lf 3359007) (lf 954873083842953262))))) (node (node (node (node (node (lf 1106053) (lf 9150593962542034059310) (lf 1106053) (lf 1106053)) (lf 12953526441) (lf 15369543845) (lf 3326241)) (node (node (lf 11745353871) (lf 12013830284) (lf 11745353871) (lf 11745353871)) (lf 954873085387358340) (lf 140203907735783) (lf 3539321)) (node (node (lf 18144022454287) (lf 1062970467466051592) (lf 18144022454287) (lf 18144022454287)) (lf 5704933445) (lf 2040055) (lf 1080959577409585198)) (node (node (lf 385039) (lf 140753327194240) (lf 385039) (lf 385039)) (lf 1135030266232520860) (lf 70927023841393) (lf 1135039056821846128))) (node (node (node (lf 4630585349) (lf 9371954901322555981888) (lf 4630585349) (lf 4630585349)) (lf 139100906021045) (lf 16712081639) (lf 3547567)) (node (node (lf 12147990681) (lf 130853897338990) (lf 12147990681) (lf 12147990681)) (lf 13490512009) (lf 16175194349) (lf 954870333587488792)) (node (node (lf 999903581552427150) (lf 891797398010511386) (lf 999903581552427150) (lf 999903581552427150)) (lf 1108003719927611542) (lf 17114816747) (lf 1035935129564659776)) (node (node (lf 7583834159) (lf 1071960075742855194) (lf 7583834159) (lf 7583834159)) (lf 123710025162911) (lf 70926621089857) (lf 1008916277895102488))) (node (node (node (lf 4764852231) (lf 1135030264822464608) (lf 4764852231) (lf 4764852231)) (lf 12953575611) (lf 1117024664420122792) (lf 3277145)) (node (node (lf 10671562903) (lf 1153029268759904324) (lf 10671562903) (lf 10671562903)) (lf 1053962173398139018) (lf 2007219) (lf 783713205909569566)) (node (node (lf 1017911383462019235) (lf 108862658150470) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1794139) (lf 139105067180253) (lf 138551888470140)) (node (node (lf 12685058213) (lf 107764757332036) (lf 12685058213) (lf 12685058213)) (lf 6510338081) (lf 141304224555201) (lf 900815593455075356))) (node (node (node (lf 1188972293469052934) (lf 9298240000213807661152) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1153027620231151800) (lf 139104127639781) (lf 3408231)) (node (node (lf 8043618172539944263818) (lf 639585916024897544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14966972559) (lf 7852564533) (lf 109964250382376)) (node (node (lf 11745419399) (lf 129755526561860) (lf 11745419399) (lf 11745419399)) (lf 53332555767837) (lf 9445872513899808129212) (lf 1135024766928781398)) (node (node (lf 1368215) (lf 129757137567836) (lf 1368215) (lf 1368215)) (lf 15504007331) (lf 3162383) (lf 1080973873006903336)))) (node (node (node (node (lf 1138823) (lf 9298276001523035996206) (lf 1138823) (lf 1138823)) (lf 16711622825) (lf 13208400242012121219110) (lf 3391797)) (node (node (lf 1171593) (lf 135802840514628) (lf 1171593) (lf 1171593)) (lf 12027736550504854511682) (lf 140203773485231) (lf 3391869)) (node (node (lf 52228882915343) (lf 103363623616526) (lf 52228882915343) (lf 52228882915343)) (lf 14295916741) (lf 2039929) (lf 1144021519413788718)) (node (node (lf 7449468943) (lf 129753379094542) (lf 7449468943) (lf 7449468943)) (lf 69825498701911) (lf 70927023808609) (lf 1135043458626453624))) (node (node (node (lf 13221568645) (lf 9298276011418640646208) (lf 13221568645) (lf 13221568645)) (lf 1135012671898730676) (lf 15503794345) (lf 3260741)) (node (node (lf 14295670937) (lf 107764152565792) (lf 14295670937) (lf 14295670937)) (lf 13490495625) (lf 17248952557) (lf 1116999920173121560)) (node (node (lf 53330676293663) (lf 1071941383105658906) (lf 53330676293663) (lf 53330676293663)) (lf 8120885333) (lf 16846119099) (lf 1116999922857476160)) (node (node (lf 7583834153) (lf 120957285662752) (lf 7583834153) (lf 7583834153)) (lf 140202699612319) (lf 141304359002353) (lf 7896161310237346398232))) (node (node (node (lf 10134560903) (lf 1117024662405972080) (lf 10134560903) (lf 10134560903)) (lf 12819325103) (lf 1117024664285675688) (lf 3277149)) (node (node (lf 14429708439) (lf 639588122027474952) (lf 14429708439) (lf 14429708439)) (lf 5302181903) (lf 2056419) (lf 1008913529518686238)) (node (node (lf 810740302977712260) (lf 130852890706030) (lf 810740302977712260) (lf 810740302977712260)) (lf 14967087323) (lf 141304224719069) (lf 1008922874092453972)) (node (node (lf 93696104730989123072213014) (lf 129757137371228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313249) (lf 9482770506747171700960) (lf 1008916278163537948))) (node (node (node (lf 13490135177) (lf 9372081019704308629600) (lf 13490135177) (lf 13490135177)) (lf 140750441906360) (lf 138554573168874) (lf 3309935)) (node (node (lf 51129505521691) (lf 846761401468010504) (lf 51129505521691) (lf 51129505521691)) (lf 1843401) (lf 16712114389) (lf 1026927928699289640)) (node (node (lf 3825541129) (lf 999907978323411014) (lf 3825541129) (lf 3825541129)) (lf 12839366271999406669852) (lf 115457138711704186634747966) (lf 1117015865977405536)) (node (node (lf 4362543157) (lf 1153043563015045214) (lf 4362543157) (lf 4362543157)) (lf 1603345245797105732) (lf 3293455) (lf 9371954888128416448552)))) (node (node (node (node (lf 1204363) (lf 1008916280579457088) (lf 1204363) (lf 1204363)) (lf 105016045559963) (lf 16040911015) (lf 3359031)) (node (node (lf 1269907) (lf 120955675050035) (lf 1269907) (lf 1269907)) (lf 127008023044231) (lf 9372026984762366017710) (lf 3383707)) (node (node (lf 122606218076303) (lf 999877191997833230) (lf 122606218076303) (lf 122606218076303)) (lf 1098999269653364932) (lf 1153058410315284664) (lf 1135014320561684532)) (node (node (lf 130853629116558) (lf 129754989707278) (lf 130853629116558) (lf 130853629116558)) (lf 69825364418591) (lf 70927023611969) (lf 900815593186639896))) (node (node (node (lf 1351813) (lf 1080980472224153684) (lf 1351813) (lf 1351813)) (lf 1564735) (lf 16711983305) (lf 3260743)) (node (node (lf 954848893111255172) (lf 15839158436) (lf 954848893111255172) (lf 954848893111255172)) (lf 1695939) (lf 1007733) (lf 954848892238331932)) (node (node (lf 53330676293657) (lf 107761535320096) (lf 53330676293657) (lf 53330676293657)) (lf 8120885273) (lf 1711438235534573684) (lf 116561655914580)) (node (node (lf 1532083) (lf 107764756545568) (lf 1532083) (lf 1532083)) (lf 9371954918371161194654) (lf 141304358969569) (lf 9150548914451132366872))) (node (node (node (lf 11208351879) (lf 1144050658216755320) (lf 11208351879) (lf 11208351879)) (lf 17114325167) (lf 1007723) (lf 3244383)) (node (node (lf 10268893321) (lf 103363489366024) (lf 10268893321) (lf 10268893321)) (lf 1695943) (lf 1728691) (lf 1135014319085289502)) (node (node (lf 1026919682161262724) (lf 120958896668764) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14967070931) (lf 141304224522429) (lf 1135023663659057236)) (node (node (lf 1515671) (lf 129755526955076) (lf 1515671) (lf 1515671)) (lf 17248821471) (lf 9482761497348356702400) (lf 963880282023968798))) (node (node (node (lf 1269899) (lf 9372081032898448162936) (lf 1269899) (lf 1269899)) (lf 1614019) (lf 69826572574823) (lf 3359091)) (node (node (lf 12684861595) (lf 129753379045384) (lf 12684861595) (lf 12684861595)) (lf 5839167571) (lf 16980549813) (lf 1116999921246863400)) (node (node (lf 101716168319113) (lf 999920072951316572) (lf 101716168319113) (lf 101716168319113)) (lf 139103053766869) (lf 140203773386943) (lf 1080989267981631588)) (node (node (lf 4362543145) (lf 8781541999571487998020) (lf 4362543145) (lf 4362543145)) (lf 15906676963) (lf 3277083) (lf 900825490267832366)))) (node (node (node (node (lf 1597587) (lf 1144024269400817728) (lf 1597587) (lf 1597587)) (lf 9224227824150620029082) (lf 16175128805) (lf 3359035)) (node (node (lf 12147957907) (lf 122057804316766) (lf 12147957907) (lf 12147957907)) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 3539327)) (node (node (lf 855771350710796430) (lf 84671790841882) (lf 855771350710796430) (lf 855771350710796430)) (lf 122609976631495) (lf 17114833147) (lf 109964250579008)) (node (node (lf 532527) (lf 103364428038170) (lf 532527) (lf 532527)) (lf 140202833862875) (lf 70926889525345) (lf 8855301930079440338968))) (node (node (node (lf 1006706695) (lf 1080981571735781462) (lf 1006706695) (lf 1006706695)) (lf 8523358271) (lf 16712081577) (lf 3260747)) (node (node (lf 954862087519273092) (lf 999906881429028932) (lf 954862087519273092) (lf 954862087519273092)) (lf 1925315) (lf 2023669) (lf 1134992877333479452)) (node (node (lf 10625756967207516209176) (lf 15838838816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 8120967193) (lf 1711438235534524508) (lf 126457260564582)) (node (node (lf 169332575739954) (lf 130854501072928) (lf 169332575739954) (lf 169332575739954)) (lf 1843297) (lf 141304224751857) (lf 9298239960631389061144))) (node (node (node (lf 7305658333200028598407) (lf 9150593983432754987092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8657575969) (lf 16040943843) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 999876092217769992) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14966972615) (lf 8121131061) (lf 878300894658461736)) (node (node (lf 6912598055) (lf 140750105968768) (lf 6912598055) (lf 6912598055)) (lf 16846119067) (lf 139104127525053) (lf 1035945575126450262)) (node (node (lf 1466519) (lf 999907981544636486) (lf 1466519) (lf 1466519)) (lf 7181492323) (lf 3211529) (lf 900815594260381736))) (node (node (node (lf 1216014782356905990) (lf 135799082385416) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1613893) (lf 110620845065368920025317422) (lf 3252619)) (node (node (lf 14832345229) (lf 129754989658120) (lf 14832345229) (lf 14832345229)) (lf 14698602707) (lf 991351) (lf 109962840858670)) (node (node (lf 828755251310133384) (lf 129757271392350) (lf 828755251310133384) (lf 828755251310133384)) (lf 139103322218653) (lf 9445881518900173848766) (lf 1135033563021803622)) (node (node (lf 12953526453) (lf 1071986466840494148) (lf 12953526453) (lf 12953526453)) (lf 15906676933) (lf 3178785) (lf 1008916279371497518))))))
set_option maxRecDepth 524288 in
private def p16833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195631384d908ba0b1a31dc63b0ca901960b68064956300e4144467d85a62ac2102c2050a2d02fe04c8302817319f42ee4009817e002405c4ab588ce0b1a559c35d09b12a4e2ac85470c4e2a4c26c4ab1821e01fa557c55308d50a2e01d840905152ab62eb85d50a3e1602555c2530a561602525c3fd14952aa615d846c954f0bec19247af85aa1eba2efc5df05052a8e1a48aa28cb30e6c32c86368aa315442f6807e954b105414c4aa387820dba513c2e5144d2a862ee863305212a7e160849487d705141f54a9d86120a0a539c3490c7529c601f806294cb025c0724a55863a19fa3dac03f00fd0fee170829a87d70fec20883ea8f5f00fc514478d85c60164045469787721a46295825304391a3e0c68a1a8d17043c52a8689800a01fa342c415053919fe02382908cfb286433dc187143505f6015817c8cf30b9453946758a061e32336c5090f69144619f87ae881f140c207428384e20a0a140c27105010a16138828489ff13fc28845718a0215c22b7c5010add0a3e139828e852709cc14941bf836206fa148c273052119860db8a708cbf0b94532463d8d0a18f2310c6850cc117c631085f08c771a2c31d45fb8cbe17ea331c6750cc5194e34886788c8f1a4434745fd8d2e17f2322c66d0c8d190633f86448c6b19fc31a42f98d120be230dc6890c3518fe3448652897b19f425e463d8cf612f217cc64105f10ad631f82b48c7718f415a461b8c760ad20e7c61b039d296e03b80750241286e1678a1a942300bc1444a0b8a0e296a3c1c3010f05066628481988ad301dc2b440e780ee039a071c07701c503a603b80e881d701dc075429f84f20a7a14cc2790531281e03a8a10811701d404545798a1215e2110c1b70441160628485808af714242bd40e580ee0392181c27b060501e603980788aff14242bf466f8a16282a20ec50b08390a6e13c829a87d709f41f5428984ee0a220a3c1b9028d196e2868a0686471434191432b8a1a0caa192c50d06490ca628683288cb319b432c45df8c56177a313c3530c4d100e32d866e87f30fe420184d8809f013c02881ec862309dc18845e58c42179254dc0d5079a04fa50fc045151d18660e784bd143e18620a8c15900160542545c11303d9189e1a884d88c3b073c313861c8beb1a2c2fa46059516181251fc01d0175192e51f864a9533113c22683e108392a5e016817b02b10a1e13b8286952b24d449180ef12ad2a4e13d82c6952309dc01d828894bf01dc52f421f836e087a327c64f0cda18ba3fac34f07091fc6294857c8fdb1fc43f6858f0fe92a3e06a806294ef136453b827d058d19a634286688cf319e425e4a8d8026054a545c66d0bc50a2e13b828a95130f341b74a8785e60bbc40c4a8581aa019a034c109078e035409c406780d200040334a83941e0824540c1e304c929fe0638a0e94fb12ac17a4327876614340678326843b06dc10e4a7b896a0bd22f9c5f30d1217fa303c6210c0d29462868a5094f3086c2984a7788c2117c26c4a7583fe0992520ca41077129ce2bb83b894e3149410e4a6f84fa1362536c20904c929ae336860494d314341934a67869e0ee2532c34f0aea0f541dc4a6389ea158a530c077012e15a252fc09706b6039252ec50d0a120ef22fbc50d0a120eca2a8c66d0bed15162a2855109b128ee0dd81b9004505f60be80d900e10c4601c8311050d1e360ae840e8777083406d43b787760ae41db448b85760b041da448589161214163478381960c92398c50904a628ea2bec5090af91cb6398872d0f1a16843c1461f80fe018c2f3c5e70d1217722fcc2050169145e283851681e3187c34b85f901e1178633f85e09447141c5114a4f80ee01d45274a5b8422288a52cc24d0b7609b210ac1b301ba085252bc1b30429047e0eb81d3023d29561a6810f01bd294e0f1826c8c571a2c3154a5185f60c9a527c2550326079c08f46118d0a1842526c6970c3d292e1fb84d89493092c1364a4789a21592521c257093118561298a428bb3176430a41bd836206f23c3c5090a3e15e2398c7310b3a166439447318f0e169c39846098cea1822522c1d50325290e03b81b70a560882341c6850d05290628f8562824b183c34041218242078c0924a3f8d16180251ec4cf0ac118962ec86248cef093413645db8bb619dc25e460f8d22183a51dc52b0af9185e2ed8617039d199634b86648ce719d43394a39836e142429584d8839706d40e541998a3e15ea0cbc19703c206622b4c35501c9159e2b484c10acd09be28680c905f60c9210dc1b7043509ae13781d304d528de41388690b4e21b251ac82910e2162c439462d8cfe18b2321c62b0d16190a14ec27905391ed63da81e30afd28ce26084d1062d1ede06480da8f6b142419284d10af11ece3da87b30f6e0cb43dd47b58f5e1ed419787b08f5f0ccc19c87ae946319b43274a2f88b20b1a516c35709b128ae254845908d9182e345860a945306340404a2786b60b1a512c4b108d9288e2758516944308241364a1f8d2219e2319c6890c6528760e7860d0d2e185a50dc0470101285612c851f1429286634485e6942f1a242f9453986ca138c29c4a158a120eac2d8857c813b027405280229427142c0b181ec843f094c295821e94230ba40454a0f8412036a506c5090922282e0b4841c94130f741f84a0781920c92207c3dd081d) (ReplayFast.packedGroup 6 0x1afa52ac2cf14a91ece0158b4285f307743d9425584aa2cfa13ac27505f11dc611f877096330b6458c4ba385ce047412b808a9743032452843eb88be0faa3c1c50d0f052e7e15d846e973b071c0a84aef81da2bba5b9c0c7024d2c6e124819a95b300b40bd840109622cb4038844f07a60f6432d8211098a145a4afc55f12bd2b5e1a4839a8bdf032419085ee9487290c24a4a91806e2dca53ec4b308dd298607c8a6094230ab45084063808a018a4afc35501f60e2205cc0b912bd29be200815293e7130c27689eb883a1122481c2110a2d02e605c80911205270616b829a817302e44e049e3813e008a4edc373058d02e605c895e93330b1c203c27b14dd02e620389db004e02344cc803f017227cc56c87ae817302344cc803f13d6101c4ed802705b612ac17a82a513c602e454749ef85b629f24f5c40713b6009c4f789eb15222a744f186310bca287a4f7c40713b6009c1e989ef011a2664567c03f15ae2a3a548c2d701aa101c4ed83bf004e0c2454e86430c620c642f28a8f007a0bbc14d49f181fe025c1aa8acf1635101e5c989f085570aac2038a9084e709cc1a482cb0c352e6e1d5857c973300d45c24b97808a2ada5cac2ab16592e4e01c8b8585560ffc144464f85a6193a558c09701d50c46155831090c30bec191449d85562ac224bc49d0576125a092cb85024a21825c8c09701c52ade1658ab68927123c24982c6971f138428e8536971b139c0de4b8b82be11e42074b89838e055a341c68309fd2e1e27281bc970b137c0de41cb89ee072a55dc5c30416288a52bc51d14ad1dc62c585718a3615c23abc6c3035e1b42201c2d508051a1615286848e9f0b3c55d46bf8d7e1dc41b5874e8d7f1afc1b383690ead1afe35b83650d7d2e0e13c827b16bd2e062d68a2296ff17c432e4b0986922c225bec55d09b12dde1a782d916ed2dee10b819496eb2dd44b34b79870e0e14163855d0a960c345374b7787a60ee207ac0f500f12dd64eb8acb81fa2b2a24fc2bf093d2a36106817e8807100c0404a29857e008a2f7cac1062e02da240c0071519100e2f7840309010ace16b82a701bf014c14e40838bba2864514407d820e04ec30085ff0bea2864041807d0566001406f4b73838e053a5b8c0590d09297e07b8a5e960310045154abb808e28643198abb01012b0e52a8047158618e2148c045063a19641484ad3869603bc06f464f869218fc50c83c315a6042c01e8b0085070a0c327836c96df033c1924b6d880211ca58cc3d709660bd256ac34f07aa2c6202dc05b15a92dae08b80ea96d30b341484a3f806e28fc0ab4b6780de036a5b2c3d1027d09a612682688c1318240de4b63843a03a230cc3dd0c312d8602c82e305352a961708aa484d308241344b5f819229a25aec1e303a6036a5adc2eb05352d6601b80bb003a05525abc3190cff0b3c33f4b55820200225a9c3ab04b215fa5a8c1e104d92c565348b1506492d3e05680a100452d36192851080a3050c15e82c3005a01440114063804e018a5a5c55707151a2e50b8a1905a61a2a5a4c3f70c4d2bf6065802290c3137c57e485f8a16142424a485d80b60a7242dc03701691ece15e82c303be017c51d45118f66144442d83350662217a42dc85d06762182288c33d0a220cdc42d44118822189a5a3c2db095a0bd2344c68901bd0dc63278370968b0a0c327836e968703640e180b4968310c40a940e786b6039a291c5210a460b1a59fc087024d2cf6003801302ad2cee15480530d0915be28d856e8b5f16bc12b848d03312ce62c5823f04c12cde26084c5074a0c940f1857c966b121c2bf4b33847a0982242c4850af52cc622c846e965f147c2be4b2d89620bd2595c34f05ca0b1a594c2590b012c9e1818abe964b0aec24583b304b215ea591c45908d51826304861295ef2bdc5324b21869e2c5a58fc2c108d92c7601880ff00f12c6e07a8a64957b11cc236852115790ad6551834905692c662a98382962f0b9c1da4b1585be0a72589c35b024d2c460138a9c961f116424d4a5f822e297a586c03500f12c2e31d839a8c9b186c3264b09863a0e6a583c02706122a2432782828d0f18743434b0586962a22581c047059e01fa326c649151118b654486490c9a285c31680df00060a0a561c5f115a50abe1578ac296030e6c18c829a95ff06340414afd83ea13fa57dc1e703292be61c3838509ea148426c42538a56094c2bd4ad995b217aa57bc25101d12bd632385368c6f191431b42b594620ad2579c5f10ca12bc620185ee95130c2454443e782ca0f9c0a34aef820a2992576c0cf0651190e141864306852bae168861a95d30c0c26c4ae7861a2afa572c11b023a07b2180c30114d12b8e07c809701d12a8650f804505960c745504ae1858e03a4296821c95bf0d3c1c14add8292008a545c1d30245015e02a805703d9045608a8a8a95b71a441de45f38696041c06f85f302712b662f08a8e8aa30d2c083855101bd29ce53985e895af177450c8ad295ab01740f64ad385a6042c03f4ad18ab20c4c1c44a2788b201dc5134acf871203a4330c2510cc12b3610180da94e30354538468585c21a12565c03100f12b260198078958f1134234844a958b154c511420589e20812561c3ff14212b0605a84fd016d2afe22e8abd88b6136255dc293030a103424c4ab98c6a193255bc31d0521)) (q (ReplayFast.packedGroup 6 0x2fb434b406981de01a229fc3d305b20bd229dc191140d080610081ca896f14ec25b853e8e0f092c09346f38b2a21ba36dc2dd05e9068638386db03421bca383c1ab033a1c1a4e5c9bd146a30a441649c983aa079c06d42a3805e0a8c0298070937b15ac61549bb8b22309a4d2c09715ed071627481c484ab031c12a4301819e30e2065c0cb0601265e0808b78932b0ac456c495980ee2b8247fc2c115f123f629382c68f6f2fcc42345df8bbe275c15589ca8bbf256c2ef809111fd187e08383cd06120d2c5448b45142e19222efc5df13ce26f454787b68bbf024447f89bd004e03542ef830513e203fc04689a5132e041c30f82d30fea09422efc5df0f6f02344cb45df804e26f42ef8a708f6b025c57b80d88cf70f5c128465587ee1952128c959012223f433d89ed13920aac4ea825113ca02344d189948cf725643da89590cf602344ca467b93920aac4ea89bb13be09444f287b70cf526ee4e482ab13aa09444f282a516e2265454789ba9487290c0c94ad3892a290c3f849a38f5e1ede56985e88f6b024447e42a180720a82188c25f01710b2615d846a84a326ec12889a312b2024404688fd132a00fc083831113aa0b2460487b48593256407f8091011a265401882c905aa2fc44f682a5154a105461e87b695ff0b5457f4b6584be03545b2425184a22654046895884a3094447e809112b109461288bf1062227544dd802701aa2f1c30f425189020d5403b827905ae0b1c296821d04a2298261ec29910ba2a9a61dc27905ae0a942918a7b165a158a61cc3a7154d30de10280b4986b123412b857a986713cc51e840a9863135c5344c2f985228d4616cc29185930ae6178a35185230aa617c58d0b2a161c4174c2d8b4221da614c5a70b2230a2615c58d0b0a20aa614c59d10e9309e2c2858f104930960ef84d70649302660485ea984701840494c2186aa03e41c247e186be1f825dac2a705e9039e5da80e6983f045c1dc4a8f9622009c01f8a8e968f0f5c5a34c1d87a60d3c2af867f82020e1a32cc2d3063a196433f4b9f82ca008a5b1c20b09da172c28b41c583e606f20b9c50307ba07120a1cb9f0935036604b80d900ee133460d8a33005a013c5b180af01ae07b40b9814302aa008c27c840696c7025c5198ac1176e0c5c17e8b62899b12fc2664c1b89ae131c18b4b899712306c411859510d9306e2c985ab10612e262d385a50b1a209a1d4c03717110e7e1d4839f058d154601f81070aa2000c30f4c1989de145a171c05905c60a7260bc4c709ae06d40dd8317017930560ed81929107116459542a187fe0a8414448819102041c4414c118aaa11aa01dc03b18292a5e2008a96975303f403c489f83a2077c0da81bb1821220e08281b703762204441810b01d60d6c44f4b1383b6077c0db81bb01c62c4c5d44c15837206d42048156981f03ec6074c13820208c2608c0db0169303e1aa8ba8957b2af42ac84728cab0ff432a47e1812e08643f04c0d89f61362605c13915ae18fc2ff4b4987fa2d22604c5e1167d2c5e1ad8117162d301e2a98472980b0d6c08b80e49807045c5584c01812e1f825ffc52708c52ff61a4829097f713442b14bd781920ca2523c4c5148d20de41b87a9067a213a5bec55f17ad152e2a58b7c97f3130c2314bf7861a026405b49c180a60a9c4e04bf585820e225f9c8430b42205a3fac3d30fe92fc616782d313bd2a3e31885e5151d2fbe2af8470899b133418b4bd1849a126a142cbd105092fb607b8a6497d7142c283844c97d306d40dc814e97cf288c28b84ef07112f9615282d714f5198653084810cc22eea0ffc1b503fd15a607d8568979f0d841634aeb95d62f3a5e4cbc916212f8e0f0841c97c313442b0461f807e187a5efc509092d2f762f5863514a92f265e4862897b70f645a34bd98f520bcc3d34bd786aa03ec1c34bb7838e2eda53dc3d914f52eee07c8bba95bf0f4c56f439b85a20e6a5d9c35b17652d2e0808b4a822b04543c64bd584fa051401143c98792097c09e4bd389e6102a0ffc1ff03d92f461f6844e979f18a45884491891a12442234bcd8492099a5e5c24903292f263198b96978f04145304bc585f6196c05a4bc386962c1a5e0c24d0afd2efe2b6885295a718ac58847b78f0602f405b82030f6d194e0438496838b194c333867481b303640e2463b869a18ec1cd4a178006285c5694bbd862e02ea57dc1e315f50f562ba83d50ba9216e0da81b902a905de0dd81b50175025601580d7012a02da0b9c17702e607b23f0c0f701d118b60d4819f0fc107160e2885a882f0c241a580ef0c59093e1278194853f0b8c14f436f869603bc1b7417582ea105c2264bbb86aa0e221cdc109069a0e6a5dcc56d10592ede04b80f710b52c2e1a483c316152ac61ad8ab095c72be41634add84960992240c35515c505360a68adc80cb00f4032848081372ea4074809b157d2ed655881029767045c503801101d52ec6160846e853f142c2868059053d2ebe17d8316975b11ac160838295d70d242298aea975706d40db8232975306ec0db80e8974f12cc2394ba5812e03dc01b81c701792ace1af8ab29687288c2234235801a00840a741c183820542117c50d019e07b2070c22f01c208d22f7c0cb0bdd154607785508be703bc2f9429185960a42561c2cf15852cfe0138a8e824b07d409246bf81da) (ReplayFast.packedGroup 6 0x13b4409884b07e60844130881f06ca1fa426f80c7084e2134281815d0b9a200c0f881b1037a05ac3068061015a036a063c85306ca1fa41f9821104c2207c26f85cd018d14de30781bc89bf13c440983650fd207c4130881f09770284121436589e2204c26d81bf0c1a176433286950976098440f84ef107613ac42c85830b9621241b284b68977098440f83f3042213b4425843f085a214c4268b8b04da0924401426189da212c278881303de09845c643f389e2204c3d684eb10b22b8c130c6130bb2198c34a84ed109613bc41d84eb10b2136c1f883f309760c2429e405b90ae016c40988490a6e212419c8237815e20ea02dc8571092016c19c883a80b7215c40f8849067e1eb426f81fb037a183c311805b026a02a43e9405b903e16a40fd8b3304c21f7411b823b0472200c40a81b7010e291402d4537867e1eb2121c26b0416172413288530492031e0d28802815b030406382430c2d02862c185cb0b86212442c84e5015a1f4c11288150a3a028429b40ad89ca0da425b80a18d2618440de405b8e961d2419c833f066620ec3d688411742143406482fb015a028402d81ed173e2c52121c2430fb9295e1a7838681e303c452b448591fa121202bc05701152b8e0f98b8695c3082c52c4add8416145a343c68709fd2b66285816903d9047e08f8adc959b12540b4849a94ef0c341898a76897312cc23643f5895e301a1f9c3f309720fd2558c09112990a1e017828685070c2414141458a92156c1458409061e05141d44a6390ca219c2ce88209453129c5984a138c4e2b8a14cc50d0a160a624f1cafb064921be25882d7054a0bd2436c86d10de167441346558aaa2e9a161c35105860ae432a499f89ea0c5a2a6c5410a9a101a48fc5490ab6101a41cc52314c50eb61d68b6e8d7f057c23e840e8d770d6c07246b981f20d5453089a5024d0aa602982a900e1085628e82148d6f177c49f89b3006700cc5d44609813200dc08081c7061a02f2273c2d906ae0b1a1f0c4b107fa0f84237431f863e0f6a241c4e7123d0b4e169818d0ada120a2b2c05d08360a72273cacb133d11361388aea87c3152426c438b836208f450e8b8684af095c28f8b2f03321594441856283ff082c2e58c18834313bc48140d181a22bf20b8c6630c2505ae273860902e1053e16b8bb4828706dc0dd835b16d502ae4de8c2f1065029e25888b7096206e40da80ab086a029c0ab40ab837206d40a780a78066228a04fc2f3109101ae1e9834f0cfd00a650780a7038e00a4053806b028607fc0b584fb045208ac0578b4b0156027c35f86b6815709dc13e82bf081612bc514409f840601ac35d806f096a050c0ff80a70456173c35c844c8053029c114802900f101ae05381c7040605ac035826d03c227b2035c1b50406029c111822902d6027c0d080ab045607fc0a180af04da079452c838b09f60f840358839058a14c4203802300e61afe35f894887c302bc0da86b700d620e41628023052f14c420341a1840605ac04f80ab015e01b427d80a7045606d41368249034201ac0f081e513c627b4011414384061aec179814282cb0d6c600414384062d9c05381c7015602bc0b584fb14260f840a182870815050e0b5820302ca029c11584fb015e071c5f5826d0492284c1f0824d03c2027c05581b5028627b42378af5083a0a5c1624a2984ee11bc2054a1383fe11322e6c24904d9059605385bd0b9a098c0ff820301b601bc036806b02ca11324f1cb8313c507fe0ff85cb040907fe05381c7015e05ac21b822904560e2c56581ff1291278e13b827d15ea102a3e6c07901251f1e12685b904d9050e22c814286cf14a4516416b814e08a4055807902d507fe1b387cc82d71f1c05381c71299059605381c9013e02ac111822b036a142c56c81ff02ca20e41628531080e06840b542c5858a28a241cc2c3057a008a3e4c44f142611122f9c5f304d91f1e05387c9159a01ac11587c70d6a11c422d81c7028e278a3e4c203014e08ac23981e1096609b23e3c2c508e11ad615f847084830b641dc42158482085234ec393048a15c2339c6b30d6a008a24fc2b7093d129634e867309491aee03680da814f029c56686bb10721f2403787c68f9320e40538acd1562060403787c890732b841258ab101da2e44057883904d617342e38af701da02ac03c4af781da2a545fa846f0bbd20e60768ae104962ac4057826b17222bdc54a838b106b154c2ef4367906a0d9c1b58846906b20d41b48838828b051426c4af78406024406d4ae18406099235dc203049209920b3c24902ce07fa35bc6b70d751ae60b58ae08d6f1adc19c86b88fa3141c28485ce8f9f100422747cd8f9a1f441b287ce95eb11bc5d88b2695c3142412681fe95b30924285816903fd2ae60378a0e8fdf16143f7416b82ca05ac4f14ab18406091c1324295852a29a24f1c0ab13c528d655c8ab68cb3042c1e183490cb1123e246819489170b041de848b091e095c1eb857a945f042c57f43e387c6008a50bc5270af1281e25482f493e301d41748a2e8d032bd434049ed87c6051a4f3c3a715d9133e010814709aa133c1f48bce93cb1354261831693bf031c1d5812293af09e416b82c693ab1e0c011829701a20ca2302c06101b517ce0f081d302fd000e07785f3020e000c09c860514e126662a384650ab2266234bc35b1562))) (q (q (ReplayFast.packedGroup 6 0x1e4a2b1c2f30e55149627a827704f60c5a113c4f70a4a089c2b147dd80f2259a3e9c7d30b5616543ba453d8fba14f43b647dd8b5616a43c247d38f16165c3b6449f893e17ca3b5c27b04f21f4a393c2f30ed513ee2f982ed0cd1102e27d840a8e1b13bc18b46c184ee273235ec4eb0a3e15821c4c3f3057a003400f86c10712167435e81a1186d1c2e19887628e071e143c585850f111bf62c787848dbb09245e846b588ee27fa337c6ed033a1c0a0cfc19f0cdd1a56179860e8cdf09dc5ba463787561cc2308c249032a0754136460f8c1e18443ba85850ee518462c7859b0f25183e3c787910b121dba0cfc4b1033e10d22d7c1db04d910d615f846e833f10d40cf816d0b5e204c21a819f04ee06ac0ce8709116622d448f8bcc88d310f438f44358c1e11a40cf83f303561cac053816d0b5e06ac13b88b5123e10d435a460f833e05b413b89c70b5f00840068a6e893f1cbc2cd82f30e49122613e8279091219ba21ac435086610c433444698352067a220c4410f26165c3b944418b46162c3ba44358c2217ca217c49f0f1e16a43b94267801a007c05d41cd865e1d6a0cfc267033e13ac28382bf04fa09dc006827b00360adc00f8a23040a282c0e88a931779067e133819f057e073421785af08d910be1f9842f039a10d423486f708821d12234c5910df611043a54435857e11b20e6c42f04ce07341f984690c6e099c21783f304ee09ec284851f1496097c457442f84ce067c0e683f3057e09dc13d86e5102a10bc28485af0a3e11b420088b3149510be307872b08821c7a133c1cd07e610d413343e38f22162c3c74267839a0fcc37286f90d2a168437a843d0dcd067e0e683f304ee005415b819f0dca1b741f186f90fba16842d186f50dda129c5a9826687c707340cf86e50dba0f8c0d386f487c70fcc0e6819f07c6141c13b8021001a029c5a0891f138d0f8e36e86e504ee005415b86950dee16a42c885a70dda1bec37a8a15094e099e045870c833f07341f983e3033e1bf4133842f0265099e1f982670e1e142415f82b7123e076c05381990e1212642d3842d0e15099e2ca85910e1210fc385419f87c607341f982bf04ee0adc41d8267033e141c21f891f09360624461426784ee005415b850904ce247c04581871159067e13b860f033e1cac39a80a7094e10a448f872708fa2312133c2bf056e1424420891f094e12640ee8266908309640cc483b839a0fcc13b8015056e20ec217870d01162104425878f0b5216443b98b530f25212e1f9849f0b3a162c5a9879090830fcc399872f0b0a166c39a8b530e4910d621785f3088219a2217c2bf087e10e423543e387c609dc4e3426784fa0adc13c841d085e2c3c50a8b2c839b0734133843490770afc15b84a709321094235457f83ca09b221ac2bf08de10d435a4267839a081c13b8021001a15fc133822d045620ec0538469123e055c45a483b8abe0afc13b800d08da100441d8c17123d20ee13b88b4902b0afc21f843908d915fe0f281db0d41073613e82770042003413c857f102a20ec05384a708d2054c45a891f04ce078420e81cc907720ec37d857f07e61bd42c68abb0ded20ee40a857f04ee0034284824d04ce247c5f488b2902b15fc409c1d903a21a8648f826a8aff0fcc37c8813094e205437b85850b361bec376824d0afe0e943758a5904120cdc350481587e6204c15f843108e1204e37c86f50b32161c37b86fb1007082c3e3449f8b3a168c3b741cd8de209dc00a82b70492093412586dd0df6127c045847d03991fa60ce870a8fbb1be42c586fa8fa70e94191477d8a12147c203474983de2e1a386c189039904ce09986fc8d2b1a5437c468d8d1a1dfa34ac6e50b3a1bda346c77d0b3a1c9a334c71f0e8a16743a345f38be61e243c2859d0e551996332876f0ee616643b646658cca1e242d2878e8ccb167c2cd87848c6f183c3c585910f09183e30785950b4e1e42311c6230b2a16843c946238f16162c3c44611886e1d0a307c7350b1a1cba2f9c5f30e66166439745f38b4e16843c7453d8b4e1dba1f9c3f3057e261c29e846d0802254229ec3f30962261a272c74509bf0ccc39c44bb8d4a0cfc3a244b7949611aa0b1c1630839125e0d681a90e8610ec37a43e389620f8a207c2070be50fce05c800d17510f8e15f840108d90eee10280ba86d31d443aa836584f609e419f83330d4e2d7c3a641bf863a0f043ad414d804606fc0a6814684c7075c5294261958625b2121c637068508de2628bfa83e70e0c0598386839b061c4cd41bf84fa0f8a0c0c06d077505c61ee86690c7a0734207416b8a3e13ac2d6856282cf081c52c41338e1a167438540c786b60b9c60f40ad85fa0c5a050c20b014202b428b40a18b92028409988530416090c13287e90492200c216884d092e11e44df40a18b9621242e188590b06031c3d6820b0a0e098c05088130452088c3e9881506d212dc3468a4d042a06043ee8803036a0cec19a883b10820bec0678ad902ce2c52050c0c701421eb2099c5cb1092031c3d681330fa605ac1148813014307cc050416b8b96212406387ad025a1f74125820b04c9031e05680c7109205ac409802901922104196823682d705ac3f480ad0416145c0f884ba82d705ac0568adc82d7170c42c84e5087210b4425884d141205c40df40c78b96240a056c4db09e2) (ReplayFast.packedGroup 6 0x29c1b5877c83eb02bc014873b0e9606b42e283f30b1e2aec3a241ad80520adc17a40af8e8e028401480af056e16ec17a40af8e8e0284014873b0472139415b85c905e900a6179823f0e8a109c0d681fb03fa07d438f86a50e2202bc014873701920cbc39c41ad8e8a1d0c3a5858d07e606b438f85c70e8e137428d842d8d0213fa0d6c1ad0e85109e1798743085e08fc3a284270b7a06b438f442787e6169c38f82070ced08fe11f874b0b6e02842138746847f10bc107823f0e8e1704511423f85e610bc21687430e7e11dc05085870b961c7c11f84a50add10c6126877d03a209b2217c2f30e8606ac373442789d6102e3be83f183a22e021f1c1b509ee13621d6c2390a4a07c21c5c723065a1c821c4c53d0e4a1cbc2d2872a837b06f43e98724839b06c41b48b83067207321b5c4f509d606c21b3c723071e1cd21b2c2ed0df50cf60ec81e504c90cee19d85930b1a1dba19dc6fd0ed90cc6275877c84d316cc134432b8b1a16943ba41cf8656073c3c5432b88f611f43bd42ed85da0e4c36242ed871a0e3c10a86ea852f0e341c9838f0dae08543b3428784ee09ec27e831684cf09f413b840a847b09f413d81b5181908ee28385090ba106c61b481b1067a0cec3b741b18d5606c435741f184761aa40f886a6847708ec0f883350ea108ee3ad833b0e9907e611d81f90eb60cfc3b2423b8d561abc19986a884730af413d82b704f20c8c10fca69019e0ee210ac27b04f2033c19541f9866e0cd43b741f186620cb435540c38186028439940c1814203043c941ef87221da20e7c4790f01072623b8704838b0b0459240dd849a03720dec3bf102906c619c8364834309ec273418b8a120d9a079c59501e505ce2c4869c82cf0b6c503415f855a0a1a0aec2ff0759056e1708564814314cc05041338786302a098c1d516a104465f58a9881e7128461640f181de187a04dc2c10135028607983f3014203c4332860f02ce29640ea824d091e04443f486f68223166c33740f185de02843a283f305e616643a140a181420bbc060874b100603ca050c0f304160fcc06080a10f8e03c2050c0f301822b8421e80a081e7030c08880f301860bbc38f411187e6030c24f410f821e120a079c72507e6167c234872a81e31e2c2cf877481bb0afc15e81e5048e0a5a060c0c107e615ac06e86950e0503762c685870f1d03061f980dd018203cc0788131040a04cc38b84e916c604443a3413387e6030407980f10262138c2c380dd16c61d0c088c44308560442098c7590b0e1d4a088c3f302221de43c487170df21dfc0f884770cea14dc33341118a02161c28d87130eee1bd43bd81b103e20f740888b830ec60bdc2ed860d03790446182826681e703cc2c385890ed903ce3c485930ee5030621e874708620fcc2c48727087a0fcc2c480c10e7603c439b40c187e6162406e820b0a0209ec13c873b084e10fc39f86e702ba081438881b103e203cc39c8a691706279c06086a50d9607141228a1c81e707c4270851b05ee03cc2ec81bc81e70f74280866b097a1afc0d881b30e021c4438c8223179903762b580c307e61ccc22085870ac5030e1f9825b018615ac22082f30c45030e1f9825b018619a406183f3085e096c17685f28187030c1f980dd043e0bbc3a340f1801a007c0d08c1901e617e206ec0c3087a1d1a061c3f30b4603c4099811101ba03c4098815b02be0bb4244874b0ed630d426085190a56240c21f86e70e6e1cf435287390e321cfc0fb815d09c6030c28282f7036608e430c415f82b60fcc2d0827d04f2188c3a98777141a138c3bd83dd040a1c4c3a486130cc60fc20adc3f30b4213b448184310c461d4c356876b0e15044606e80f107e61684088815b0262057c0b9862305da1d2a0b9c3f30b420afc15b876b0c6e2d4c41d851905de05cc2108431093105ce23a87430dce1cdc39e87390e32121c27182f7036605cc39f415f888610fc3a1415b87e6168c0ad411181e20fcc2d1811102b70fcc099c21f087a1cea098c27704f613bc0798389062d044617980f107e6168431187090da61dac3b18505018a0fcc2d0874308861bd410281f702b60e2c38940f384ee09ec1be870c81e30fcc217825b09f503761f9859d04b6003400f80ed02be17cc21783e31026044405a86af158202dc0e481310e3608e406e86d504b20eac59a80f281bb09dc13d80dd01e20d8c18b411181da0fcc0af842f07c6204c12d85f30b3a09e442086d50252073c11e80af17421c5410a8765036207bc5c3871b0a0a0314306852b0e62185c2fe8c35071a04440c58132839f04a4076800d003e02f43aa81c906d61c6c11c80dd01e1057e076800d003e057c0d082050179057e076800d003e30da079c68d0476140c07683f3085e0f8c409825b0be6167413e827b06c60c4c51c871b036608e410a80af0d5e07e409880f101ba1b544258301091a1d9409980c302be073c2fd80f2842b03b4006801f0e2a02d40f78b870c1a293410a86d5108309644ef423b8a060fcc1f1842f04b617cc2ce827704f60c5c51984fd166e30d438a8765026606c40f78b870476057c3068617018a1b5441dc2591735110622087350e66162439248158fa61cd42c9872a843f087c3c485ab0ee5087e2d085a30ed9072613e827b043e072451c4813857a007c074863701c90f8e1f1859d0b22)) (q (ReplayFast.packedGroup 6 0x540cf82bf097101b600a819f057e01b453e80a100db01b40b68021015e2a44036816d015e08d4176819d092e06ac384872b049229d2057c2ed00da099c0d58015033e160c3c281250e2501b6014843b00da00540cf85830dee02bc13381f6815f02bc37c85df002a09dc460819f0b06003411a823d0a3204d437282290fb902be2068029002a0afc13b800d056e10cc1b5843b17d21bd405784950d6a1bea036c06d057e11bc050c015033e155413b88b911761532036c0150966067a00fc1cf0e12073c0e4870e8037150c20340158662006c17680db002a030c01484430bad006e00a833104f209ec00d8b5f01660bb41c580c1071e06bc036832d0ec5006e00a80db05da030c19885d3003e144c15f80a108d608ec006827b04f2006c42d88b68037101c2b9832303e2036c00a80c3003e144c13d82ed06620afc050846b04760af413b801b056e06f2060c33101b61be405086ef09c20304362801505da030c00f8513057e11ac2c182bd04fa09dc13d80290ba610ac51c81ad0de21b84375850307ba06cc28e85df171e1a4c31e82f70dd219fc18b40c181b60054061801f0a260afc05082ed08d608ec15e827704f6006c15b8279020a030419881b1064603f40d483390dd223340dec317132e177a07ec0fd0662030400a87210e4a02cc19a86a281fb005413d827903620c8c17680fc8363005406d82ed01860cc42e98105003e144c11d82bd04f60adc13c83b502e315cc53481df080d030606081b101b60054061801f0b6e09ec13c817107ae0c8a0b8c30b060e0c2400f82ed0142036c00a80c30b061d8c3b3875d0ed2140428d80290a6a10ac349875f08ee05c20d8c0c1060a036c00a80c3003e144c15f80a105da11ac11d82bd04f609e42e983830612232c2038573064603f63b18723035e1baa060c309060a0414198831901b60afc05082ed08d60af415b827907060ed4500831d140502ce06d80150186007c28982bd04ee09ec18b80a906620e1a00fc2ed003d02860508433005102861f1801e80db1d4c0d78720803f036c00a80c300520bbc2eb401585da036c0d880a1066200a40de85cf049a030415e800d056e007c13c80b3039a130427c80fd016a2e8403789c914fe0ed42c08021001a005415b815700da1f34248808a81fb0afc06d80c1039a13e42358331016606c405081bd0b9e0934006802102ae07e407e894c83f309e4536817714a207e20e6c0db01820cc40d880a1037a173c1268509057a09dc13d8279062e0e1c08080a90726101c2b9832303f106f60d880a10662030406d82bf057a09dc13d850709de16e41978317070e040407c839314f2101a0d8c3310182036c15f82bd0042003415b877303621e3c10581bd0f1200a460c842b088616e4059877f04721e4c1d98495086e055414b847713a106f6060820b0b9230620d8c0db06621dcc13d8279037a1d9c5af81b0837b0cc406d83330ee506c619f86b0835b09ec13c83b1064502ce15e80b3070e0a1a060c0c100520bbc0b940c18182036c2dc820b049a06b2060c331018200a20bbc1d71501037621b846a8183037406d80c105e2173c0bb823903e105de28380c1057e0af4006801f1572077c28984070a62088c11280bc81bb03740378a8281bb036c06082f10b9e082c006801f02ee02ec27880dd04c9036e0de802905de036c27a817384f609e40e6836903621dbc1968b5f0ec9036e0de802905de0bc413d827902e607ec3be81df03a229a415880db03f105ce0de802905620bbc0b985b3047207e455c8b5d065629b20b9c1bd00520bbc17883f3071208542188173037a00a417882ef07e60e2410a84f50aba09a20b9c1bd00520bbc17883f3042a142428f8173071208fc006801f0ace149411680bc837b2aec275840b037a0bb61788028837b0bb41f9833103790bb6176850704fa09ec15b85c10b7e155c2a283ad05e90bb61cb85c1056e16fc17a823f02d60af411c83b3088609441c7836706ca0bb40d7878a871f1db439281af0dd90bb61768367071e06bc3b1438b87161c921f1c43700510e5e11f816b07e60cc41cb423f847e0cc61778028847f0cc428f823f07e20e4211fc3e307e60cc4284802905e20e2411f86a087c7154c19885090b5a15542a68525117a0c241b4433187c615041988391056e12cc17a8553075b0ac40e881df01b60eb2198c3e3096607ec2aa8331084e0e4c2a64427867a07ea1f1c3f307c600a4178821487c70fcc1cbc02905e22aec0de439383a209921c8c50709d6101a134c26903610dae13e827717a50cee15e82b70ae60eca19cc6ed0dd60e44362433183ca076c2a6432f83b60372195c27d04f6077c0f58544847f07442d7421586761e44195878a83f70e242ea83f283df07ec3ba81ef0db107ee0fd86cf071e1b320fdc393072e1d6a0fbc6f7024a1b7a0fac2bd056e08e41d941ad84da030a0b9c27d04f60f8a036c06d151904d626e81fb085902be279877c805306b405380af005204d40b985b50662030a0b9c02902e61cea09ac71f0e761d2c09a81738e8a12ec39d827906721cdc5d084de826b165c1f985bf0e8e05cc34f86250d32191c28d8021001a005400f85390e6e07d459c8135026e19cc05486a483eb07dc21f86e682e71dc40b9838d071e1b2c10a8738815f00a415b80af03ea09342d98a2105ea) (ReplayFast.packedGroup 6 0xf642a98a7b107a0ae4430838285a70ac44a684b10a7e0f8c16b82b314f610344a882d312950f8e4a682b1096214fc1f142d3945e2bc4169439f84be0f4440b839f0ffd0f8e4a383dd12950f861e98a5680ff01fc1f089af006626e21f0c07f127506fe1e987f5037e295a03fcb1d12160f8449f84b100fe0b5c53d894309460f8a03fc4b10a7e24f416a8939008e295431c85f116062f1c03f43e3928611d429f8741127a0cc45df43e18562024a1eecbdd0d1d0f3e023868f080617ac2b5863516ae0eca16fc2df069e04d21dac4010ca90ebe0bd87ce875b0a7c44a439f8b9a075458d434386120d0a13ec0f704f906a60d48b0d01da2a6a1cbc35b02690e4e56589b687232b2c4e342e1882a0b84552885d06490e3e1aa80f903e10cde42783370f51090e5cb831d04850e2e3d6879708f61ea21c4caa905322af2119c4c3147903963c1832506ba039210ec52d0465086e10e852d043508ce297813481b3071c5d280f704fa03644f28ab3042e156c119427d838e09f2073c35b01cd0e1e17d838286e3008c26a814686d72b0405680b686d306244024367804e2b3a087c17b089101fe087807e855305ec154405f83be077402f815686cb175c12685ce866f0cdc41f433b80be008a19cc783178a02f219ac0d5078e0d0a0b1c44502c6113a199cb7f15ad085610a86f310490cc650b85790a5204d2197c18917962032196c45b083903ce5c480f3065a16a42cb8872865b03cc5c4882d0b1e20a2195c84f10a61614428427b9032168c428421b84f6086c03b8134822b0a7c08a42bd85722b4a15bc59f057908562d082b681fb0b9c10a403b807603f2014c61500510c561fb83e08627029c4cc42d389460b4a187c2bb091503060f481e5032603020bcc205144605e40a8405b908a205c2c8805a844718b411187e4860f2f5457442f79092211c2c2884485eb075412a428b8dba0a2a163c865058e219a0e0c20703810b0e2cf82c285db1fb42c4859b0fe50b9643488670b162082163c58510d10b0e2d285ab105d0afe53182bf10d6169c41242bf8b42167c2cc8822857b16ac2c98832856f161c2cf882685471fb43f787ea84b30964010429790da26ec435858b104503a604b8ab301d10a2e566819309350a1e32d83fa81e72e2451b88650b222082055c9bd0156272c0798599106109f604b80370f6a02f206dc30901b502062f3808084f714bc10e405d80ba095213cc03101e909de22b8455097909be30085ff0bea286434442578056095a00cc019099d0806100800884d3076c1c9410f8216043a133c04704cd05360fd814c8277097c1e7813a84cf2f7433e40998132025c1b0425780ee025c011425594861262129c86505de213a124c57507ae0ee207ec28b062a0c3c55f840901f908fe2af8472847b2b5411dc31315cd08be22e822e84730bfc191423586a604d20fdc2e503f508be1ac8134844706743fc421594be300c1ad811715b507ee1ac8461026903761748459094e217c06e41f98aea194c32f41f7869e0b9c09a41f5861e1f841fc41f1812e26940a241ef877208bc1d9414d85ca217c5168134801b00340a641cf801a2ad20e6c00d142507260068484837f003441c41bd801a276a068c00d01a106ce0068256836300344f841ad801a27520cfc00d144d066e006839e82e700342494171801a2d3a0abc00d14750556006852282a700345954145801a256209ac00d058d0276006809c8047003401140fd828a11c206ec00d094e27c41618b1e81b70dc414040c3895e2aba060c50b17bd02ce5728056815f27041598a1102be109413782a281430c644e0406d92be1982014c00d04a6220c3984021801a1fc447e857c803f048c02b401b875e1fc200ac075032d003601482f1002a067c03680af0b6e008400d8029057e09dc050800d09b6007a057c02905de008400d806d0052005415f827703ea028606e89fa8043006c05082bf08d609dc13c801513ea0e34006827b06460c740108766814300a421b806c804313843ae400d80520bbc00d806d005200540cf82bf04ee10dc21e851308d6007c4fd82bf00da00a421e801b086e11ac00a827704f2003418e89f4801b00540cf806d0a26141c01484370142003420385190856006c2c187670eb61d743af83c107ba14d41f786210d250036010801504ee003442d88b2803f02840368507002a067c19d801f080d02860368507002a067c13d8279064605c411c402180da110c014401f80da00a400a8277004200340da8443086e0554459401b80da00a400a819f057e09dc15b85ad0b7e17040fa82390856125400d81db03ba230c45f801f03de021c0cd401b80da00a42158015033e17042d6823903ea16fc283827d04f60e442a2801b0a8607c4050801f04aa07bc12840a1802a067c03685bf057e16b415b8029085612542e0823903ea09dc13c89f913ee06fc4fe406d814202bc0368015033e0cc425985d68143028403640af802a067c059806d0aaa154c2e3833d015e1532059c06d002a067c05985bb086902ce0148015033e0bc4060406d85da00a4036843b016501b603680290186108c3bd81ab0de1030e006802102a6005436040af84ee02ba060c2ef0b9d006e00a819f04ee09ec27a801b062d02be60d817280db01b405780b3802a09dc4e68021001a055c0e385de815f)))) (q (q (q (ReplayFast.packedGroup 6 0xd61b38a04801b003401a8003004a22a4453895d0076253a006c355006a01dc001802500f601b415d809701f2298401589a505ae0b6435c8b7303ce033405a800d17de03044f0406d86aa000c03b807b026a116c07c848114c20e3c0368ad116262df4186823b060228e40f589c102821ae201ac27900062e4c1f7800308b201dc16d813506aa0d741af819f00f600d404a8250806b00d4001845900ee0b6c09a819f0cb2056c4aa8355068e0b6c153864f00de19240768a8912a5056e001845900ee0b6c09a835506ba0d7c0cf807b012b03dc589845905b612a442f803f149630441ed403580062e4c1f7800308b201dc16d813506aa067c4bb800308b201dc16d813506aa00d459d815a806b000c22c807705b604d41aa819f00f602541304003806a07d40af8165042e00944f489a7079a02440018900842f09e40af4213804a25720facacb02bd02be012892f1302196434589730c9202bc0c6c92f160a25a20c1c97b01de24ba0b2cb1d02bd020e01280831301057e01a80251309042e083810b1351047e16d826b02ee047c256857507ae2d1c1db83b905fe0a5454f415b9586277209dc2db071d03c65618954806b00d42ef40c19586094201acacb00f6024c06082ad030600d459d892d12e2041c077834b059e1964137897f02762d1c4c340c1830603044b380f11259030625582b101ee01ec589818306c603044a6817b07d609f45d28ab309de101422741198c9604ea04ac2a702b60b6c14c89c1012e03dc58987b3012a05940f681190d7500d603d80f71626057c01a8a10830701ec0498979167625c4561812712fd059601582b31382142c20d85ef064a07b41ae89a4828b0c8c5eb8bf68143041c3e2405192562b0c493404f85b60d54607804f0142014204ac02b01ae02545608bae80df014c04b802b06ba0dac037828682830f4c1a7832716ed049e1e9803e81430f4c2fb4083958625ca033c1010c12152c1f0404f85b601dc1aa80f9012e298424089a5028a049c10c8b7303d629dc027800917760f64113405187a60b6c03b805080070354001405183f6013e1aa807714ee308201fc2b113dd00d625580c103e9009601f8091007e2b2c01a802511e900fe01a8025126600fc469804f126900fe49f8035804a00d45658051007e024447d403f80f600fa028c0350122020c18483cd00ce014401a8acb004a23ba028c279006b01ec00a8051010600941e6830900ce028401a88d11242013e0e38a96806b0144050808306c6063413f807b00ee025c07b8b1307de1ecc10b825706b6059401a86bb134a09f41098451020a2bfc2f4860b030622240a0804e842f020c1388453042d095e450803b1295085e16a8a73145d02861e6818d00a211d403d819707de0284128821709660bcc188826b0ff1085e16c833307ae06fc188839281430f3405041a984e21932050c3dd035202844aa40f585e602aa028c07b073e0144012839101ea024402840f580a200c401283cd01060c2403380f511e1014603d805106c60052028c07b002a020c1e6830900ce24b41cb8257010609fc03d80970bbe071c13e80f7174a1f845db87b306b60d740288b13099a279426c80d709ea07b410b8b910e0e08c21cbcab104af0094470404f809e095a199c2b11659020e041833317320094565809111f10cce041802517260ccc20088d902f62e744a9439384d6128c3fd433381062e4c4a241a985aa042c1998a2e8107009404181a9012224120d4c2ab0352020a1c8c091120d06a6048802511ed020e4b3807f85562532033c10706de2bcc57f403585b20e5a012c035004a01ec4d1807e806b020c012c025006a0e4c49b403587e200d45c282ab1366009616a802507e20e4456481a901aa1544033439187e200941c843cf8066177a0d4cacb01fe274a033cacb04f22682012c0670f5e17ac2f08a71004a2e12033c2ab07e203541e787af0bd617b42f08a6b00ce06a44e743f180c20fbe03d8092879f01ec1cfc363007d0c5625082f117b10c1e49583d7126106fe33d80b881b30b640df403b8076036216fc2cb16110af616082bc85a70b6c58742c982ae0c1a15cc315144902ce17380b2831f05542b0414f8a22032c05d40819496289201fcb1d002b01fc00a891505aa0ae4164818f055610042588963007e2374158817b089e020458c8977145e17ac31a8a5512da053c2e08b6c81031004258817b0562113c1028a96807f00fc0408b3e859300544bc408385aa020a15cc0151291020e01f808284c309844bb401580fe0b4c00a8092855325d45508982805b02ac05c401585620054154802d05710aa600a8918805b0b5c4e08053132900561588015080212c40bd87cf047e00b423a8197096206340d7c8010fbe06bc3fb402d896209ac2e182c914f500561cf82b3082600b415489c105ae0ac423a818d002a196c2688351032e118c09a807714b60fba00ac413081a0b5c1e9853f002a12840c682d508ea0b7c228847f0ce217c457f810517fe299a1cfc2b1073e25c41ee897e873f00540c68475069e0b641e9853f026a29ec2508451079e0e7c4ba43ef8d8e0f8e08583e2802b11d400a818d0dfd0b4e169809287c7041c495408381062cfa169c07f05a6243215cc4b10a7e245c1e3847512260c7415c891d04be128c2b688191782214a15cc4b10a7e) (ReplayFast.packedGroup 6 0xd6c08b824880bf030404688d280bb0e34146831d00be0172041c2dd00ea0cc203cc46b084202aa03bc2e7045d01a60468031806201e40768acb163a09e403b8091010601a406740998f3a205c09687d480e701cc03a80028123024404acacb018501de5658b99012901a65e180da80a30d2c0d44049804e0f34024400f86de192c0344003814201dc0018b010169000e23a800f00a201dc15584b1015a065c1848189184602bc0bd82b1075e000c1e681af0ffa07fc3ff403f85e20bcc422401589522c8a007c363002a02d425580a108b200fc22c82db019a000c00780d701f2026409083c7069a042418e829101a202bc158802b020205143eb40f9824e024a025c0f700110126588830901aa18c432185e506322cfc01e829a800b0c74165830907820d24314862f0c6618fc3228a31156e0a3c16f839906820d0c1b680050092012c122851b09ba07f413982750c3a0f7c25e40f180ea07da06fc3a716b5000e001890a81b7000c4c540d780062422068c003121d033e0018992819b000c48940c3800623a2060c00311cd02d6001891a815f000c46740ad80062442050c003123102660018916812b000c4c840838006263203ec00311d501ee001899c80ef000c48640718006263a037c0cb06e229a2036c011000e02d2035c1170d2d00e641b833710c20e3452880cf109e1ea43ed81fd067e210c1d28853048a00e426d84f5065621442b886830d3500e643083a507460e74427874114a2079c0ef886105f6143429f8317007204d40688289157e27b40a4818f10220cac092405f86522f5c191886103ae131428b883680bb1d84198886280a7155c035405180062452027c003009e023c0488914809f2374001808d11d900ee01d8134808f168c424403b838a00cc1d9403589a20d64019821f076500ce1ac8527026900be26a8463034100962518bb8803313d405640178b1a206a006c4c517c1000e0128003001a25044da8033137d003600680191732005a00cc00d00060aac4d9401787de00340178b850122005a006c003001a006458089aa8033000c4e1800d8006006401d807305b6116409a8347001a00d4254807b008e2c44314874f007e26b2023c0030032024401d807305b6116409a8347001a00d4479403f85b6105402e8684801b00340018b01135d00ee00186b6806b12a422c8ac908da2cc407683ed0a66036a00cc003126e005c254845900f6061c0498003001a24ec18482db05622cec49c82cf008e1d3c50d86290bd60a0431a83ed052624cc206810e802f000c49f400d963a0094001894100f60034049400f80ee0d5409a400d801a000c24181271676000c49e82671271003603d807706aa0b6c09a8459009e04ea001c0031726003c012800d002e0064565890113b22a3c01289e88033003c0128969001e005c006803a802f2c7400b800f00063074109400d8122005c007800d000612c41588b190a7e00940c1892f12f6262408381190319005e007801701220094565890113b22a3c58e8034802f0fbc00780830006003400782b10056005c16b80df00a627043c18019004a060c057897a803326541f382c51449005e001800f002e21bc041401780060034007807b0242024c20084b100560bac012810b00f6065c04182b101be0f9c21280950da21b1c0d286c2801f000c5158003007e059c00c800f08b20b6c254885f00f6005c0398031026a07ec0d082a505f2292a01fc0190006003c16d845900f600fc00b8073006204d40fd81a105f228ac22c82db0952217c525403f8032000c16d84a908b2005c039819b082a125200cc003145601ec001800f002e00c4028801902ce00fc16d845900e604d4254800d084610dc24a852906c20bf417f85111392095201fc07300be0b6c22c81350952217c5a4846b01861564037401980060b6c22c801700e604d4018800f0952003403d803f07b601445808a290b6215041698acd0132064c00c81e30675014600182db08b2005c0398135054a0b8417f8aa4807f0b6c22c8073026a00c4254885f01fe06f41a88353113e12da00bc07b0126003e0488003055e01440368003001a01ec060803f056202840078a950206047c18887ca801f0b6c158803f071a00ac22c84a910be01ec00b80ed14560fdc1fe80cd02ea03c4007825502fa109403880d700fa15dc0f688810d9101f61df82db0952116403d82d30516061403e84a901f103c625484590336053460a82d2802f28ac0158c1705b60ac422c84a910be01ec1fb83fd019a05340ba8017001e09543d9842500e2035c0f686dd01e21aca07cc0f904be0c1a07cc6e303561ca2078c6c902521c72050c2db095211641d083ab026a293c169407d820e1d5c03e405180da03c41588b3b001a040c54a807b0242028402840f180da000c22c803f07b6155453e406d824e000c254806d007e0dfc598406d800601ec006812100da03e40784051801a0142078c0f104a103e603d8121054e2f6c135831107c61f52036c0f9020e00fc2af84a908b211ac16d885f07b20ac41fb83fd00da189c364813481f32cec02840cd85b612a422c83fd08420bd428b40c185b60f5c1998092812b27040d682b280df217c09a805f08220af2036c1b5036e07440ed826d0461003613c800c806b009401a89f8801b01ec0068092807700944bd8a8f11c5)) (q (ReplayFast.packedGroup 6 0x3ec25683d4803b059c0a8400b869e0f4c0c980f10236021403983e9028e002c0a9823d0389002e1e9834f00e6002c00e819300ba056408c840502e9057e08580c9023502a60bf83d3069e0164039809d011e017607883e903720d3c1e98193020e0174017846302be14840548ade835709a40bf80f104d60cf411e895a82ff01c44ab807f152a254c0bf893483530824302417f960e0d2c4914165960e01c2030c1d503a60652015c06102fd00060158000809b013400040758b0601d2007c3c1001d030625880c080770f4c01d411982320592088c9f3022102d628480b481d7041c0f7409383be03aa018c031012500d6083803480af077c02b41a38b5a1af200cc377003106860818a7a833f040c596419b823212520cbc107076500ce08380328327041c2fb4191820e29720c7c65f069e054c0838a40831b00c40008027012a040c58886310bca287c4a380b1854a0122051c925126e03bc4b14023854a0164081829d07020de40a481f30852107c0a880a301620f9c011418784760e0a0c2c3e511fd060e3ce87ad0b221eaa05fc2c1017e2afa00fcab3003d01f60ef8c3080e701cc03e408380e60962001c08300050146039805081a3034400140398072000a012c0250005030603980c081e303c4001407780e601dc00140cf819e000a01dc073007500d60398034806701cc019406f80e601ba0bec073031d036603980d882f701cc1984115822a000a0bac0730591037606e800281fb03f4001417383f2000a010c073004102ce059800282e301cc549416780e6073a0b2c07314ed057e03981cc82bb01cc0e4415b80e606f20abc0730341055603981b282a706c4001414d80e630ea0a4c6db0005051629d8002828701cc0cd414185c6000a09dcc03000504d60398bd4825b2d840014129853e000a093c78d000504965d18002824301cc0b9411f80e6055a08ec07302a9046e59080028117022c001405580aa000a08cc2e90005045e0398134809b0134001402380e6008a089c1170005043e08e80028217046c0014085810a000a043c087000502260448002820f0b9c001410385ba000a02cc059000501fe04a849d07fe01fa07fc29701fe166c2c785a9106503fe07f85970b4621da07fc82f0b1220c2075cafb00ad017e001808702d2017a074c93b179224da06fc96f124e24e408480de81cf000c1d688a1111e2f2444e40e392a609444ab8bc912a9037e06f892681430e3449b81090786028206fc93912da105c4b0401f803e000a06bc1d71515033603985810a4e08d2065c32b019621642c688548197161c2cc8856818f0afc16180c70b46166c41440c7858620ac2d488708187085417240b595562e4407484c11651015e00181d703c6044c02b404b8386012a050c96517fa2582048c003022e0b8c3c68419049d0236046808f819a000a046c003011a06441ad811705ce023c06580eb14be086a047c073000602341ad811705ce05cc1de408d8006045c173808b002230140468055000e2ecc3c680a1011e02440cf80d7015e086c01286910ace03f45ae82f314a202ec102802c815f297c00140a180e6000c1ad8143022e0b9c1e98b7702a62c5c33c817308be2ecc0508102815b157c04fc4b116d902761e9886e805f01cc268802e80e301c40014095811a000a038c08f000100c6047800380e200c4001407d813a05c41c2407180060f3c038407581561cb4010406b83461f9a02fcb7b01c501762608bf88003000404a88e080a30874110404f85e2027a01fc03f04a5009608b80c70d22039a000c00110de0a942588095000601645b8805f11c600941eb80df11ca1e3412f84a30c222062012c09500020a940018b7111c60b8c20c8b61063212c402f807310de0efc16b82a111be01f40128a7b11ba013c184827105a2025422882c10c76234415a8aef1615013e1528b7116c2275c0ae82ff13c61e32012c09511be238c02f88e50cda097c251856d065e009201cc07505ba04d2002c4590659000625880950006236c43e887905ba017c02e88dd079a00e446f8349009e2e5403e8309000a014454e8533000228d41b6404f812a236c01c805d096203fa01cc0950006017c43d887f00e612c403b804f05de0f5c472825f00d6238c25180af04c6283c0568b6d007203042078b630416116c2248be304d902be2588818815b098c5078abb007101ae0398095000601dc43d887f00d5013e0398095000601dc43d887f009e238c035c4590342292c515404f812a236c02e800305ba2e5403e82cd00d6013a02ec0950006017c43d84b101ba238c02e88df07a602b42a980b480bb025443d800301ba238c02f84b1078e017406180ae80bb0254471800305ba0bbc1ec88e5094615b402e40ff812a0f6c028855511ad0256046809481bf0bbc06f403b85b20d3c01d8035005e03fa081c34f05b217dc3fa82fb11fd03fe534814103c615ea07dc237070d03e605385d681b713ac2b040d7848e089410d407b80f602344c140d185ba01d4160830f00660ef2067c2dd00ea0c4c1c140cd80b21a12061c553015901f603e808d11b103060d084b681271b6c04940ad815a0234028cb6d11a9013e027805f015a023446880ef08a6014205ac8e507a202be02f88e504be128c23a88210c220da2049c031012502b601880ae814303ec10d409185ba) (ReplayFast.packedGroup 6 0x19e13585470af6019601180b880c70bbc1608001030d017e4a183d91275017601383cb0505015e49f8057126602b449a405780ae24e401b893d00fe03a202bc93f011e12c44a08037127a113449d89351266157c5b640378032120c013893f001624cc25883b5015a2db44a1893b0a660f2c1a58282803302bc00540018032015c053800102920254152807d0236021408f8037110d006605380570002052400c8437012a01741fa802e8033015c000809500ba07440ed801904ca155c0808baa8033029c000809500e201740e881df0c0a076c26b85d7155a17545a681d100ae077c038860503b606dc0da807f02060e0400c848100da0484091808a80bb074405384d3098e076c2be851704da03cc455400180e2029c02b83d903b60f4c0e881df04da131c28b81b50376040c02e88b100ea0dfc1bd800080bb01fc02b83d903b60f4c269857d00ba009c0e881df0c0a09b42638517184a035402f807b15422324177812c80bf0bbc0c1405d83a2077c30281db04da131c28b80a7115e231c06a825f0f461e7c2c687a080af01fc60d809500e2017402b81d103be18143d280d51109015e02e8071012a01fc60d82ef03a2077c3028057110a03543d8405d80fe025444c83091119015e44c83cd1109000600480bd0c0a0002029c9ad135626bc5e489b0807b047406d402f812a1adc03f8967005e25e42ef803b125a02bc007403b869603bc0b2402f8d6e01c4017897f00fe259c0138aa112e2177c4a68037038e040419c803c805f1adc4a688a30bbe015c01780f107a6229401d82a5029206840a089870852107c0c2825f07a2054411488168077014c01d4057929a229445185df07d6019a025c0c9009308443024043808602643ca812f0f4d010e0698099026e04ac3ec4025804a1eda020c1af008201ac40c4041834a069c3f1402584f616ac2cf881c80470bc417780f2801f01c403f80d50046009412f800f0092038c013818d16220aa41da86310bca018c4b8400f80fe010c00780a3004a010c00780ed00fe254c12f896b04b601c407380408087008c03881030161010604b807f111a040c152808f096a04b40a0896900be106402b8115154e012c0c08189035d00960128041007b0a9409640258046009403880d500fe039c0248271004e0c240c68b110c8600dc314862f0c62141453585e5027a04fc59f8063150a041406280ed007a010c06f896f1122224c0b7809714ca0d24086831b072a04d4559861b0c3a136c13b4049804a01c406a807f12ca003c4b080a304860c1403240418046009403880d500fe01041948bd704722bb4430804905de1ec4184800f00ca028a024c02300e2035403f879d0f4a05dc1848bed0146003a020c783184a008c038807f01ce040c152808f028201244b48419001e03b4051895300be024c08a8189154e01bc025402380e20354012807f12ee258c0138aa112da0a94096805d00460bcc18a8817019206a2011c05d00e2009403f8963112e226c4bb8027154225b4047897b054a04b418c80411252050420980d501ce01cc01180ed027e1804301862b0bc21904542834502da143c142402392f6226403880b500ee05dc01180e5010e0e2a03bc1030f3a196c17f81f080e704b43c1897b02822264038810301ee017c05a809307160624037c1a90fed0176038802500fe258c44b889b12ee009c550896d011e25ec152812d0632010449481410832104c3c1889901aa096c12f897d12ae12d407b805f016a04541c58189041a06ba020c0d502120e6c32b865d0bc219043038b3f150a0cd41a2813d07920104021816f06160974343400f80fe25944b18071001e2494050805d011e0b444b44065928a2e94071405d81aa01fc0508109054a04cc18c812c801f003c182807f12a62e944a2400f80fe25944b1802500e20354081824312c20164551800f0ca2249430380970272254c08282a5011e03dc045805f028100d60ca808a804b0f341e389768017002c09d800b006a0d6c0898191011a0e3408386910126009407e83d705e60bbc10d826b0122074c53484c5148e145c05581be808b112c1788446806b002c089869116ed008e0bb81a8801705fc1a783d30326002c01181d703be078c0f380b301d6048457d400b82fe0d3c1e9819301e2002c01a8adf00ca177a01ac34f07a6065c022816a801705fc00581ab006a177c022c0f1069e0f4c0cb852702a6154c0e2403587a614442ef80f1069e0f4c0cb85270326054c11d80f90389008e0bf83d3006a01740228adf07c2008c528404582fe01c403f8953004e002c0d58045070220d41a783d3032603c406c8065911608ea022c319069e0f4c0c981070fea03b42ef815315aa033c2ac8167017203cc04e8155076225540458045000e053c0e580650bba178c3198a6b16d22d944a0405d87a6017456f8a23158a153c0a685bf034229a42158173005d017660c8be514a100d62ef81d303aa07440bf834f07a6064c07881ab020e01dc0a98195047608f404e8adf019e15ec00281670062007422180f301710076111844702f224cc1e880b8801705fc1a783d3032603c403881ab015200d40af8605030207440ea81d3040608440058a5116be2b7c26284d5003a02145bb818f033208f4231401d87a6057c52887f5014a2b7c5af834f020e01cc037801d00ba))) (q (q (ReplayFast.packedGroup 6 0x78c0f3810b0069007601780070b06007423284670042288c00b80110046113a010c007020e160c116822b14921734045860500d9007600081570571006e52485cd0115005e00180070b06142428f819903b6005c26a84c30ac2116c15c40178b06001c0cc81e10f0e049402c841d0a12076c0e9851f020e004400b855b09b2062c0ab816708ca001c2c18b42802f000c03f80070b0630cc0d180448023001c2c180110f0e066409281e103a600ac02640118036083c008801d0962008c04a807100ca097c40c8017103d007e0018029025a0c7c26c401d812a253200dc071002200ac0f381e903ba07840b0802f000e160c2ad84b10036119c51180230f91006e08182b9022e13541ab801e8023160c1038131005601c2003c0070022081c2c1813100e200ac04f802e802301c404a801100c900560bd81250041004612f802f0962001c008843908e5004606382ef150e20742cc881a800f01c400a8007003a006c063858302060bc4018817b0042078c0e9810f0c0a0042018c4ab018d006e001858300360f6c17782f3074a050c0688040803b03d407f4015804a0054019803905de09041ab82c1076e00c42c18263052a29a40cd801c807300cc0188007019500ce2c18103049a0084514802e80630bc41798007006200cc17b40318206160c12684ab00410096001809500e2003c032401d8c22049a00ac01505e6005400d800705de032a00dc0890b060eac04140158b0629241048007002a0074018801b010e00942cf859b033a202a012c087067e203c0d288708037092c044858305e200cc00d8024806700cc2c4859b10ad00ce42a858f10b100c60438031108e202417881a510cd00c60438031100e069401f40318b0a1664018804f058d00c62cc858304960224043801b004a067440240258b06057200ec087003a06743cc401d849602240438583003a1f042d2858f0f7e1f0c00d815c803b166c0ce879a802b160c125800700ea006c04480390042116401740078066001c00a8a8704be00c200ac015003a001c25584370049005600e8015005d00460218030800f00740388583041601dc52481450022001c1058263009500ce00e84a10002141c2c1802f002a054c22c842103360af401980c0803b000c024804705e60bbc00e81d303c201c42c183db021e018c02c8127024a173403c809500e201fc12f8037806e26aa024c01d03a6160c60c81e300e20814024851709da2d62023c01d008e160c308824b0206022c003801100e2074c0f1804b983206a41dd4047803a074c03881030b06012c03e8046809700740e980710206160c03d804b00fb05ec0928c190022001c0f18205009202ea03dc2f10062097c1e88816806302540328070803b040c2c1807700420074018804789420adc061403180960bc4023881d0062207a023c047108e165c42c40478b16011a03cc2ef150e20742c3881e803b0bcc177858300ee01e428b84ed089200740b48194803b160c03b801c80f3018400e4021804200cc2bd4077841609b203ac2ed054501be001899e80d30f2c00183d1078a2712033c003097e13242b0405183b215fa025c04b0186168c2cb88748097030c4168589105500c62c48816805b0254032402988260502001c003005d007617982ef0081000e258807f003a01a400183d900e2052403280ad054a25140138947154230744a540038006007403480ad12a1000e00e80690abe160c038806507a2000c102802d0062030c0148c1280630bbc018402d8006160c03782ef00cd000e00e806900e201941e880d50b06157c0018263035201bc17787bd0f7216643dd40038b0600742af80c701560f4c0168002806301d4025801d0abe01bc2c1853f020600b40bd80ab040a01c4018860518322d52018c50700620004081801d0abe074c28a806100ee022c008856900a208c41be837506062afc01c407783a614fc00e855f01c2048a031c0630a2d01d6025812d003a157c03785830a7e040c016817b015601c40eb81e70a2e02b4031c02b0221012e29f802d0206012c1948aed00aa2bec045404b80e200742af806f0b0614fc081802d02f602ac025850d040a0504031807880df000406e806e80e70c94096406f806201bc5b185830a7e040c00e855f02f6032a037c23f0039019e00e855f086e082c60c8bac80c7000400e823b16a900b600080dc803b0074000806f00020074016850700c60f6403381a080c700b42838001003a018c23983fd08422d2428b81410072075c194823b017d018e0168507003a10dc031846a80df0f4c078834f15be064c11d406b83aa083c002844880cf10dc235823b1759019603f8057126d007601680650aa609ac01880950002288c221842b01ba10dc030801c80cb019c1e9837302a60dfc2ac8553020600e40b3845b005a288c0ea81d3041e086c032812705de27aa033c37302a60dfc2a9806117ce00b2032c1d90136035a016c065020600040cf853f01ba019c160845b005a0dec0b3837f089e058c1c4812d06421e0c0c08201147e052c05b402d80ca068400080dd0a7e000c135802c80cf040c0ad846e80cb040c00080dd00ca0f642a987d106ca173c066823d01e10196177826b00ca031c05c4065800203740338001012a01ac06e810303ca05c4032800b142d0196135806480d7132c26a83f71579) (ReplayFast.packedGroup 4 0x156c2a485831602100408184b1144a116c002817902c6008c00a801307510016094801e800300bc001800100fe02544a280070a6601c40a9834700ba2522000c0710006001c002855b0a92004400b8029012a01fc0008583003e003c0294005800600842c1807f000e30cc0818017002205f42758045000a008c1528131083900160018011002e0004004858300fe001c6198005020605f42758045003a00842c1841d0262006a00ec059001a006e034805a801b040c00d40098006160c03f80071866040c0be84eb008a008400681d703aa01cc20e40058006040c003858305de00aa000c003002e00440038583020e01fc014801d000230cc00482a5000a00ae179803d089d0016001807f000e160c000800d0022005c014801d1866002403782a5012a019412f8003000e041c2c1817d09ee0f4440b822d00090026001802103aa041c0038583083a00f4022400584120022000c007000a004400b80290a920004233810702ce0d5c04040058022005c014801d000a082c003855b0a92025403f858300c2007c01582ef04460f4401b402b896201ac512401f80020a9400f886e800b004400b8029003a075402284b1144a113c15280048053001c2c1850b0a0e01440338023158d006e2c1801a8043000c003858304650076083801d00aa)) (q (ReplayFast.packedGroup 2 0x25f44b18027154225dc00583b5129100260018009012a25b2004c00100060a94437809500be25f458c800e800f0254003807f0006259c0078056800f000c03f809512ce015c4bc8019007624b2002c0030016003a000c001012a002c0124001805e00042008007000a08ac00081c1167a0032002c001000e) (q (ReplayFast.packedGroup 1 0x18c42f28a8502da00140c6840117390006000802d000a0ed403f8944800301fc000896a8007002404a807f0006015c4b14009800201fc0018009012a) (ReplayFast.packedGroup 0 0x388007012a00b400180011622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16833 : (runProg 6 (evenMask 217) (s16833,get4 s16833 0) p16833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5547 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1422 91),(R Z7784 u54 54),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2580 116),Z3470⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6030 u6 6),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R (R Z1733 u36 36) u38 38),Z2830,Z3859⟩,⟨⟨(R u74 Z716 74),(R Z6837 u30 30),(R u74 Z716 74),(R u74 Z716 74)⟩,(R u121 Z2106 121),(R u57 (R u27 Z3012 27) 57),(R Z4384 u36 36)⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R Z7029 u6 6),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,Z2374,Z3263,Z4708⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5734,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1499 u85 85),(R u116 Z2675 116),Z3613⟩,⟨⟨(R u74 Z489 74),(R Z6084 u6 6),(R u74 Z489 74),(R u74 Z489 74)⟩,(R u116 Z1847 116),Z2859,Z4060⟩,⟨⟨(R Z772 u80 80),(R (R Z6918 u6 6) u18 18),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2211,(R u121 Z3136 121),Z4520⟩,⟨⟨(R u24 (R u22 Z1205 22) 24),(R Z7343 u30 30),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,Z2412,Z3279,Z5009⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5767 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z1565 27),(R u116 Z2692 116),Z3697⟩,⟨⟨Z512,(R Z6560 u54 54),Z512,Z512⟩,(R u101 Z1901 101),(R u121 Z2931 121),Z4184⟩,⟨⟨Z830,(R (R Z6944 u6 6) u80 80),Z830,Z830⟩,(R u44 (R Z2244 u36 36) 44),Z3186,(R Z4574 u36 36)⟩,⟨⟨Z1344,(R (R Z7443 u30 30) u80 80),Z1344,Z1344⟩,(R u44 Z2436 44),Z3302,Z5054⟩⟩,⟨⟨⟨Z141,Z5820,Z141,Z141⟩,(R Z1629 u30 30),(R u101 Z2740 101),Z3778⟩,⟨⟨Z647,(R (R Z6728 u6 6) u54 54),Z647,Z647⟩,(R u101 Z1996 101),(R u57 Z2951 57),Z4268⟩,⟨⟨(R u91 Z967 91),(R Z6992 u6 6),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2325,Z3205,Z4634⟩,⟨⟨(R u91 Z1387 91),(R Z7703 u30 30),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3353,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5570,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1426 91),Z2586,Z3512⟩,⟨⟨(R u72 Z335 72),(R (R Z6048 u6 6) u18 18),(R u72 Z335 72),(R u72 Z335 72)⟩,(R Z1761 u102 102),Z2839,Z3866⟩,⟨⟨Z728,(R Z6885 u6 6),Z728,Z728⟩,(R u44 Z2128 44),(R u121 (R u91 Z3038 91) 121),Z4408⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z7036 u6 6),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R Z2380 u102 102),Z3267,Z4716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5747,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1538,(R u116 Z2680 116),Z3632⟩,⟨⟨(R u74 Z498 74),(R Z6096 u6 6),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u116 Z1854 116),(R u104 Z2888 104),Z4092⟩,⟨⟨Z780,(R Z6926 u6 6),Z780,Z780⟩,(R Z2221 u108 108),(R u121 Z3143 121),Z4538⟩,⟨⟨(R u24 (R u22 Z1212 22) 24),Z7390,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,Z2416,Z3283,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5773 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1584 91),(R u116 Z2696 116),Z3742⟩,⟨⟨(R u91 Z548 91),Z6598,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1958,(R u121 Z2935 121),(R Z4214 u36 36)⟩,⟨⟨Z918,(R (R Z6953 u6 6) u18 18),Z918,Z918⟩,(R u37 Z2278 37),Z3193,(R Z4586 u36 36)⟩,⟨⟨(R u74 Z1352 74),(R (R Z7517 u18 18) u30 30),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2445,Z3308,(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5849,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R Z1655 u80 80),Z2790,Z3787⟩,⟨⟨Z669,(R Z6737 u30 30),Z669,Z669⟩,(R u101 Z2000 101),(R u57 Z2956 57),Z4280⟩,⟨⟨(R u91 Z980 91),(R Z6999 u6 6),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2345,Z3210,Z4648⟩,⟨⟨(R u91 Z1391 91),(R Z7721 u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2532 121),Z3384,(R Z5381 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5613 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1430 91),(R u116 Z2621 116),Z3566⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z6065 u6 6),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,(R Z1787 u36 36),Z2850,Z3875⟩,⟨⟨Z749,(R Z6891 u6 6),Z749,Z749⟩,(R u74 Z2161 74),(R Z3074 u52 52),(R Z4432 u36 36)⟩,⟨⟨Z1194,(R Z7118 u30 30),Z1194,Z1194⟩,Z2389,Z3271,Z4728⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5751,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1549,(R u116 Z2684 116),Z3641⟩,⟨⟨(R u74 Z503 74),(R Z6346 u80 80),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z2897 104) 116),Z4116⟩,⟨⟨Z789,(R Z6931 u6 6),Z789,Z789⟩,(R u44 Z2227 44),Z3155,Z4546⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7406 u18 18) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2427,Z3293,Z5022⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5784 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1591 91),Z2700,Z3749⟩,⟨⟨(R u91 Z558 91),(R Z6715 u6 6),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u37 Z1972 37),(R u121 Z2940 121),Z4238⟩,⟨⟨(R Z931 u86 86),(R (R Z6958 u6 6) u18 18),(R Z931 u86 86),(R Z931 u86 86)⟩,(R u101 Z2307 101),Z3197,Z4596⟩,⟨⟨(R u91 Z1378 91),(R Z7559 u18 18),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2454 44),Z3312,(R Z5155 u36 36)⟩⟩,⟨⟨⟨Z191,Z5869,Z191,Z191⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2804 u86 86) u102 102),Z3825⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z6776 u54 54),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,(R u104 (R u72 Z2056 72) 104),(R u121 Z2976 121),Z4296⟩,⟨⟨(R (R Z1013 u18 18) u52 52),(R (R Z7006 u6 6) u54 54),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,(R Z2354 u38 38),Z3234,Z4666⟩,⟨⟨(R u27 Z1396 27),(R (R Z7731 u30 30) u54 54),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R (R Z2563 u18 18) u52 52) u54 54),Z3390,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5713 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1483,(R u116 Z2630 116),Z3574⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6078 u6 6),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1812,Z2855,Z3882⟩,⟨⟨Z766,(R (R Z6898 u6 6) u54 54),Z766,Z766⟩,Z2170,Z3105,(R Z4476 u36 36)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z7127 u30 30),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2403,Z3275,Z4972⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5759 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u27 Z1554 27),(R u116 Z2688 116),Z3651⟩,⟨⟨(R u74 Z508 74),(R Z6494 u30 30),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u101 Z1895 101),(R u57 Z2916 57),Z4162⟩,⟨⟨(R Z799 u8 8),(R (R Z6937 u6 6) u80 80),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u44 Z2235 44),(R Z3181 u30 30),(R Z4560 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7438 u30 30) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2432,Z3297,Z5038⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5788 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1598 91),(R u101 Z2729 101),Z3754⟩,⟨⟨(R u74 Z605 74),(R Z6721 u6 6),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u104 (R u101 Z1986 101) 104),(R u121 Z2945 121),Z4252⟩,⟨⟨(R Z935 u86 86),(R (R Z6987 u6 6) u30 30),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u101 Z2316 101),Z3201,Z4616⟩,⟨⟨(R u91 Z1382 91),(R Z7695 u30 30),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u104 Z2475 104),Z3339,(R Z5270 u36 36)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5953 u6 6),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u101 (R u65 Z1698 65) 101),Z2813,Z3835⟩,⟨⟨(R u74 Z704 74),(R Z6829 u30 30),(R u74 Z704 74),(R u74 Z704 74)⟩,Z2086,(R u121 Z2980 121),Z4308⟩,⟨⟨(R u116 Z1030 116),(R (R Z7024 u6 6) u54 54),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2362,Z3258,Z4688⟩,⟨⟨(R u27 Z1400 27),Z7757,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2570 116),Z3451,Z5535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5550 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1423 91),(R Z7834 u54 54),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2581 116),Z3471⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6038 u6 6),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R (R Z1734 u36 36) u38 38),Z2831,Z3860⟩,⟨⟨(R Z721 u80 80),(R Z6838 u30 30),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2112,(R u57 (R u27 Z3014 27) 57),Z4396⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7030 u6 6),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2376 u102 102),Z3264,Z4710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5735,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1527,(R u116 Z2676 116),Z3615⟩,⟨⟨(R u74 Z492 74),(R (R Z6090 u6 6) u54 54),(R u74 Z492 74),(R u74 Z492 74)⟩,Z1848,(R u24 Z2868 24),Z4080⟩,⟨⟨(R Z773 u80 80),(R (R Z6921 u6 6) u30 30),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z2217 u108 108),(R u121 Z3137 121),Z4524⟩,⟨⟨(R u24 Z1206 24),(R Z7348 u30 30),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2413,Z3280,Z5011⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5770 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z1570 27),(R u116 Z2693 116),Z3726⟩,⟨⟨(R u27 Z522 27),Z6562,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u101 Z1902 101),(R u121 Z2932 121),Z4190⟩,⟨⟨(R u65 Z859 65),(R (R Z6945 u6 6) u80 80),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 (R Z2245 u36 36) 44),Z3187,(R Z4576 u36 36)⟩,⟨⟨(R u74 Z1345 74),(R (R Z7450 u54 54) u80 80),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2439,Z3303,Z5056⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5834,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1636,(R Z2748 u85 85),Z3780⟩,⟨⟨Z665,(R Z6729 u6 6),Z665,Z665⟩,(R u101 Z1997 101),(R u57 Z2952 57),Z4270⟩,⟨⟨(R u91 Z971 91),(R Z6995 u6 6),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2329,Z3206,Z4636⟩,⟨⟨(R u91 Z1388 91),(R Z7704 u30 30),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2523 121),Z3355,(R Z5363 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5581,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1427 91),Z2592,Z3519⟩,⟨⟨Z352,(R (R Z6058 u6 6) u30 30),Z352,Z352⟩,(R Z1763 u102 102),Z2840,Z3868⟩,⟨⟨Z733,(R (R Z6886 u6 6) u80 80),Z733,Z733⟩,(R u44 Z2131 44),(R u121 (R u91 Z3040 91) 121),Z4412⟩,⟨⟨(R u24 Z1154 24),(R Z7057 u30 30),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R Z2381 u102 102),Z3268,Z4720⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5748,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1539,(R u116 Z2681 116),Z3633⟩,⟨⟨(R u74 Z499 74),(R Z6098 u6 6),(R u74 Z499 74),(R u74 Z499 74)⟩,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z2891 104) 116),Z4096⟩,⟨⟨Z783,(R Z6927 u6 6),Z783,Z783⟩,Z2222,(R u121 Z3144 121),Z4540⟩,⟨⟨(R u24 (R u22 Z1214 22) 24),(R (R Z7401 u18 18) u80 80),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,Z2418,Z3284,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5778 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1585 91),(R u116 Z2697 116),Z3743⟩,⟨⟨(R u91 Z554 91),(R Z6662 u54 54),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 Z1969 37),(R u121 Z2936 121),(R Z4216 u36 36)⟩,⟨⟨Z923,(R (R Z6954 u6 6) u18 18),Z923,Z923⟩,(R u37 Z2285 37),Z3194,(R Z4588 u36 36)⟩,⟨⟨Z1355,(R (R (R Z7519 u18 18) u30 30) u54 54),Z1355,Z1355⟩,(R u44 Z2447 44),Z3309,(R Z5138 u36 36)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5850,(R u72 Z172 72),(R u72 Z172 72)⟩,(R (R Z1656 u80 80) u88 88),(R Z2800 u102 102),Z3792⟩,⟨⟨Z670,Z6738,Z670,Z670⟩,(R u104 (R u72 Z2046 72) 104),(R u121 Z2973 121),Z4284⟩,⟨⟨(R u91 Z982 91),(R Z7000 u6 6),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2348,Z3211,Z4652⟩,⟨⟨(R u91 Z1392 91),(R Z7722 u30 30),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2537,Z3385,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5616 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1447,(R u116 Z2623 116),Z3568⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z6066 u6 6),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,(R Z1788 u36 36),Z2852,Z3876⟩,⟨⟨Z761,(R Z6892 u6 6),Z761,Z761⟩,(R u74 Z2162 74),(R u116 Z3089 116),Z4456⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z7122 u30 30),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2392,Z3272,Z4732⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1551 u86 86),(R u116 Z2685 116),Z3642⟩,⟨⟨(R u74 Z504 74),(R Z6362 u18 18),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u37 Z1879 37),(R u104 Z2899 104),(R Z4150 u36 36)⟩,⟨⟨Z790,(R (R (R Z6932 u6 6) u18 18) u80 80),Z790,Z790⟩,(R u44 Z2229 44),Z3158,Z4548⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7408 u18 18) u54 54) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2429,Z3294,Z5026⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5785 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1592 91),(R u37 (R u21 Z2716 21) 37),Z3750⟩,⟨⟨Z565,(R (R Z6716 u6 6) u80 80),Z565,Z565⟩,(R u37 Z1973 37),(R u121 Z2941 121),Z4240⟩,⟨⟨(R Z932 u86 86),(R (R Z6982 u6 6) u30 30),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u101 Z2310 101),Z3198,Z4608⟩,⟨⟨(R u91 Z1379 91),(R Z7691 u30 30),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u104 Z2463 104),Z3314,(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5870,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2805 u86 86) u102 102),Z3829⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u30 30),(R (R Z6779 u18 18) u80 80),(R (R (R Z697 u6 6) u10 10) u30 30),(R (R (R Z697 u6 6) u10 10) u30 30)⟩,(R u104 (R u72 Z2057 72) 104),(R u121 Z2977 121),Z4298⟩,⟨⟨Z1018,(R Z7007 u6 6),Z1018,Z1018⟩,Z2358,Z3240,Z4668⟩,⟨⟨(R u27 Z1397 27),(R Z7732 u30 30),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R (R Z2564 u18 18) u52 52) u54 54),Z3441,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5714 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1494 u85 85),Z2639,Z3578⟩,⟨⟨(R u65 Z450 65),(R Z6079 u6 6),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1813,Z2856,Z3883⟩,⟨⟨Z768,(R Z6899 u6 6),Z768,Z768⟩,(R u44 Z2171 44),(R u57 Z3106 57),Z4504⟩,⟨⟨(R Z1199 u88 88),Z7135,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2404,Z3276,Z4976⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5760 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z1558 27),(R u116 Z2689 116),Z3661⟩,⟨⟨(R u74 Z509 74),(R Z6496 u30 30),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u101 Z1896 101),(R u57 Z2923 57),Z4178⟩,⟨⟨(R Z801 u8 8),(R (R Z6940 u6 6) u80 80),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u44 Z2236 44),(R (R Z3182 u30 30) u54 54),(R Z4564 u36 36)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7439 u30 30) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2433,Z3299,Z5039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5789,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1606,(R u101 Z2732 101),Z3756⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6722 u6 6),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u104 (R u101 Z1987 101) 104),Z2946,Z4258⟩,⟨⟨(R u27 Z941 27),(R (R (R Z6989 u6 6) u30 30) u54 54),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2317 101),Z3202,Z4624⟩,⟨⟨(R u91 Z1383 91),(R Z7696 u30 30),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2484 u80 80) u108 108),Z3341,(R Z5273 u36 36)⟩⟩,⟨⟨⟨Z300,(R Z5954 u6 6),Z300,Z300⟩,(R u101 (R u65 Z1703 65) 101),Z2815,Z3837⟩,⟨⟨Z707,(R Z6833 u30 30),Z707,Z707⟩,(R u121 Z2093 121),(R u121 Z2981 121),Z4312⟩,⟨⟨(R u116 Z1031 116),(R Z7025 u6 6),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2367,Z3259,Z4696⟩,⟨⟨(R u27 Z1401 27),(R Z7760 u54 54),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2571 116),Z3456,Z5538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1424 91),Z7835,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2582 116),Z3472⟩,⟨⟨(R u72 Z331 72),(R (R Z6042 u6 6) u80 80),(R u72 Z331 72),(R u72 Z331 72)⟩,(R (R Z1735 u36 36) u38 38),Z2834,Z3861⟩,⟨⟨Z724,(R Z6845 u54 54),Z724,Z724⟩,Z2117,(R u57 (R u27 Z3015 27) 57),Z4404⟩,⟨⟨Z1148,(R (R Z7034 u6 6) u54 54),Z1148,Z1148⟩,(R Z2377 u102 102),Z3265,Z4712⟩⟩,⟨⟨⟨Z35,Z5736,Z35,Z35⟩,Z1529,(R u116 Z2677 116),Z3619⟩,⟨⟨(R u74 Z496 74),(R (R Z6092 u6 6) u54 54),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u116 (R u104 Z1850 104) 116),(R (R (R Z2880 u40 40) u52 52) u54 54),(R Z4084 u36 36)⟩,⟨⟨(R Z774 u80 80),(R Z6922 u6 6),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2219 u108 108),(R u121 Z3138 121),Z4528⟩,⟨⟨(R u24 Z1208 24),(R (R Z7350 u30 30) u54 54),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2414,Z3281,(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5771 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1572 27),(R u116 Z2694 116),Z3727⟩,⟨⟨(R u27 Z531 27),Z6564,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u101 Z1903 101),(R u121 Z2933 121),Z4192⟩,⟨⟨(R u65 Z866 65),(R (R Z6949 u6 6) u18 18),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 (R Z2248 u36 36) 44),Z3188,(R Z4580 u36 36)⟩,⟨⟨(R u74 Z1347 74),(R Z7474 u80 80),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u44 Z2441 44),Z3305,(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5847,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R (R Z1653 u80 80) u88 88),Z2781,Z3784⟩,⟨⟨Z666,(R Z6730 u6 6),Z666,Z666⟩,(R u101 Z1998 101),(R u57 Z2953 57),Z4272⟩,⟨⟨(R u91 Z977 91),(R Z6996 u6 6),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2341,Z3207,Z4640⟩,⟨⟨(R u91 Z1389 91),(R Z7718 u30 30),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2525 121),Z3359,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5583,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1428 91),Z2594,Z3563⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z6062 u6 6),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,Z1765,Z2841,Z3873⟩,⟨⟨Z734,(R (R Z6887 u6 6) u18 18),Z734,Z734⟩,(R u74 Z2150 74),(R u121 (R u91 Z3041 91) 121),Z4416⟩,⟨⟨(R u24 Z1158 24),(R (R Z7071 u30 30) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2382,Z3269,Z4722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1542,(R u116 Z2682 116),Z3635⟩,⟨⟨(R u74 Z500 74),Z6130,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u104 Z1857 104),(R u104 Z2893 104),Z4108⟩,⟨⟨Z784,(R (R Z6929 u6 6) u54 54),Z784,Z784⟩,(R u44 Z2224 44),(R u121 Z3149 121),Z4542⟩,⟨⟨(R u24 (R u22 Z1216 22) 24),(R (R Z7402 u18 18) u80 80),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,Z2421,Z3291,(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5782 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1586 91),(R u116 Z2698 116),Z3745⟩,⟨⟨(R u91 Z555 91),(R Z6678 u54 54),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 Z1970 37),(R u121 Z2937 121),Z4224⟩,⟨⟨Z929,(R (R (R Z6956 u6 6) u18 18) u54 54),Z929,Z929⟩,(R u37 Z2291 37),Z3195,Z4592⟩,⟨⟨(R u27 Z1368 27),(R (R Z7528 u18 18) u54 54),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u44 Z2448 44),Z3310,(R Z5148 u36 36)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5851,(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R Z1657 u80 80) u88 88),(R (R Z2802 u86 86) u102 102),Z3823⟩,⟨⟨Z671,Z6742,Z671,Z671⟩,(R u104 Z2054 104),(R u121 Z2974 121),Z4288⟩,⟨⟨Z989,(R Z7003 u6 6),Z989,Z989⟩,(R Z2350 u38 38),Z3219,Z4660⟩,⟨⟨(R u91 Z1393 91),(R Z7725 u30 30),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2541,Z3386,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5671 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1470 u30 30),(R u116 Z2626 116),Z3570⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6068 u6 6),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1799,Z2853,Z3879⟩,⟨⟨Z764,(R Z6895 u6 6),Z764,Z764⟩,(R u74 Z2163 74),(R u116 Z3093 116),Z4460⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z7123 u30 30),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2400,Z3273,(R Z4927 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5754 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1552 u86 86),(R u116 Z2686 116),Z3645⟩,⟨⟨(R u74 Z506 74),(R Z6364 u18 18),(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u116 (R u104 Z2902 104) 116),(R Z4152 u36 36)⟩,⟨⟨Z793,(R (R (R Z6935 u6 6) u30 30) u80 80),Z793,Z793⟩,(R u44 Z2230 44),(R Z3179 u54 54),Z4552⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7409 u18 18) u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2430,Z3295,Z5029⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5786 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1596 91),(R u37 (R u21 Z2719 21) 37),Z3752⟩,⟨⟨(R u44 Z583 44),(R (R Z6717 u6 6) u18 18),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u37 Z1974 37),(R u121 Z2942 121),Z4244⟩,⟨⟨Z933,(R (R Z6983 u6 6) u30 30),Z933,Z933⟩,(R u101 Z2311 101),Z3199,Z4612⟩,⟨⟨(R u91 Z1380 91),(R Z7692 u30 30),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2464,Z3315,(R Z5258 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5871,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u37 (R u1 Z1677 1) 37),Z2806,Z3830⟩,⟨⟨(R u74 Z702 74),(R (R Z6782 u30 30) u80 80),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u104 (R Z2058 u102 102) 104),(R u121 Z2978 121),Z4300⟩,⟨⟨(R u116 Z1025 116),(R Z7008 u6 6),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2359,Z3245,Z4672⟩,⟨⟨(R u27 Z1398 27),(R Z7738 u54 54),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R (R Z2567 u18 18) u52 52) u54 54),Z3443,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5715 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1495 u85 85),Z2646,Z3579⟩,⟨⟨(R u74 Z486 74),(R Z6080 u6 6),(R u74 Z486 74),(R u74 Z486 74)⟩,Z1814,Z2857,Z3884⟩,⟨⟨Z770,(R Z6900 u6 6),Z770,Z770⟩,(R u44 Z2175 44),(R u57 Z3112 57),(R Z4514 u36 36)⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),Z7166,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,Z2409,Z3277,(R Z5002 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5761 u36 36),Z88,Z88⟩,(R u27 Z1559 27),(R u116 Z2690 116),Z3663⟩,⟨⟨(R u74 Z510 74),(R Z6510 u30 30),(R u74 Z510 74),(R u74 Z510 74)⟩,(R u101 Z1898 101),(R u57 Z2929 57),Z4180⟩,⟨⟨(R Z802 u8 8),(R (R Z6941 u6 6) u80 80),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u44 Z2239 44),(R (R Z3183 u30 30) u54 54),(R Z4568 u36 36)⟩,⟨⟨(R (R Z1330 u10 10) u30 30),(R (R (R Z7441 u30 30) u54 54) u80 80),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2434,Z3300,Z5040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5793,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u24 Z1614 24),(R u101 Z2734 101),Z3757⟩,⟨⟨Z621,(R Z6725 u6 6),Z621,Z621⟩,(R u104 (R u101 Z1988 101) 104),(R u57 Z2947 57),Z4260⟩,⟨⟨(R u27 Z945 27),(R (R Z6990 u6 6) u30 30),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2320 101),Z3203,Z4628⟩,⟨⟨(R u91 Z1384 91),(R Z7699 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2490 57),Z3351,(R Z5276 u36 36)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5955 u6 6),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u101 (R u65 Z1704 65) 101),Z2824,Z3841⟩,⟨⟨(R u74 Z714 74),(R Z6834 u30 30),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u121 Z2096 121),(R u121 Z2982 121),Z4380⟩,⟨⟨(R u116 Z1035 116),(R Z7026 u6 6),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2368,Z3260,Z4700⟩,⟨⟨(R u27 Z1404 27),Z7761,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2578 116),Z3460,(R Z5542 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5569,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1425 91),(R u116 Z2583 116),Z3475⟩,⟨⟨(R u72 Z334 72),(R (R Z6046 u6 6) u18 18),(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1760 u102 102),Z2837,Z3864⟩,⟨⟨Z726,(R Z6871 u54 54),Z726,Z726⟩,(R u44 Z2119 44),(R u121 (R u91 Z3029 91) 121),Z4406⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R (R Z7035 u6 6) u54 54),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R Z2379 u102 102),Z3266,Z4714⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5737,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1533,(R u116 Z2678 116),Z3620⟩,⟨⟨(R u74 Z497 74),(R Z6094 u6 6),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u104 Z1851 104),(R u116 Z2886 116),Z4088⟩,⟨⟨(R Z775 u80 80),(R Z6923 u6 6),(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z2220 u108 108),(R u121 Z3142 121),Z4536⟩,⟨⟨(R u24 Z1210 24),(R Z7351 u30 30),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2415,Z3282,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5772 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1580 91),(R u116 Z2695 116),Z3729⟩,⟨⟨(R u91 Z544 91),Z6566,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u101 Z1904 101) u102 102),(R u121 Z2934 121),Z4198⟩,⟨⟨(R Z878 u85 85),(R (R Z6950 u6 6) u18 18),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2276,Z3192,(R Z4584 u36 36)⟩,⟨⟨(R u74 Z1350 74),(R (R Z7512 u18 18) u30 30),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u44 Z2442 44),Z3306,(R Z5105 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5848,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R Z1654 u88 88),Z2784,Z3786⟩,⟨⟨Z668,(R Z6733 u80 80),Z668,Z668⟩,(R u101 Z1999 101),(R u57 Z2955 57),(R Z4276 u36 36)⟩,⟨⟨(R u91 Z979 91),(R (R Z6998 u6 6) u54 54),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2342,Z3208,Z4644⟩,⟨⟨(R u91 Z1390 91),(R (R Z7720 u30 30) u54 54),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2529 121),Z3382,(R Z5378 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5584,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1429 91),(R Z2616 u52 52),Z3564⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z6064 u6 6),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,(R Z1786 u36 36),Z2847,Z3874⟩,⟨⟨Z739,(R (R Z6890 u6 6) u30 30),Z739,Z739⟩,(R u74 Z2152 74),Z3052,Z4420⟩,⟨⟨(R u21 Z1164 21),(R (R Z7092 u18 18) u54 54),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2388,Z3270,Z4724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5750,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1548 u86 86),(R u116 Z2683 116),Z3637⟩,⟨⟨(R u74 Z501 74),(R Z6310 u80 80),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u116 Z1860 116),(R u116 Z2896 116),Z4112⟩,⟨⟨Z787,(R Z6930 u6 6),Z787,Z787⟩,(R u44 Z2226 44),(R u121 Z3150 121),Z4544⟩,⟨⟨(R u24 Z1219 24),(R (R Z7405 u18 18) u80 80),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2424,Z3292,Z5021⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5783 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1590 91),(R u116 Z2699 116),Z3746⟩,⟨⟨(R u91 Z557 91),(R Z6713 u6 6),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 Z1971 37),(R u121 Z2939 121),Z4228⟩,⟨⟨(R Z930 u86 86),(R (R Z6957 u6 6) u18 18),(R Z930 u86 86),(R Z930 u86 86)⟩,(R u101 Z2304 101),Z3196,Z4594⟩,⟨⟨(R u27 Z1377 27),(R (R Z7554 u18 18) u54 54),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2451,Z3311,(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5852,(R u72 Z185 72),(R u72 Z185 72)⟩,(R (R Z1658 u80 80) u88 88),(R (R Z2803 u86 86) u102 102),Z3824⟩,⟨⟨Z675,(R Z6768 u30 30),Z675,Z675⟩,(R u104 (R u72 Z2055 72) 104),(R u121 Z2975 121),Z4292⟩,⟨⟨(R u24 Z1006 24),(R Z7004 u6 6),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R Z2351 u38 38),Z3233,Z4664⟩,⟨⟨(R u27 Z1395 27),(R Z7726 u30 30),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2562 u52 52) u54 54),Z3388,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5710 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1476,(R u116 Z2627 116),Z3572⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6077 u6 6),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1811,Z2854,Z3881⟩,⟨⟨Z765,(R Z6896 u6 6),Z765,Z765⟩,(R Z2164 u108 108),(R Z3101 u108 108),Z4464⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z7125 u30 30) u54 54),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2401,Z3274,(R Z4969 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5757 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1553,(R u116 Z2687 116),Z3647⟩,⟨⟨(R u74 Z507 74),(R (R Z6390 u18 18) u54 54),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u101 Z1894 101),(R u57 Z2915 57),Z4154⟩,⟨⟨Z796,(R (R Z6936 u6 6) u80 80),Z796,Z796⟩,(R u44 Z2233 44),(R (R Z3180 u30 30) u54 54),(R Z4556 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7434 u30 30) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2431,Z3296,Z5033⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5787 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1597 91),(R u37 (R u21 Z2720 21) 37),Z3753⟩,⟨⟨(R u74 Z593 74),(R (R Z6720 u6 6) u30 30),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u104 (R u101 Z1985 101) 104),(R u121 Z2944 121),Z4248⟩,⟨⟨(R Z934 u86 86),(R (R Z6986 u6 6) u30 30),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u101 Z2313 101),Z3200,Z4614⟩,⟨⟨(R u91 Z1381 91),(R (R Z7694 u30 30) u54 54),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u104 Z2469 104),Z3316,(R Z5269 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5872,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u101 (R u65 Z1692 65) 101),Z2811,Z3833⟩,⟨⟨(R u74 Z703 74),(R (R Z6803 u18 18) u54 54),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u57 Z2067 57),(R u121 Z2979 121),Z4304⟩,⟨⟨Z1029,(R Z7022 u6 6),Z1029,Z1029⟩,Z2361,Z3257,Z4680⟩,⟨⟨(R u27 Z1399 27),Z7739,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2568 116),Z3446,(R Z5532 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5716 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1496,(R u116 Z2674 116),Z3589⟩,⟨⟨(R u74 Z488 74),(R Z6082 u6 6),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1817,Z2858,Z3886⟩,⟨⟨(R Z771 u80 80),(R (R Z6917 u6 6) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2207,(R u121 Z3132 121),(R Z4516 u36 36)⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),(R (R Z7296 u30 30) u80 80),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,Z2411,Z3278,Z5008⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5764 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u27 Z1560 27),(R u116 Z2691 116),Z3666⟩,⟨⟨(R u74 Z511 74),Z6550,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u101 Z1899 101),(R u121 Z2930 121),Z4182⟩,⟨⟨(R Z803 u8 8),(R (R (R Z6943 u6 6) u54 54) u80 80),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u44 Z2242 44),(R (R Z3184 u30 30) u54 54),(R Z4572 u36 36)⟩,⟨⟨(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R Z7442 u30 30) u80 80),(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R (R Z1332 u10 10) u18 18) u30 30)⟩,Z2435,Z3301,Z5052⟩⟩,⟨⟨⟨Z139,Z5799,Z139,Z139⟩,(R u24 Z1626 24),(R u101 Z2738 101),Z3763⟩,⟨⟨(R Z640 u5 5),(R Z6726 u6 6),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 Z1995 101),(R u57 Z2950 57),Z4264⟩,⟨⟨(R u27 Z954 27),(R (R Z6991 u6 6) u30 30),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2322 101),Z3204,Z4632⟩,⟨⟨(R u91 Z1385 91),(R Z7700 u30 30),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2499 57),Z3352,(R Z5330 u36 36)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5956 u6 6),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1712,Z2829,Z3854⟩,⟨⟨(R u74 Z715 74),(R (R Z6836 u30 30) u54 54),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u121 Z2102 121),(R u57 (R u27 Z3003 27) 57),(R Z4382 u36 36)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7028 u6 6) u54 54),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2371,Z3262,Z4704⟩,⟨⟨(R u91 Z1421 91),(R Z7766 u54 54),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2579 116),Z3469,(R Z5544 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16833 ok16833)
