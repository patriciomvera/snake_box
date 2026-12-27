import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s32135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 954870334661230632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 8265096191712208519192) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117019166727536808) (lf 1112519960582537248) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 900812293645844612) (lf 3178813) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703013) (lf 1116999922857476160) (lf 3288703013) (lf 3288703013)) (node (lf 1630403) (lf 1080973872201596956) (lf 1630403) (lf 1630403)) (node (lf 1144046262788341934) (lf 122054918258696) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 8486457131592242069548) (lf 6510272597) (lf 6510272597)) (node (lf 16712114357) (lf 130851414065166) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 878288798956634136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543145) (lf 136351119769646) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 9372026969911710318676) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 8707755005684329529380) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1138823) (lf 3293455) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855876) (lf 954870334929666092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 8855148809891132719132) (lf 8523341883) (lf 8523341883)) (node (lf 1126030764565946594) (lf 12617932860) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171471) (lf 3195211) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 1026937276360065108) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 9298185919634883772444) (lf 13490512009) (lf 13490512009)) (node (lf 17248952559) (lf 8781343810401557757964) (lf 17248952559) (lf 17248952559))) (node (node (lf 32437673615379) (lf 3473791) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751766697) (lf 123155772080156) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 8855301942174068244526) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 103364428267546) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 756690508633669660) (lf 122608365592719) (lf 122608365592719)) (node (lf 9150449853405299277976) (lf 136351925076026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 12013600776) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 130854501072956) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1080971124630487086) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567473) (lf 7084324429206577840156) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 17181892736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1728659) (lf 3293535) (lf 1728659) (lf 1728659)) (node (lf 1062952877965025420) (lf 1080987068958376032) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302181903) (lf 9298239963929923944478) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 103363488743436) (lf 1007733) (lf 1007733))) (node (node (lf 18143888236557) (lf 11677491246) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 9150449853951027707962) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 90170691190816) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225564) (lf 1026927927893983260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504365) (lf 117661971955796) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029808136231) (lf 1062947927746248716) (lf 61029808136231) (lf 61029808136231)) (node (lf 116061638510497148122693696) (lf 8781713150650979549278) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 1116999922454822970) (lf 11879653541) (lf 11879653541)) (node (lf 141300197728433) (lf 6862999529118679597084) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438291503) (lf 78074452492296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250788484) (lf 3211631) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015240155279) (lf 1135039056821846128) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 9371810772940340330536) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 6936669404126758780942) (lf 1859763) (lf 1859763))) (node (node (lf 10805813389) (lf 15033172035) (lf 10805813389) (lf 10805813389)) (node (lf 1515671) (lf 105564659515436) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 9298276011418640646208) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 140748226822176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453079192) (lf 963877533244899358) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95507501207548606221221916) (lf 138553766936676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16711999689) (lf 10335739930) (lf 16711999689) (lf 16711999689)) (lf 141303956250849)))) (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 1080956278874701864) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 8855401009271242670104) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 11006828580) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155211) (lf 3350935) (lf 1155211) (lf 1155211)) (node (lf 4094009381) (lf 1144021520621748288) (lf 4094009381) (lf 4094009381)) (node (lf 12027736550504854511682) (lf 9150539909450900865052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946225) (lf 8191246156226359771144) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410057) (lf 3539321) (lf 3825410057) (lf 3825410057)) (node (lf 62126769446957) (lf 136349643374616) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272537) (lf 9150548925446248644652) (lf 6510272537) (lf 6510272537)) (node (lf 16443547861) (lf 6051252716781923729434) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326811) (lf 109964250251288) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639529) (lf 105565196386356) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 9150593984532266614870) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 8191201142220318539824) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3195163) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 1080971124496269356) (lf 6912598055) (lf 6912598055)) (node (lf 12953575611) (lf 6862945485923151052828) (lf 12953575611) (lf 12953575611)) (node (lf 62129722662957) (lf 13289021510) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1216014783430770703) (lf 3342667) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318390243469) (lf 1135023667417153620) (lf 97318390243469) (lf 97318390243469)) (node (lf 745539) (lf 9298194926834138529820) (lf 745539) (lf 745539)) (node (lf 141303419363505) (lf 87970325725196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404369013426366930962) (lf 10201686040) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1080961229026328744) (lf 136349911810076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1126021967331868826) (lf 8855446057362144362542) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249018041) (lf 122056126218266) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191210140627843104910) (lf 878297595318222876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 116561118134336) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603345245797105700) (lf 999897532694511624) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 70927023611969) (lf 129755660517446) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3408169) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 878307492533633076) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96718788228421268288241712) (lf 8412490002516081475612) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399416036) (lf 1153057309192093790) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12147990675) (lf 3391845) (lf 12147990675) (lf 12147990675)) (node (lf 3288719375) (lf 1135030264486920288) (lf 3288719375) (lf 3288719375)) (node (lf 16175079625) (lf 7084333443002902364200) (lf 16175079625) (lf 16175079625)) (node (lf 2023669) (lf 122055186694156) (lf 2023669) (lf 2023669))) (node (node (lf 1946378253) (lf 12483387450) (lf 1946378253) (lf 1946378253)) (node (lf 11363716797751741530148) (lf 94569274638376) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105785658228184424664186958) (lf 1135017069743407162) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2072701) (lf 6936768493214165762080) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910173) (lf 1116999920441557020) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 806241099852414990) (lf 16040911047) (lf 16040911047)) (lf 141304359002305))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 109964048818240) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695649) (lf 900822190524940316) (lf 141300197695649) (lf 141300197695649)) (node (lf 110621361578709332299202606) (lf 84671522357256) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 131404458745999) (lf 1135043454868357240) (lf 131404458745999) (lf 131404458745999)) (node (lf 958549) (lf 9298113868637915480104) (lf 958549) (lf 958549)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 846764701413228684) (lf 15436636262) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466519) (lf 131952938975276) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479582) (lf 1080980472224153684) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1153060609606975724) (lf 8781650066171335786528) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 319523) (lf 1116979578335592478) (lf 319523) (lf 319523)) (node (lf 106115557187741) (lf 139654083887216) (lf 106115557187741) (lf 106115557187741)) (node (lf 16175112393) (lf 1112511164086730778) (lf 16175112393) (lf 16175112393)) (lf 9482770506747171700960)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 1144021519011135528) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 9150593950447406153752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 909419) (lf 11811577904) (lf 909419) (lf 909419))) (node (node (lf 147336437276676) (lf 3522881) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315365933) (lf 125357748936804) (lf 7315365933) (lf 7315365933)) (node (lf 127008023060679) (lf 9150548916650155622428) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323242032) (lf 78074720927756) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10805780617) (lf 3391869) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333678124) (lf 94568469331996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120868889) (lf 6862999539014284247086) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 8707583863400931000346) (lf 991351) (lf 991351))) (node (node (lf 122606352326799) (lf 1008889888743620632) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416622745) (lf 136351522422836) (lf 12416622745) (lf 12416622745)) (node (lf 6778806307) (lf 9298276032309361573990) (lf 6778806307) (lf 6778806307)) (node (lf 9445881518900173848766) (lf 129754184122416) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3326235) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 1144021519279570988) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 8412471988117571960860) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314407980) (lf 14899142750) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95667109314694) (lf 3244381) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304007577741) (lf 1026938375871692886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 9298275991627431346204) (lf 1794243) (lf 1794243)) (node (lf 16175177905) (lf 6493992581253686394892) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407194837147) (lf 13087506460) (lf 120407194837147) (lf 120407194837147)) (node (lf 434227) (lf 94568603549726) (lf 434227) (lf 434227)) (node (lf 8389402653) (lf 9298276001523035996206) (lf 8389402653) (lf 8389402653)) (node (lf 8389615675) (lf 8707755000186771390490) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749213) (lf 878307490923020316) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227824150620029082) (lf 126456722931776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497681061) (lf 1112477078286237708) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 130856782774366) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 1035935128759353396) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 9297933718055750565916) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399366828) (lf 1153051255569834092) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14295474329) (lf 3408231) (lf 14295474329) (lf 14295474329)) (node (lf 61026184060943) (lf 1117018065000661092) (lf 61026184060943) (lf 61026184060943)) (node (lf 1966304) (lf 6862999535715749363752) (lf 1966304) (lf 1966304)) (node (lf 2007219) (lf 8707754992490189996044) (lf 2007219) (lf 2007219))) (node (node (lf 4093911069) (lf 1638539) (lf 4093911069) (lf 4093911069)) (node (lf 12685058213) (lf 105564391079976) (lf 12685058213) (lf 12685058213)) (node (lf 123710025195735) (lf 9298194943326812946490) (lf 123710025195735) (lf 123710025195735)) (node (lf 8658067565) (lf 8781442900588476366880) (lf 8658067565) (lf 8658067565))) (node (node (lf 123708011454623) (lf 756691608145297438) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311925) (lf 136353804124246) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143297191) (lf 9530433550) (lf 131407143297191) (lf 131407143297191)) (lf 141304358904001))) (node (node (node (lf 1188972292462395396) (lf 3408183) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 6789194545579406164104) (lf 963877535526600768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545760) (lf 8855274910680699322396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203907735783) (lf 8781343808202534502408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410574) (lf 1144052853146370172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839151175) (lf 7084360466799689891884) (lf 5839151175) (lf 5839151175)) (node (lf 8389566565) (lf 96766553096206) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 16644137080) (lf 34636831121435) (lf 34636831121435)) (node (lf 1368215) (lf 98967723868206) (lf 1368215) (lf 1368215)) (node (lf 794719) (lf 1144046260170244208) (lf 794719) (lf 794719)) (node (lf 1139548161054703804) (lf 8707655926492527198244) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1017911383462019235) (lf 1144001176099864606) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 7822194189957278826520) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369576617) (lf 10737836064) (lf 15369576617) (lf 15369576617)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 837764098019508268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 9372080980121890029592) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 1062947930162167856) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907278172292) (lf 3227975) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416805) (lf 138551888470140) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 9150593952646429409308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194349) (lf 6936669403027247153164) (lf 16175194349) (lf 16175194349))) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 105563585773596) (lf 106114751783085) (lf 106114751783085)) (node (lf 778331) (lf 7084387489496965791790) (lf 778331) (lf 778331)) (node (lf 2040055) (lf 6936768489915630878746) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 1116976279800709144) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 9372081032898448162936) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 8707863098672456384560) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 963877534318641198) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 132507057873069) (lf 16577822828) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570256915) (lf 3162463) (lf 5570256915) (lf 5570256915)) (node (lf 130304812884109) (lf 1117010368419266646) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925259) (lf 9297942726354516951070) (lf 1925259) (lf 1925259)) (node (lf 2105585) (lf 6936768482219049484300) (lf 2105585) (lf 2105585))) (node (node (lf 8043618172539944263818) (lf 13087604776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1482931) (lf 13423067166) (lf 1482931) (lf 1482931)) (node (lf 1567320846489042972) (lf 9150449850652492824628) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980599003) (lf 8781713113267584204826) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342732825) (lf 963877533110681628) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 139650862661696) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081079461) (lf 16577036300) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 140753461313646) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (node (lf 11879653543) (lf 1144021519816441908) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744801) (lf 8412499009715336232988) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856897071) (lf 76974940848136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295670941) (lf 3195245) (lf 14295670941) (lf 14295670941)) (node (lf 61026049777679) (lf 1117019164512288870) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698586323) (lf 7822257249148155150376) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 8781713105571002810380) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638235) (lf 14362435670) (lf 103914654638235) (lf 103914654638235)) (node (lf 93696104730989123072213014) (lf 136350717116456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 8265105220901695832128) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389566525) (lf 108862389141536) (lf 8389566525) (lf 8389566525))) (node (node (lf 123708011454617) (lf 864777999202385950) (lf 123708011454617) (lf 123708011454617)) (node (lf 33538661785629) (lf 136354475212896) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023753) (lf 1153019920428040206) (lf 15504023753) (lf 15504023753)) (lf 141304224751809))) (node (node (node (lf 110511187370119) (lf 3522871) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130966965370924) (lf 1035935129564659776) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 140203773452463) (lf 103363220307976) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 3424627) (lf 14429642899) (lf 14429642899)) (node (lf 26941189365801) (lf 98966247473176) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 9297996777246626889772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 103363622961166) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 16913031292) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 9150621005030519259220) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634747966) (lf 122056797306916) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 878297596123529256) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 9150395792063801491480) (lf 106115557073053) (lf 106115557073053)) (node (lf 16711753897) (lf 1112497970349654048) (lf 16711753897) (lf 16711753897)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608580) (lf 963877533915988008) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971869) (lf 9150539907251877609496) (lf 139100905971869) (lf 139100905971869)) (node (lf 1117024664419893416) (lf 806241101328810020) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7379454317793297612932) (lf 3195197) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094042157) (lf 1135012668542779456) (lf 4094042157) (lf 4094042157)) (node (lf 1728707) (lf 1135017067730141212) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 129751499767816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 117657945423896) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885333) (lf 9150539918246993887276) (lf 8120885333) (lf 8120885333)) (node (lf 16980549861) (lf 140747018862606) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 878294296514854936) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543129) (lf 138550143057966) (lf 4362543129) (lf 4362543129)) (node (lf 8657838113) (lf 9298276022413756923988) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887615) (lf 8707863092075386617892) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9371657643955939688476) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 16577429564) (lf 1941613) (lf 1941613))) (node (node (lf 1215997190170861574) (lf 3244363) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59926403915789) (lf 1080980471888609364) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 9371972895929856196636) (lf 1646729) (lf 1646729)) (node (lf 1974511) (lf 6051252709085342334988) (lf 1974511) (lf 1974511))) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 125354795368476) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 9298023799943902789678) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515448) (lf 7305757414586021543962) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7010483411371519295630) (lf 878294296783290396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (node (lf 1603345246266892386) (lf 9127780360) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 70927023808577) (lf 140750105870396) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155205) (lf 3260709) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1116999921649516590) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567457) (lf 900814493943431196) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057823917) (lf 1071965574978715718) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877763625100) (lf 1117015862219309152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449862223) (lf 9372080983420424912926) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 8707709956493916209164) (lf 958563) (lf 958563))) (node (node (lf 33537319477275) (lf 13087653934) (lf 33537319477275) (lf 33537319477275)) (node (lf 11363464596172608782372) (lf 136350046027806) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332690001951) (lf 9298023806540972556346) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 8191093047033168429088) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516225560) (lf 1080949681804935196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 33539064504349) (lf 123159530176596) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208400242012121219110) (lf 1071955127001006092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304359002361) (lf 9445795937305731367006) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 1135009370007896122) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728417) (lf 7084360458003596869660) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332567834670) (lf 7305550239107557474312) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087519223940) (lf 3260783) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 131404458762415) (lf 1135039060579942512) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 8486457129393218813992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 12684894365) (lf 15033983072) (lf 12684894365) (lf 12684894365)) (node (lf 2023609) (lf 13423181868) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 9372062987713613070400) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 8191246169420499304480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453062808) (lf 1008893187278503966) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899919622172) (lf 138553901154406) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16711999657) (lf 16577151002) (lf 16711999657) (lf 16711999657)) (lf 141303956250817)))) (node (node (node (node (lf 286727) (lf 3326217) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 1080971124227833896) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 9150548914451132366872) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742819) (lf 16577232932) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171595) (lf 3375425) (lf 1171595) (lf 1171595)) (node (lf 3020201997) (lf 116561655914580) (lf 3020201997) (lf 3020201997)) (node (lf 12027664488512300269574) (lf 9298113862040845713436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084202545) (lf 8781650052977196253192) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 62126769446953) (lf 138548666662936) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885273) (lf 8855446056262632734764) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 6493974574551758274586) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 954870333587488792) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639513) (lf 13423247412) (lf 8120639513) (lf 8120639513)) (node (lf 17248821409) (lf 9372026971011221946454) (lf 17248821409) (lf 17248821409)) (node (lf 9445881521099734106334) (lf 8707709976285125509168) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3244315) (lf 1335435) (lf 1335435)) (node (lf 11342766243) (lf 1116999921515298860) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 900812294920142876) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930605) (lf 16577511494) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598982) (lf 3277145) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 1144030866671910996) (lf 130304007577765) (lf 130304007577765)) (node (lf 876611) (lf 9150666010240467468316) (lf 876611) (lf 876611)) (node (lf 16175194289) (lf 8707583855704349605900) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404369013426501148690) (lf 10201096216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1080969475564880044) (lf 138548935098396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8389402715) (lf 9150620984139798331438) (lf 8389402715) (lf 8389402715)) (node (lf 1153058410315284664) (lf 129752707727386) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843072142) (lf 878300893853155356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001394393243) (lf 117660629778496) (lf 138001394393243) (lf 138001394393243)) (node (lf 1603345246266892324) (lf 1071955126732570632) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 70926889590897) (lf 130855172161606) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 954870335466537012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 96718788228421268288241696) (lf 8486276978811053899804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080994218402152620) (lf 1071986465699643500) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295474323) (lf 3457381) (lf 14295474323) (lf 14295474323)) (node (lf 7449485359) (lf 1144037459983581280) (lf 7449485359) (lf 7449485359)) (node (lf 16107962568) (lf 7822203205952626606120) (lf 16107962568) (lf 16107962568)) (node (lf 2056437) (lf 129751768203276) (lf 2056437) (lf 2056437))) (node (node (lf 4093878299) (lf 13087752250) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 95668786282536) (lf 103916265447589) (lf 103916265447589)) (node (lf 105784551419033653416149022) (lf 8855392020763685584954) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889607277) (lf 96767761055776) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863954589) (lf 1134992877333479452) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860061) (lf 139652204838996) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 846775145766289422) (lf 16040911015) (lf 16040911015)) (lf 141304358969569))) (node (node (node (lf 1122313) (lf 3473717) (lf 1122313) (lf 1122313)) (node (lf 12416589993) (lf 109964250579008) (lf 12416589993) (lf 12416589993)) (node (lf 141300197630113) (lf 7822257242551085383708) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507192090855) (lf 7305604282303086018568) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5838675991) (lf 3375473) (lf 5838675991) (lf 5838675991)) (node (lf 855780697969049742) (lf 1135043458626453624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16376307922) (lf 9371900844932887904296) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 90169483231246) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 16107266160) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 136350985551916) (lf 1564839) (lf 1564839)) (node (lf 1144037465621446814) (lf 1135023667752697940) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345131196) (lf 8781713116566119088160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11208532131) (lf 1116999920575774750) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 138555109113976) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175112361) (lf 1071955127940530202) (lf 16175112361) (lf 16175112361)) (lf 9482770506747171700928)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 783720902490964012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 9371954879332323426328) (lf 1564735) (lf 1564735)) (node (lf 876643) (lf 12013928496) (lf 876643) (lf 876643))) (node (node (lf 147337511018500) (lf 3547567) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315234829) (lf 126457260564582) (lf 7315234829) (lf 7315234829)) (node (lf 127008023044231) (lf 9298122869240100470812) (lf 127008023044231) (lf 127008023044231)) (node (lf 1657386792662171696) (lf 5903651734897633214476) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12416458905) (lf 3416479) (lf 12416458905) (lf 12416458905)) (node (lf 11216124835161333678120) (lf 95667980976156) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967193) (lf 7084360467899201519662) (lf 8120967193) (lf 8120967193)) (node (lf 1040503) (lf 9445453626350655242266) (lf 1040503) (lf 1040503))) (node (node (lf 122608365609119) (lf 1008913529116033048) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622837) (lf 138550545711156) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 9298276037806919712880) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 130853695766576) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3490079) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 878304193596047406) (lf 11745419427) (lf 11745419427)) (node (lf 12819325087) (lf 8486258964412544385052) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 16577708126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95668115988618) (lf 3277149) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915460010125) (lf 1080981567642140758) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 9372062967922403770396) (lf 1925315) (lf 1925315)) (node (lf 17248952557) (lf 6936714439023520940044) (lf 17248952557) (lf 17248952557))) (node (node (lf 120409073901723) (lf 10604339230) (lf 120409073901723) (lf 120409073901723)) (node (lf 483379) (lf 95668115193886) (lf 483379) (lf 483379)) (node (lf 8389304349) (lf 9372080992216517935150) (lf 8389304349) (lf 8389304349)) (node (lf 8523833403) (lf 8781541976481743814682) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342749209) (lf 954848892238331932) (lf 35736342749209) (lf 35736342749209)) (node (lf 1126003273486450842) (lf 131954281152576) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443613413) (lf 806241099718197260) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525313) (lf 140752387571806) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 1080971125033140276) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744829) (lf 9371720694350722990108) (lf 141300197744829) (lf 141300197744829)) (node (lf 1957999) (lf 1153057310131617900) (lf 1957999) (lf 1957999))) (node (node (lf 12147957893) (lf 3424615) (lf 12147957893) (lf 12147957893)) (node (lf 3154436111) (lf 1135032463510175844) (lf 3154436111) (lf 3154436111)) (node (lf 16107962568) (lf 7084360464600666636328) (lf 16107962568) (lf 16107962568)) (node (lf 2056439) (lf 8781541968785162420236) (lf 2056439) (lf 2056439))) (node (node (lf 4093878285) (lf 1638595) (lf 4093878285) (lf 4093878285)) (node (lf 16443220149) (lf 123156577386536) (lf 16443220149) (lf 16443220149)) (node (lf 140202833862875) (lf 9298239979323086733370) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 103364830920736) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677893785) (lf 783713205909569566) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221912093) (lf 138552827412566) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870067985174806694) (lf 16577052686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304358772929))) (node (node (node (lf 1188972293469052934) (lf 3424567) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3959808045) (lf 1008911878976176192) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595480224) (lf 9150422815860589019164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192058031) (lf 87970057289736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 3539313) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 1144052856904466556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376054855) (lf 9297969755648862617644) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 7305703364793423233038) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165851) (lf 16643981379) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023591) (lf 102266258800686) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 8265105231896812109908) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609204256956) (lf 103365099356196) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1351717) (lf 774711504212951080) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 7895981166252251250712) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712081609) (lf 12013797408) (lf 16712081609) (lf 16712081609)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 878304193461829676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 7895918118056491204636) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 1112518862144634928) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771370446980) (lf 3260743) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538393350157) (lf 139651400097918) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 9298167905236374257692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419363565) (lf 84671790792716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 13423050780) (lf 132503030849709) (lf 132503030849709)) (node (lf 745499) (lf 9150422825756193669166) (lf 745499) (lf 745499)) (node (lf 2089207) (lf 96767358402586) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 1116999920173121560) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416524441) (lf 125356808634426) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 806229004821676040) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 108864268189756) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 1035935128356700206) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 6420241642551826022428) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639781) (lf 15973376110) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10109185075051814371347) (lf 3211615) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 846773498580074636) (lf 1135024766928781398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491771530) (lf 8855392005370522796062) (lf 128657491771530) (lf 128657491771530)) (node (lf 17248952497) (lf 96766418878476) (lf 17248952497) (lf 17248952497))) (node (node (lf 8043618171440365453450) (lf 11543863340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532083) (lf 116558836432926) (lf 1532083) (lf 1532083)) (node (lf 1567320846086340636) (lf 9298023803242437673012) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 16980598971) (lf 9445804907121590779930) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293661) (lf 1008892087766876188) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026797) (lf 16644636792) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 891811141905858572) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 8707863110767084290118) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 878307492936286266) (lf 11342766217) (lf 11342766217)) (node (lf 106115557171377) (lf 8855220867485170778140) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574767) (lf 7305541231908302716936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810733705035399300) (lf 3260781) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 91277957943850287122137102) (lf 1135033563021803622) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 9297996775047603634216) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 9445804899425009385484) (lf 2056403) (lf 2056403))) (node (node (lf 10537361549) (lf 14362001475) (lf 10537361549) (lf 10537361549)) (node (lf 1515699) (lf 138549740404776) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 9371981922920320254016) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389500989) (lf 122056528871456) (lf 8389500989) (lf 8389500989))) (node (node (lf 864779649745649816) (lf 109961767116830) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023721) (lf 1112485875318915098) (lf 15504023721) (lf 15504023721)) (lf 141304224686305))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966965354530) (lf 1080969473014235200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 581699) (lf 954873082634993692) (lf 581699) (lf 581699)) (node (lf 1144046262788374758) (lf 7305757404690416893960) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622125) (lf 102264782405656) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108003719927611542) (lf 9298023798844391161900) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980582645) (lf 108861181181966) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030448159) (lf 17046790270) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543157) (lf 123156980039726) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 9298194957620464107604) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 129753378816036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 878300894658461736) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 8265006119719660945432) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117024664420122824) (lf 1112511164489383968) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 1008913530189774888) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 9371900836136794882072) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117024664285675688) (lf 11006271524) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 900812294652502150) (lf 3277117) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288702989) (lf 1135014321366990912) (lf 3288702989) (lf 3288702989)) (node (lf 1859779) (lf 8412670146501176623132) (lf 1859779) (lf 1859779)) (node (lf 1974385) (lf 130851011411976) (lf 1974385) (lf 1974385))) (node (node (lf 1677910025) (lf 3449251) (lf 1677910025) (lf 1677910025)) (node (lf 35737416605737) (lf 123155503644696) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167513) (lf 9298113870836938735660) (lf 5839167513) (lf 5839167513)) (node (lf 16980549845) (lf 8707863079980758712334) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615247) (lf 878300893584719896) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120705081) (lf 139649654702126) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 9372062998708729348180) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 9445795905419894161444) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335431) (lf 3391763) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 1026927928967725100) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 6346436651858344083484) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478765) (lf 1071960077420576828) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1216014782356905990) (lf 3260747) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 59927477723149) (lf 1117009268907638868) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 8855473069064303984668) (lf 745551) (lf 745551)) (node (lf 16175194289) (lf 6493974566855176880140) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404368998033204142098) (lf 3211649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 126454307012636) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 1080973873409556526) (lf 14698569883) (lf 14698569883)) (node (lf 17249018101) (lf 8781496940485470027802) (lf 17249018101) (lf 17249018101))) (node (node (lf 8191075032088930599054) (lf 774704907143184412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094124059) (lf 139650460008506) (lf 4094124059) (lf 4094124059)) (node (lf 13134604257418382426148) (lf 16577003528) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023743073) (lf 8781541995173441486908) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1135014320159031342) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 7822194192156302082076) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091565) (lf 1112519963132674118) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537345171) (lf 3342687) (lf 10537345171) (lf 10537345171)) (node (lf 8707709976289488437388) (lf 1117015865977405536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989263) (lf 7822194198753371848744) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 8781496932788888633356) (lf 1007715) (lf 1007715))) (node (node (lf 2214830107) (lf 12080734260) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593337380) (lf 138549069316126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 9371810782835944980538) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8707601881097975398432) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516209176) (lf 1080971123422527516) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860085) (lf 126458065109076) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208400238163494748198) (lf 1153019920293822476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304359002353) (lf 9445804952201567518828) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 12416524453) (lf 1135014320964337722) (lf 12416524453) (lf 12416524453)) (node (lf 106115288670369) (lf 9297969746852769595420) (lf 106115288670369) (lf 106115288670369)) (node (lf 110620845065368920025317422) (lf 8190993954647226564616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519273092) (lf 3285391) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 131403519221903) (lf 1144046255204073539) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 8855392010868080934952) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 6493974567954688507918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914654638221) (lf 15302418532) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 116559775957036) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479638) (lf 9372081002112122585152) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653501) (lf 8707755003485306273824) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 1080950781316562974) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 136355548954736) (lf 106115557187765) (lf 106115557187765)) (node (lf 15503794345) (lf 891811142845382682) (lf 15503794345) (lf 15503794345)) (lf 141303956119745)))) (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 1116999921246863400) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 9371909843336049639448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255283307) (lf 1062947929356861476) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269899) (lf 3408193) (lf 1269899) (lf 1269899)) (node (lf 7315234853) (lf 117661167542358) (lf 7315234853) (lf 7315234853)) (node (lf 12027736546106338197510) (lf 8265105201110486532124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084186161) (lf 8781713103371979554824) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893321) (lf 3219847) (lf 10268893321) (lf 10268893321)) (node (lf 91882494649641645491191848) (lf 86871887822876) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120967253) (lf 9150593961442522431532) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 6936696432321592819738) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326807) (lf 963853892469833752) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526453) (lf 126455917625396) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668512) (lf 9372081014206750490710) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099734106302) (lf 108863462883376) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3277083) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 1135001673426501676) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 7822176177757792567324) (lf 12953575583) (lf 12953575583)) (node (lf 68726792429613) (lf 14898937907) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911367) (lf 3178845) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511117) (lf 1008923973604081750) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 9298239962830412316700) (lf 876635) (lf 876635)) (node (lf 17248952557) (lf 8781370831999322030092) (lf 17248952557) (lf 17248952557))) (node (node (lf 87421711769747) (lf 13087473688) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080969475564880040) (lf 139648446742556) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8389402709) (lf 9298194936729743179822) (lf 8389402709) (lf 8389402709)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 837755301926486044) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295844221082) (lf 123158187999296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906676963) (lf 806229005090111500) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 140750776959046) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3522857) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 963877534721294388) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268019740704) (lf 8855211860285916020764) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135039063399415980) (lf 1112519965682810988) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10537345157) (lf 3539301) (lf 10537345157) (lf 10537345157)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 61026184060967) (lf 61026184060967)) (node (lf 1835208) (lf 9150368779262130241576) (lf 1835208) (lf 1835208)) (node (lf 2007267) (lf 130851279847436) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 12886040640) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090997) (lf 98967321215016) (lf 12685090997) (lf 12685090997)) (node (lf 105785658228184424664121374) (lf 9150539925943575281722) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615725) (lf 8191147090228696973344) (lf 8389615725) (lf 8389615725))) (node (node (lf 106113677910169) (lf 1135014318951071772) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 123159664394326) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 9529876494) (lf 15503777959) (lf 15503777959)) (lf 141304358969537))) (node (node (node (lf 9740061028098481635332) (lf 3522869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653513) (lf 954870336271843392) (lf 11879653513) (lf 11879653513)) (node (lf 7121298999747529801888) (lf 8264979100320919928860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735787) (lf 8191047997842755108872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176731410598) (lf 1144050654123114616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9298239969427482083368) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 9445471634152094990350) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454295) (lf 16107044931) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564823) (lf 138550008840236) (lf 1564823) (lf 1564823)) (node (lf 1144036915530088606) (lf 1135030264822464608) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153060609606975676) (lf 6936768495413189017636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15235063971) (lf 1134993976845107230) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 139654620758136) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711983305) (lf 1112519960179884058) (lf 16711983305) (lf 16711983305)) (lf 9482770506747171569856)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436549) (lf 878297596391964716) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 9372026936926361485336) (lf 4362592315) (lf 4362592315)) (node (lf 1007723) (lf 11812134960) (lf 1007723) (lf 1007723))) (node (node (lf 147337511141389) (lf 3162439) (lf 147337511141389) (lf 147337511141389)) (node (lf 33538393350181) (lf 131954818703472) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575462789314) (lf 9371909845535072895004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1657395039200722992) (lf 6051225687487578062860) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 12416393353) (lf 3441021) (lf 12416393353) (lf 12416393353)) (node (lf 11216124835161333661736) (lf 98966515908636) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956272664) (lf 9150395804158429397038) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974951) (lf 6493992588950267789338) (lf 974951) (lf 974951))) (node (node (lf 87421577519247) (lf 1026927927625547800) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 139650057355316) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 9372063014101892137072) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 140749300564016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 878307492130979886) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 8855193845887406506012) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314358828) (lf 15838576691) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 783713206178758790) (lf 3293533) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304812884133) (lf 1080981571400237142) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 9372080982320913285148) (lf 1925339) (lf 1925339)) (node (lf 141303419347121) (lf 90169349013516) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6862900449933387776138) (lf 13087522846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 417827) (lf 102265185058846) (lf 417827) (lf 417827)) (node (lf 1567320846489043028) (lf 7084387492795500675124) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 17114833147) (lf 8707863086577828479002) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793625) (lf 954870333855924252) (lf 53328528793625) (lf 53328528793625)) (node (lf 1126004372998078618) (lf 136352327729216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 1112492471449255948) (lf 15906676901) (lf 15906676901)) (node (lf 70926889394241) (lf 130857722298476) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3260715) (lf 4764852231) (lf 4764852231)) (node (lf 11342766245) (lf 1116999922052169780) (lf 11342766245) (lf 11342766245)) (node (lf 106115691323553) (lf 6862972507520915324956) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574827) (lf 1153052358504087662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670937) (lf 3457383) (lf 14295670937) (lf 14295670937)) (node (lf 4228243471) (lf 1144039662764933220) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 9297969753449839362088) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8707863078881247084556) (lf 2023651) (lf 2023651))) (node (node (lf 10805813403) (lf 14228217940) (lf 10805813403) (lf 10805813403)) (node (lf 16443154597) (lf 125355600674856) (lf 16443154597) (lf 16443154597)) (node (lf 123710025195679) (lf 9298276008120105762874) (lf 123710025195679) (lf 123710025195679)) (node (lf 8658067517) (lf 7305757417884556427296) (lf 8658067517) (lf 8658067517))) (node (node (lf 123705863938201) (lf 810734803673841694) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311917) (lf 139652339056726) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175128805) (lf 1062947927880466446) (lf 16175128805) (lf 16175128805)) (lf 141304224751857))) (node (node (node (lf 1188972293469052932) (lf 3473719) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342104577880981538) (lf 1008913531800387648) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9445602264933327044768) (lf 9297996768450533867548) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203907735727) (lf 90169080578056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429659287) (lf 3359091) (lf 14429659287) (lf 14429659287)) (node (lf 1071961176664227982) (lf 85772107743256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 7084387488397454164012) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8191147080333092323342) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 16644595832) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023575) (lf 105564793733166) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 9150548947436481200212) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 8707709969688055742500) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 878296496611885096) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 8264916047727113371672) (lf 106115557138589) (lf 106115557138589)) (node (lf 16712081577) (lf 10738393120) (lf 16712081577) (lf 16712081577)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 878307491996762156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 8264852999531353325596) (lf 4228341807) (lf 4228341807)) (node (lf 16040943843) (lf 1071955129416925232) (lf 16040943843) (lf 16040943843))) (node (node (lf 94567463469188) (lf 3342663) (lf 94567463469188) (lf 94567463469188)) (node (lf 59927477755949) (lf 963886881576763476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646791) (lf 9371954881531346681884) (lf 1646791) (lf 1646791)) (node (lf 16175194349) (lf 8191048000041778364428) (lf 16175194349) (lf 16175194349))) (node (node (lf 32437673631771) (lf 3408255) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 116558702215196) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 9297996778346138517550) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 8191147086930162090010) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 1134990678310223896) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622825) (lf 126456320278586) (lf 16711622825) (lf 16711622825)) (node (lf 15772442787) (lf 806232303356608520) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 122058407919676) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3326241) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1080959577409585198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 130307900350637) (lf 16577839214) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1237139) (lf 3244383) (lf 1237139) (lf 1237139)) (node (lf 1062952877965025444) (lf 1144031966183538774) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989319) (lf 9298113863140357341214) (lf 6375989319) (lf 6375989319)) (node (lf 1974449) (lf 8707655913298387664908) (lf 1974449) (lf 1974449))) (node (node (lf 8043618172539877081226) (lf 13087637548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466531) (lf 117658348077086) (lf 1466531) (lf 1466531)) (node (lf 1567320846488993820) (lf 9371810779537410097204) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 17114816747) (lf 6493992592248802672672) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293657) (lf 1008892084880957468) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 16913072252) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 999897532962947084) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 9445795924111591833670) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 109964250529850) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171361) (lf 9150368772665060474908) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076833839) (lf 8190984947447971807240) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954848893111255172) (lf 3309933) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 97318524477583) (lf 1117024658312331376) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 9150449844055423057960) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 6051225688587089690638) (lf 2056371) (lf 2056371))) (node (node (lf 12684861595) (lf 14362894422) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 139649252048936) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 9150666030031676768320) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 129753110380576) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008894837821505688) (lf 954849991749959710) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (node (lf 16712081639) (lf 1112492472388780058) (lf 16712081639) (lf 16712081639)) (lf 141304224686273))) (node (node (node (lf 756688309476966532) (lf 3391803) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966965370914) (lf 1080971125838446656) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 680003) (lf 1008916278163537948) (lf 680003) (lf 680003)) (node (lf 1080995317913796782) (lf 8781496930589865377800) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688749) (lf 105563317338136) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553853078) (lf 7896161321232462676012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 122055320911886) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 17047249022) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825639465) (lf 126455514972206) (lf 3825639465) (lf 3825639465)) (node (lf 1056865) (lf 9150666041026793046100) (lf 1056865) (lf 1056865)) (node (lf 115457138711701987074490430) (lf 130852890460196) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88253503491431971867082756) (lf 878307491728326696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 1135017067461705752) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664420122792) (lf 1062947929088426016) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 1026927928699289640) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 8265105198911463276568) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1925227) (lf 12013830180) (lf 1925227) (lf 1925227))) (node (node (lf 900812294652502148) (lf 3309885) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7315267629) (lf 1144019867797536832) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 8855392004271011168284) (lf 1630279) (lf 1630279)) (node (lf 70926084202605) (lf 140746616209416) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214797321) (lf 3473785) (lf 2214797321) (lf 2214797321)) (node (lf 62125695672361) (lf 131951596797976) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967255) (lf 9371900847131911159852) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 9445795893325266255886) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 864774700667502616) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825541145) (lf 102266661453876) (lf 3825541145) (lf 3825541145)) (node (lf 15101321377) (lf 9372081013107238862932) (lf 15101321377) (lf 15101321377)) (node (lf 140204578824415) (lf 103365904662576) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 1080958477897957420) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 6420223628153316507676) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930661) (lf 13288128563) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014783430647814) (lf 3293515) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103915728511141) (lf 1135023663659057236) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 9150620974244193681436) (lf 876623) (lf 876623)) (node (lf 17248952559) (lf 6936696424625011425292) (lf 17248952559) (lf 17248952559))) (node (node (lf 10404369013426501156891) (lf 3309953) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8855301943827497320616) (lf 131951865233436) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 9150539919346505515054) (lf 16846119067) (lf 16846119067)) (node (lf 16712114361) (lf 108861986488346) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843104918) (lf 878296495806578716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665754) (lf 13423345728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1603340847750594596) (lf 891811141637423112) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 70927023743041) (lf 122059079008326) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 1144021519413788718) (lf 31338833158153) (lf 31338833158153)) (node (lf 96716463925156082222497824) (lf 8264916049926136627228) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104127590573) (lf 1071978769118249054) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 3514795) (lf 12147957907) (lf 12147957907)) (node (lf 1433647) (lf 1135030260728823904) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 6641611585233067819048) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 108861046964236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 13087703092) (lf 33537051025421) (lf 33537051025421)) (node (lf 11363716799950966136882) (lf 139648580960286) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364418591) (lf 954873084648259642) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8781388857392947822624) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357631641) (lf 1116978478823964700) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064438813) (lf 136353669906516) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911075) (lf 1112477078420455438) (lf 16040911075) (lf 16040911075)) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 1144021520219095098) (lf 11342749833) (lf 11342749833)) (node (lf 141300197695665) (lf 7084387479601361141788) (lf 141300197695665) (lf 141300197695665)) (node (lf 110621361578709332567638062) (lf 6936669400828223897608) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 131403384938639) (lf 1144046259834699888) (lf 131403384938639) (lf 131403384938639)) (node (lf 696403) (lf 9150539916047970631720) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 87970459942926) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 15436177510) (lf 12684861581) (lf 12684861581)) (node (lf 1466535) (lf 123156845821996) (lf 1466535) (lf 1466535)) (node (lf 1008928926708973726) (lf 1008922878186094676) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104664527037) (lf 8781541979780278698016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 1080971123556745246) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 138554572243056) (lf 106115557187757) (lf 106115557187757)) (node (lf 16712081637) (lf 999897533902471194) (lf 16712081637) (lf 16712081637)) (lf 141303419248833)))) (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 1135014319756378152) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298010295745849426076) (lf 8855446045267516456984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 893035) (lf 1153019921904435236) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 123158725681248) (lf 4094009357) (lf 4094009357)) (node (lf 98531217821735768159698950) (lf 8855401011470265925660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723052) (lf 9445795890026731372552) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 88520954929289) (lf 3375485) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914795126824) (lf 92369446043676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510256153) (lf 9372080991117006307372) (lf 6510256153) (lf 6510256153)) (node (lf 9298276040562678857908) (lf 87971265249306) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282383) (lf 963877532842246168) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 131953475846196) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 9298240000213807661152) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 122057602613296) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3293467) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 7895963154052764991516) (lf 17114341567) (lf 17114341567)) (node (lf 13429734148749317144620) (lf 14899634270) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86871016292486) (lf 3195229) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304812916909) (lf 1008923977362178134) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486246157188972610) (lf 9372026939125384740892) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1974509) (lf 9445453618654073847820) (lf 1974509) (lf 1974509))) (node (node (lf 102815008792731) (lf 10470121500) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080969475564863656) (lf 92369580261406) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510256157) (lf 9371981913024715604014) (lf 6510256157) (lf 6510256157)) (node (lf 8523849851) (lf 140747824168986) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 878304192388087836) (lf 1318945) (lf 1318945)) (node (lf 1126004373065261234) (lf 125357211287616) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789605) (lf 1112473779751305228) (lf 15369789605) (lf 15369789605)) (node (lf 70926889590849) (lf 129757271130206) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218129416) (lf 1026927929504596020) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115691421873) (lf 9150359765465805717532) (lf 106115691421873) (lf 106115691421873)) (node (lf 1135037413930598572) (lf 1153051258992459884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147990681) (lf 3359079) (lf 12147990681) (lf 12147990681)) (node (lf 61027123601455) (lf 1080989267981631588) (lf 61027123601455) (lf 61027123601455)) (node (lf 1966280) (lf 9297942731852075089960) (lf 1966280) (lf 1966280)) (node (lf 2007251) (lf 140746884644876) (lf 2007251) (lf 2007251))) (node (node (lf 2214830093) (lf 13087801408) (lf 2214830093) (lf 2214830093)) (node (lf 12416622757) (lf 102265856147496) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424395685918) (lf 9298113878533520130106) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615677) (lf 8707655924293503942688) (lf 8389615677) (lf 8389615677))) (node (node (lf 123705863954585) (lf 1144000075715338268) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977629) (lf 131955757547606) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407143526599) (lf 12013649934) (lf 131407143526599) (lf 131407143526599)) (lf 141304358904033))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416524425) (lf 963875882702389312) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595545776) (lf 8412553052910864777244) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192090799) (lf 8707556831907562078216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 1071953480082833550) (lf 1144050657881211000) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376054867) (lf 6862999537914772619308) (lf 6376054867) (lf 6376054867)) (node (lf 8121131061) (lf 6936768483318561112078) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 16107724912) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023615) (lf 139649520484396) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 1135039060915486832) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910140) (lf 96768029491236) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15235080355) (lf 1135014319085289502) (lf 15235080355) (lf 15235080355)) (node (lf 103916399599773) (lf 139654889193596) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711983273) (lf 1112492472791433248) (lf 16711983273) (lf 16711983273)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 878300894926897196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 9372062965723380514840) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 16577331248) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206988891270258692) (lf 3211591) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 26941055082509) (lf 136352865214584) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 8855446047466539712540) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1657395039200706608) (lf 6493947545257412608012) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 102265050841116) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 9297969756748374245422) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 122606218076311) (lf 1080971123154092056) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953526425) (lf 105565599039546) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 9372081028500401651824) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8707755012281399296048) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 954870335063883822) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091627) (lf 15839158380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 1117010364661170262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794187) (lf 7822194193255813709854) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 8707601870102859120652) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043492070650799079562) (lf 11275427880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 417811) (lf 105563719991326) (lf 417811) (lf 417811)) (node (lf 1567305452923551772) (lf 9297996781644673400884) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16980599019) (lf 8781650062872800903194) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293663) (lf 963856091493089308) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 12013633548) (lf 16443547813) (lf 16443547813)) (node (lf 70926621089889) (lf 140753327095916) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 1135014320561684532) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 900815593455075356) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826572574823) (lf 6936606350433440595976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295474309) (lf 3178861) (lf 14295474309) (lf 14295474309)) (node (lf 7449468943) (lf 1080990367493259366) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 7084387486198430908456) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8781650055176219508748) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 14228676692) (lf 88521223397517) (lf 88521223397517)) (node (lf 9002857885867424759972) (lf 131952670539816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862871) (lf 9372080998813587701818) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389566573) (lf 8781496943784004911136) (lf 8389566573) (lf 8389566573))) (node (node (lf 123708011454621) (lf 837756401438113822) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311901) (lf 131956428636256) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711999717) (lf 1071955127135223822) (lf 16711999717) (lf 16711999717)) (lf 141304224751841))) (node (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966160048162) (lf 1026927930309902400) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 9445602263833815416992) (lf 9371783744745506291740) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203773485231) (lf 96766150443016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 7822257251347178405932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564565) (lf 8707655914397899292686) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165847) (lf 16912572540) (lf 52229017165847) (lf 52229017165847)) (node (lf 9076653869361316282518) (lf 13423198254) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 9150593983432754987092) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726687) (lf 108862657576996) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 783718703467708456) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 9150359763266782461976) (lf 139101174472885) (lf 139101174472885)) (node (lf 16174882985) (lf 16577200160) (lf 16174882985) (lf 16174882985)) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 109964250415148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 8412426952121298173980) (lf 4228341791) (lf 4228341791)) (node (lf 16846282987) (lf 1112519961656279088) (lf 16846282987) (lf 16846282987))) (node (node (lf 94568470126730) (lf 3162443) (lf 94568470126730) (lf 94568470126730)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 9150611967044938924060) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107185) (lf 8707556834106585333772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 117658213859356) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 8486367060699206123566) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 8707655920994969059354) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 711654512359882780) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622809) (lf 131953878499386) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 9127223304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 129754989428796) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 1080959575597277230) (lf 1384489) (lf 1384489)) (node (lf 35738221944865) (lf 6862963500321660567580) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127639725) (lf 17181335680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 3277151) (lf 1269907) (lf 1269907)) (node (lf 1062946280693858444) (lf 1080987063388209219) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 9298194927933650157598) (lf 7449731143) (lf 7449731143)) (node (lf 17248952497) (lf 8781442889593360089100) (lf 17248952497) (lf 17248952497))) (node (node (lf 1286173) (lf 11678081070) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 123155906297886) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 8265105214304626065460) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 6936714450018637217824) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756950164884652056) (lf 1008913529384468508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311931) (lf 17047289982) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029808365639) (lf 1112511163147206668) (lf 61029808365639) (lf 61029808365639)) (node (lf 116061638510497148659695712) (lf 9445804931310846591046) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 1080971125435793466) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 9297942725255005323292) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291535) (lf 8781280757807751200776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519273106) (lf 3342701) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131403519221927) (lf 1117024662070427760) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 9298023796645367906344) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 15033524320) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515687) (lf 95669054717996) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 9298239982621621616704) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768237) (lf 130852622024736) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453079196) (lf 963857191004717086) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570745373) (lf 136354743648356) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175128745) (lf 12013748250) (lf 16175128745) (lf 16175128745)) (lf 141304224555201))) (node (node (node (lf 900803497552822404) (lf 3522875) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 1116998270033264704) (lf 1417261) (lf 1417261)) (node (lf 811075) (lf 1026930676673052700) (lf 811075) (lf 811075)) (node (lf 1144046262788374702) (lf 108860778528776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 35737416622121) (lf 13423018008) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 8265096202707324796972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 129751902421006) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 711652313336627224) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 131953073193006) (lf 8120639541) (lf 8120639541)) (node (lf 794657) (lf 9298239993616737894484) (lf 794657) (lf 794657)) (node (lf 141304358985967) (lf 140748495257636) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274414894044227608610) (lf 109964250382376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 7896161310237346398232) (lf 103915996946589) (lf 103915996946589)) (node (lf 1080990369708572840) (lf 1112518861070893088) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p32135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25fe48184b70ace25fa24cc903035e12dc046808b093215940d2897f9dea277c4f1850912fd126624c8903035e12dc84f856914f5427e046808b085a03f40d1449992061d240d784b7011a022c0da81a513ae159407e8499213b1ae43f744998e3e00b40108f95150e42dc36784fb093a12642ee84ca836b06d4539909d132106d60da909f130d06d60de81b4a187300c4a64a7b835e023404581a514f542ce48181af096e3e544e885691dea278c3cd89f093b710bc3e884749207276c481894ca10b25c43cb897a93b7276c0d79059210a11ca4acc50b12b14216534893f125e0fe41f4893b04e6252282cc08b0856421278ec9d90b0a3bd24edc9db0b0a29ee77a893294d302340448145029e3a5a1d3c333023a0e9a4f2c333074d276e0d7808d011606942c281af2106240c3a48f9513a2416453d84c914d1275e046808b13a70d841ae81a293a3023404590b29207240c7ca879d13a206bc841897a93a3240c7ca87b31e3a275a481cf1d035e0234044808b0f2a16140d290c1120627c44e987e108920edc1eb8169133d1f86046808b0b0a06941c0838513a227a43f085f9099d274e3978713011a06bc0458585034a43043ca888b123624643bc865305de274c32d89d793ca13244ed4903a1821e5443687cb13ae27a41df8711070a1ba4224888f120a240c39150c1882a106c4eb886d13e142fe48d89189e3b3bd42c28f950f6625ac4a8c4c912a13bd6046808b217e3c740b78ef4a17f0234045817302f23b7a85ec51d02fe049285dc36d08e942e60eb8472a16f1cac54350b5811a022c07880cf03462514219842d12923f1c4a650b3885a11d41b081a2a1633f7c40650af8a2624a2856c43705d642ae1b881a2a153226447e881ca14f420c49950a58982015404a8fe5014941d60459074980706bc046802d00560064010808b214606942b1843b0346300c4af81bd1251428e49981b712bd428649981b3125121a6482886890f7246c43d509f836e25fa84ec1b3037a278a4cecac7037a2672846c92f211a24ca84dc70701c5219e4a689710f4625ea3fdc7fb10ce0d1a84cc5ad0dc9425e8388346a12b08b418e82eaa1271c0c3208768a1031b6c3b64aed887219f2543ca8715d93fee12483591ff6211a83bc5b704392a1e83b8a8690db10d484047fd8ffa21b21a3c331068d42464a687b912d5423e38d87350f1542360d8894ca0bf075c046808920bd422e04680890052006406e80e1080605a2844c91b11fd2b8657087af0f5629ea570cae10f722a0a843d0730499212e478884aa10b11d41af82eaa1070234045855b03494206046833b0e820ed283fc6450edd2a1e54387bb159541f6447907b920a240a83cc7030ed906d60da89d8a0ef1e843d18a72a0eb19d417748f5811a0cec47a5073909623c44835071a0c62402837c0f10876068a0d4c0f1085a068a0d2c1a506da06a2836c1bf20d7203c834c90d106d419e36c8768835b10ec0d650658e0e1db2448c7fd112123d621483ac835b023404580fd0359235647888d48fff1ffc47a86c6911b2234831c91310cd41863a0878e90df1ffc4378358919f246c46748ef91e223ba82fc3fd02d1417636e8376888f222c223505b8e6a1da4157876ca0b341643d98799150d416654187a715e106b62b181ac9fab0cec7ea505786761c6c3a086e4a0ab0ce41ab50538ea23e42828c28b051a3af27eac7411fa93ac67b882931d61413e15f83f304390bc639a878c85df0bbc1b582f0a09b2fdc2868bf0a09707ac11e477386760ebc36983768edf1dcc365876ea0930cec39d83b2a08f1c7c07a84d709f1365619d83ac88ef1c143b8447388ee0d742394d5d9aba364c3ce8d94a08b1f4c217878ea0870464820c161207f0224021809aa07b04640c98376a0770e5c0e68118a073119c22b8376813b022415b80450139216e1b5846e85b70b6c1ac885b120a21ca81bc48109312bb65768ac30f5229fa81ac6cb0db613aa605c2a90139301e07a8118980703c40778567096e00d2600cc011806302c2808c1098032ffc603850318012ffe283850d17fd301660b8c0d0a063012819c08b016140c601d8297012640be187902d901e243442f502b811602bc058808100fe03f421b839b1fad40a6044809ca04f242c4275025871a11c2811c8131167239445948578e061b923fcc7f910ad408630b84baa03f1adc26848459186211280ec51f0dc9406e34e86170c9521464868850a0330b440535017814e3f767ee8850a02b148c25d4fd980763f6404950138d46133a808c6af0c95403e30882cb04ed403637d872aa017009400e900984da0202803c39d04e140161cb8474a007244c47b489592162252800c6890c5d3ffe307862e9ffb0d644328ffb923621ba7fcc42b05e93fde12f80809feb00cc01285c909313fce427890b10193fc602a80a69fdf099c0404fed8d3a133a066c43b0e6a03327f5c2ab0c953fa60538fe7894e09da7f2c80d1fc7242c40c4fe1821e0dda7efc90b104d3f76486881a9fb7237446188149fb30804408884191fa2102066c71b0ab61f1c3c740c5818a033401a4fd78e3a08c41bb4fd5886a0ed27e9c4350e820ec27e8c71b0cf23f3e11c85d29f9b163c2d24fcb81ea13e27e4c26b04b20dda7e3c37b07721122107c58f0b850816102820f00692fe61bd838317f1) (ReplayFast.packedGroup 6 0x26662c28998a18b2ee45d687a11769430e05986750ad143062c08538a16f0cec1d850b5887e0c42469c90511a5218e4448862a167077c0ee839708dd42be26b86e491ef23dc363509f894a427a850d0a1025142b6021815b017e038a851c0250435231e3f38c4c9067231c41950a1801e09ea84fc3e3024e3f7c4404add82862b7284ec5a10c5d42564728806a1232ecc2648ba6a113041c039508582e615e4841c107037d201601384ba80eb23f4402807380ea0004039507586da11b281dc0f1207541be4098ac70389418635184caa0bf08b417643af86760eba413c827121620d282cc057206520f6444883ca01b10fc0e04a8395060e9442a882d024d3e2610e834f06ed3d4614386309433162450c4f4d8d9a1b643b84f498df61dc279ec73b075d3c7624286e4910724344414cd599b60ee466a4f15872e11b277ac5730a712a0e2538a829ddf162c4cc4ee5822201fa601c2c704ed2ba62c284d095c3236c1f1888591ca221256ec3a507c5205e4448816959711140e046a18d421dfc33f4ac791ca20ea561c85f0621213e427890b10b92ade48688ae955b147c27dc71f09f52a1e46d88b30a712a0e1d2827894e702245394a7f82a214e253dc08b14e7015c0574a6f806e024a534c03700e120b6472882c94331e042b449f193b2024a4f6c75b054a054c3188fdb012927a631889e391ba22d24efc45908d20dda4eec33f067a00d24eccfdb0c61275e12281fc8fdb1fcc33a87ec90c3230c43049d58316063c1bb49d1844e083a46ec8c311b926b61cd8118934b12d42b3466d8cda12ea4cfc0f909f11e3e38d843520c10eb638d878e86af0cec1f58357075a011c10480bf0069267639787130f32196c3bc48d9867623624ccc6a709a126465708a7f15d21ecc56e498d814a261e03788199032242c400497f8d7213424acc04b12a3024c48dc80f121a200c0374919902e183c44488a9915212ba46cc43307591cae217846e81a31c64395402b805625dc46c81d703b207440688933125e02340448019005224644a4811d1d2e036c1a883f31e2a0a2c49d4919803200a44a848d992ee23647ca895f12361e6c3d8839912f625ac436842f20ea2524237893f12320fe4139893a92a30f9406d492991fa201248dc9710f5a257a481c903135a0f244d2490387960f7c50c48d98056118c47a84b9011225dc4a480d1123607244998929078a0f244a2893b05760b0410986490fc625c448188d8925324cc23180d1096e02340458f191dde240c0bf89711f121f342b4491b92be25dc48cc531125d240e23180d112be23d44a4811d125e074c85748d992ee12e404680891e320f141e4894512760aec16082130d5a1922068c8f5129202340eb81d1125e24cc1e5811d1e3100ae25c808b11b200ac48187e701a20bbc21581a985d608e433d40d181a2022c77284b90cfe06a2481c0d1011a3c2c7ca89d108e641644818475085224cc49f8949023a09cc49783f91275240e46c802b073242144bb402b90da10bc841802b12652366068808b1dca023478588d902fe3d34433886d085e00ae068808d1e160224752802b0032022c4a483a5023a3d2449783f907ea24ec139828b127e3cf484a821691b303440458ee5011a24cc0d289d10932219c3c081a9927e0b5c7a840d1835225dc48180d1035e0ff423988d901a21f7426848d9835225dc46c80d1035e1f7c4e8893291b32364481ca69125d236677a80d1035223640d7886712ee0ff43e4847291b303440d4905f12ed219e25b8569213e1592068c1a901a225da3f0d08912311f3e40d81b5921a2362068c1b5035e03444eb87cf0fc206bc046808b096e06942b280fd034610cc209853f12be25344bd8949037606f43898733125e24a43bd8923112242d23f0c7950fa22a1a3e7c1a912ee1f3c068808d035e022c0d2855913ae06d43f08f950fae25c44ac89288fc31e5443387d18e3240323e7c1b512f603440d7808d011603c40d1843312921ccc38981a912ee104c1b781a50a7e1f3c3bd891914d2246c497888b21691f3e3ca81ad10cd1266046808b215903460da80d1129a3e540d484b709323bd42b6897b0f461c7c8508971035a25da24cc9f113da1e8c4f48719035a4282068c1b5096e03442b48ef521462762068cf1d21421e540d481af011a02242c28ef514d21f844f690c1133e1f5c0b489e901a2033c1db89dd13aa112437681b7911a0d1a0dac1af036a420c86141b5893206bc0db9083035206d43e385851dea27b20dac1a912ee3e5438d81ad036a42444b841b789a206d60d481af011a022c0da87c50f9e2a0c56381b7133a41bc4f64499a14225320dac9511f2a160c6018a72835b0e7c80641a9920606d40d48a73180606d448181a914e61344565879d0d723e520d4c1af120606b4268808d011612643e881a9036a240c25b89e30ad23bd224cc1ad072e06bc23a842f216506d64c681ad12061d240d7808d011606d40d280f103461e14216909c836b24cc48184b71dea15a448181b7132225320d6c903093225fc0d681b5130e26463e884d0930f261c4c6c5831f29261e481895e92ff126448181af12fe261c4c88aad131a29cc4e887cd0a162b0a4c6c903180612624c3c49912fe06bc48189df131a300c4c389d10f9a141c4cc49df893206f42c185130a123e5455b87cd14dd)) (q (ReplayFast.packedGroup 6 0x473e142861114de473640b88a8a39721dc45d51c98c2221da8e3c4c5223547168a6881900d9470e1c980d0a383030427150a9805e086a072c48d21523fc206fc0e50036037a8dfc297048a29bc8728a68a37b206c40791bb850a024a8dcc28b012518ee31d84baa36f149437251b5a1ca024a8d9c8d1115616928d8c1850d8d46be2188892a35b0a14537518d8c2e0aac8c651ab851629bc4068fe311a946a64078096a34f095c03e51a58ec61b92486c815101a1fe47f1890ca34700ec0f380971fe73fcc80751a19216206c40780948abb13742ae84f8a33f1d24324519d901a025a8cdc7f30fe21cd43c95199886a1d043c950998b66426288ecfe722352356263911c90e323544385197812e46567f98276a32702bc02f8376a323135c27c518f8c2e463634f864aa29b131c8a6518b915220c40925189a27222b28c3c51b0251461628c85369fc3045c7f051638a32458a8c1c817012146064068090a2ff1ac42da864aa2fb152c8bdc8bf113545e644b880f012145de382876c855301141548098a2eb017403f51738f0215921d8c745076145c607b80fb006945be416881f014945b6055916b9fba09da31ac7510d1a18d28b4c1e704ed459e36f85baa2cb172424a51638ae214da8b0c05d0069457e3a8868d0c61457616491271036029a893c8510c1e0b248938876a2b7038c06e870b04260e4482a51599002225424551578592405c81e5155802e02ba8a7d14f04ed454e4568536a2a343fc03e514f90b222a28a6c04b2031452e25a867a8b3f07b42cf514988d60782363c1552265091e363824710f1451e16b8276a28b17e43f5514385c20eba8a0c1eb0069248e28d812690ff21fc491513f8c6212b429c511582aa445250cc523143144f63c087eea21b011c886513b91ce199289ccfdf0a3604940088872a26f012c0375135874609ea899c0bf026d44c601b8090a25f0b94819512d9f920cb2895c4f3124d44a63078872a24f004c13b512580960292891c29f14dd4486085811306ed167e2d785c70b3d447e17280b2a23b012c16b80a6a237012c0535119802622a288bc0630169445605f80dca227172c11e50bd859202a281ec60f059209e2815c5691ff71d0421a83ae9f8f0b447f84f3d82fe42f4605c00901492ffe01780da93a31824168866684d3172481b425784ae09a41bb492780aa122a489c063015d2446025880d1fc6029a486c0a7001609da485c2c91fe1241616480a691fb00dc7fd48fb81e240f247cc05720551a8630f86a091ef1c544e848f185024142472c0891815232e2898bfe841f1c5410745c58e2a17122e1c7150b851c8e38887228ef71c4c3bd477d8e261df23bcc7130ef1123e23d848e891311ec244448d88f612321a1c33106850d16198834486930cc41a4448b88f6122a450c4151f8d224e19d8f3c90ff224c43f484d91262132444c90511412096482882490b3222442c4831911220c2411c889104521de4868876802b243400a48c991e2232a461c91311ed02ee48980ba9173244c48848ab9226232243ec91310f9229e4618926910f230c44348a591ca22aa44cc8fd113121ce48588728feb242c3fa48a3921622e2363c8fb0d8d228647c86c6895f2294257489f914612ba43bc8a1095d21d645384ae90e7227c257435990ee0d62438c87506b1209643983588fef21c41ac40bb904a02ea00ac7f700291fd63fa8014a223055c04d4ff189823fc20d6c71903592676212899c933f137c4cf42f18e360bc2822c71b208904e60468138826b023409a413b811a04ea09ec08d0279126e240849a892b120424a40b5811602d23c5c71b0f152fe61c28bf8876b0cec1da43b386760eca3c9c71b0f251e3638d878c826f023409b44e38906138a04fc089013d026604480988f231c6c3c84fcf8e3a3f3a2e9c71d0ba5125e24084968b3f12142cf41f1867a07c2059c08b016502be04580ae8137022404d4fcb8e3e3f2a27bc71f09ed13fe38f84fe89f31c7c27c44fd8e3e13f2887c6670a9a238e47188bf91ca22fa886c37702260d3c06d510b89e612bc24588a1121a225a884c2dd06ed239e46188e6a20f011c10d510580aa11ec401881b112e01bc03880a5014e122c0758423044a3fea87fc05921fd440e1498092a2031154171832ca1ff016c1bb50fd8c12199a7fdca6900de0e1c7fd50fb8526025a87cc50500dd202e444880a810f09b4042c085002e021a87bc4a521eb1d6c29c50f380a229a284fc1070afe0712801c05121992a0e1ac86c7200621c2110c2210606427a110c4a515050866110801d043102c6045806105ce02c2878c39701b543be26c8528a1db06541bb50eb801e04a2137c26f06ed42563fc882e90f30d6444988789e931fbc7a487f090532434414483ba12a20ea874c39508d941a60e288afa0d222ba873c6050c06164c2e950dd8116148c0cd90dc9e1b3c3475381451d313c360a781491e194396401880f921a203a871c4450ea22eda870d0911759437e3a88fa2a19f433c0484fd386763f4a29dc50f0a75437609b8023015d436e0a9814b1d39436639f83aca1af1d6c318502da05a0c4286ac057007e01f2869c78305d219fa1d8c33b08660ec2868c09500a200dc867c80f121a200c866c10700dd3a4e0a8815302963a4a865c9f5143a0bfc50a50c98eaa2eda863c75b176d) (ReplayFast.packedGroup 6 0x44ac02a925111394cfe02884f322fa122a99ec51b028a049299dc1510aea146487a52e59fbe409c0938275106705ac41952498a32228c7f1857523e605e40249248924f22547f18055124e029427692e4891b01442465339848a01c299bc29f0125484e01b814f2425277e05781e100be01844ef533581fa13e2999c5b50ca14cc60c28912a65f14e48c1d183116d4cb62c286b309954b869708096a6570644489532988b6097419751f7829e3436970809480cb01948fb404f809e21ba67fcd0d0a2233fa993c249251e0d22992c3af02754c8e24084baa643163c541531f80c6125a98ec39708e14c6e07a84faa6330db41ae8118a62f22ac480531596522c742818b1ea403005c9004951809600dc4a85313965214345905311808e0384987c02f04394c361dd8b88a6171304493407580ea2042984c2a1012d4c1e3828768a60b156c21d8790a60713e446552f987a60f641e38d3499df33bc1e18c3d077231021e1ccef077a0f0c6784cf585564a8a677cc3f19de0f3c67a4eb99d723ace97c8eb29d734c0414982911d714c067618ebca5ff4bfc67d8cf3077233e297fd2ff19ea0f1467852ff877e0f4467752fd88c6077a077c0f301de00d24c3c04b130e029a97dc0391c0d4be614f8ec29e7b3f7c7f184c51e791a6e34d92a2a5ef012c02a8e5a9eeb03e401a45cf8b9e126a7b6c2a505463db2761cec31f160a847b84ec385360a5c7ba4eb39d663b0c97ac2951d6d03de07b8034a5e7012c05140ab80aa13040554eb3853e0a6414e8eb2a5e312d434d8648a47b1bbc91e52efa0f623b2976c87b121d4bae38e871b0cf5362602580709aef019481b4d75808e036a6b9c0bd01b5300625884b706d201a44ee48cb9802232c6b985090a0a35da6b9cd750a1e3622465c5111196142c6b95263808e037c06e833924c54ba635384caa5cf0a7c3448630a5cb05ac2b352e398160492970d0230a6d4b7e28d8538a5bb015424652db886e0bb296cc31110be21744078fe30126000405152d782820a7c04a52d581f603c403f52d3807a48b24ecc9d9012d4b4624f84cca59f061405752cd830a29ea965c11525930d3406d52c78c1e09ea962c05109154b0e2f3821a8273148c09c50458aae411436d8fcaa58300d44ee823306ed4afe39b873909754af61cf8118a57710943bc52b9802e009410f52b785d24ad60c780b2a5670b2c13c52b18942017413452af8e6a1f1c3b452ad8e662792955c1d707ea11c2954c06320654a9e3978778a54b1d447ae47c58f8a10e433a82f08cdb19b43c652a38c2e1932950c73507594a7e35784ca9deb146477a529d80760a8c049529b8002024294cc69f0cf94a5e21d8792a52b138c8ec529390e6235c31848e5808a2392948c6170c914a3e425886aa46748cc8994849849221242d2528d896a192a424c8ab10914a2e02f9038a5131c8c83e8448a50f148c942c15b22654a0e01b9281829e024289ac851101e183c14988770126145c0029135027549fe0a4851b0a6d49f60aa8189226549ee38c85fca4f30984155832ea4ef06440574833858e02ca0c0c833030149d6235832ea4e705bc05240bb81761fda938c51b10ed49be7f1885ca4db0b247f190272032002c922526b8a4606aa934c287009640f416487f91042028a8abc2870982455a933c6170cfd499641188a8a49f1c2c92752359fc648d2931c0bd06ed44ee89d8874a4c30ebc3a184baa4bf472c2a552598596496292ec03922b1496e279854aa4b3183c454883110b2490292bc0350192087a92ac23f0651472625f91c8833f067c0575241a4820492929c0550982029244fc899113d494641191f2a49f084c82a521f820e487a926c60f10ed492e0d08a72a493152c2768496a48f0b4405452458c1e0a1c13b52438c1e09da8f7c13b23de04da47cc05d206e23e424b5241801e09da80cc4c7203148fe3a885810a7948f61bf8722a4770b5c7f8523986e20bb291bc741086a1e3291ac16b224948ce219813aa463405c8a3522f91721d72916c2b1205148ae41d81bea4530b5c8b65227916612ba912d18523e6208c45b5223a28e3f747f8522182de449290fc04b23f9166e11a859b03e1483607e84fca0031824800426f84b609ba8a9c51b241a15d47ef9152a43b130c4395109815e442481942e785ce0ba41bb521b8a0a06fa90cc19f03420dda884c4372211137e26f84faa30b15d48c25217817e04ea909d213200545668018051097a13cc8ac5215897604ec3a183aea427200c4079130a423082c01a520f86ba069a906c1730a3a0492905c61104ed482602f806106ed43b60cc90eca40f3fec2b652058a3605bc0928827037d45be28d816f22de0492901c11521fd4806012821ca1cb439480151ff890240828fec1790af247cc8fdc1bf23f32b1c40f51f780ce0dda8fac27f04ed47ce2628179014947c602a84c102de05047f2c0a51fca024280ac617011a40528f7c433112547b61c88118a3d7041c89b45358ae614d27f4c2c903ce3fa28f4c03d0135479e2e485fea3cb0ac404f51e3852e024a8e1c7012385478601f807ea3bf13140bf80a88e1b036c38680dca3bb02c44ea8a7aa3b70e3c82a51d98c36186437251bd859246f47f851d781b603743869054a3ab123416385bd0cf922c644c88b0a3a713cc24551d18516451e30881e7228d))) (q (q (ReplayFast.packedGroup 6 0x1ee494453bb8dd21c8a9dcc6ef06894ede1c693b58e0e41529d9c7d907321f429d8c0f103454ebe1468eaaa75b42fc95353ab88721e429cbc79d0ef71cbc3bd5395881610c41da51a7886219fa0c6c18d0326469a9c9c14526c543ae8138fdf04f209d425690eaa6ff131c9bf535588724a82858c51b26aa42c404a537b8e661dea67ac69f19e94dd640d803723514d7624e8268a5e710b4238511d901a3f8c40a87f922390e4e1c9870120a9475626091d4a5b3221440952d5875a19ea8d0c2c7065938e635a87650c992c7e14291a092bf1204241931a91f3258c4af803490131f0c3e8472b87321f34395404f9c6e38e40278e8310123bfc02b8a7b20b223e4251890b886e01fc04092d5022a08b41bb48f9809e00fc74148098d7a3e444048f5d0d723edc222804f1d061a1405082c911f23b2c01e809b2052478c13f8b7506220bbc339885d1fc6242c9bd48f98d7a3e4416488091eba1ae47db84450d0a0a1496c831102d605bc0bc885f1e563ebc4078523012a04fc899480990123ebc2c392f30999238e3c281930ad1202647184c31011238e0278e8325e614642b886bd1f221a1458f805d11f2125c81b8eff09da16f43518fb505a2238c3bb93aa91c719a44718548963f15c429f86bd1f223ea42798b1f1dfe01549ae901910114d7640e889922554b369ba854a918b208c4624b1f809e3a0c02b80af259a062c79584fd179a072c8f48b1f02923b2a979c04f09463a0a92dc51b074a04a484a92b2a3c70fe423947c188821d543e051ad8a32496a88cc14f012923061878381062120ce0f3900e869700ec8f141bb828202420abc245052e0c52027c1bb0d7a3e440ab8ecb009e3e7c14d86b91f6e1104460404f82ae3b2c35e8f91069609fc5378815101a1fe47f18833047e09147bd8351008e013c88c851b235a3bfc3518fb5201e184400981e510e6087425f85d50bd23ea4937c063206d46b646a8808a2333ebc795815d26ba148c77f9133059205ac979404f82ae3b2c35e8f9114de20543fc88170a321a8c7da900f0c22130c88c404d809a013a1a5c34b10671a1435e8f9102ae3b2c0dd828510660c3a1a5c6bd1f2209147bd8351008e055c76580370d7a3e448dd88150ff20a1411f821703ca403c40441bd809a01b20ddc85f101e1af47c88157235a3b2a0b0c34b04ca085a0abc1571eba058479581bb1dfe1af47c881bd1ef601143518fb5229a0b44410886127260c4e0ad8098837b202401c86bd1f2209140ab8f5d03763bfc0258685229a0b44410881d103e21844948ac7062601b422281bd03663edc9ca939682af058479586bd1f2206ec77f868502ae026c04f804504fe3dec12286a31f6a43268a682d124dd05869d386bd1f2206ec77f8161229a3ed435390411eba11cc864416180864e9c7cf81bb1dfe4eb47ae816101354eb640f8ac70d7a3e440b793610b024eae35c8fb6a7532414937d26f061d4e76022939ca74f059c81f539780861af47c881bb1dfe1a9c04c8fb505a24e5a0ddd3a303763caa9d1c15b207d06ee9d18f9f03764e9602282b320514e8e8208f5d0d7a3e4421f903f027e06ec022902904fe230442f885d10524b9628d83a50252003c972468389661a0a9d0c04501354e7e21f8151213d4e761598098a7370184176536b88824daa959c6112565230635e8f910d0a0c44419c2cb10131a8c7da41bba0823d740dd8f7b099a23047d480430ade1af47c88f5d013640a49cd8809100e2184563939710664e529cdcf5d0072400a460c56f0d7a3e4403192a9122640dc24b82c702d619cc27685591f6a3ebc26185190a9623044628861107a4e5c9ca809ea733018c489849702d613b42a54b558b0e13320ddd3990bee17a47bd81bb1d961af47c88039048a1a148f1903110220b1c49480710092012c8198efe83771af47c8824520823d745aa939b00e62024430939d16a210fc0dd8f9f02ce2c3a9cec6bd1f221a1421e831504fe0a540fd809f1f3e0fd45a6539b820e3d729ccc5f71ef61af47c8824509922d4a3fdc7f70df21fea9cbc6bd1f221a1413f9393061e09147bd5395827e40340b38f9ea7271af47c8868504fe0acc85a8f9e91f3127c71b803f11f14e4630881e7051619944748276a6ff4dfc053538f80ba0202864cf9f1f6e1dbc22190c8a71b12cc01a538b89e62f329c4c2e525514e1e0888084a70b3b2c1478f9ea70702fc363852527031c3427580dca147005c851537f9042239c333448d897e12329bec66511d32164474537b9f524de624f937780ba40da9bac8c5104602929b9c04320514dc628d816f024d4dbe01e9028a6db40bc04a536b8eaa0f8a9b4c16303c54d9e1428ecaa6cb12a400884ab02520e9441787f904f504a61d2814b02514d8e0b781c1106e20d44148fe30152028c252800902494d860a8900ca6bf0d4410b535d9e563ebc9adc15d21b94d660b1846308214d5e12981eb042d4d560a48124a6a7408c04a45b18b7216c4372510f815e40cc0b582c7221d4d461bf8348a69f1d6c30489d890f30ccc20f8878a69b089c2e2534b808e0d4410e802f067a07ac88645c58b1e17129a4c3fb0edd249e2608926a68f1274265855722c94d1635784cea68716d415b901aa3ab01547f1889523aa029a43ac60f05220e942578875105a1fe4094800f258d4d0615c809ea4a3) (ReplayFast.packedGroup 6 0x1d612280750695198e9a693970cc5521e2bc9486a437140490d54dd828206fa9f6c57527d9536e1d290eaa95b02f4a5641ed890a07b401a54118d1a504232ac6550a9153663f08778a05f40bc99b54d7871a0dda7f7c0411fdd53560319037255208e496d54c9a9924442a69d03508ed53460059242a99f030427552b3874a4aca33cc6750cf217f289dc609227553360b58912a99713b40b5940aa993005c96754c7815e008c06d838d03b553161a780dea9670a74a5954c38a3651daa59c51b2965530638f871b0ad5453e165861103ce453aa5fd24d117552f63a88f50a9771d6c0a58538a97310ac237547f88560bb2a20c60927a9209e0a19441104e51fa834c5752676054483454b78c1212fc43954b58fce11caa59c75b28ed4b960a592e4a9631d0c1d954af828651061d29440a95b02fc0d34c07933e038c06e8391180d3d463078f50a8d30b2ca3454ab847e0872570c44115c152a63048630a27f0a743ad8151227d529e10e802f01c5529639385fca42f056c90b51b38b1e46cc2e154a39186234447b54a18ee21faaa4fc5192809520e08a9482a93b0ffc10e523986da48e2a4dd0272489526621683f908d9525e1e89070a92b409c921549390a2490a061c0c30069524619c833d0439523e001933ca91b059c04c51538006454aa45c26304a60dda13ec3a304f952260ae813aa90f13cca37548581e20ddaa41c34f1ae942d614e90b4a90310cc205547f82e651e2a3ec60f051a45a243ac51b029621d2a3dc43105d951a61419468a8cb1844a32547982864032a36c29d21ad3ffe1438ffe8a6f146c29b46358d1a1114a368634a8ef1824344929295c30a74346875315c218c229bc1450a6d51d69f288ad267551ce2e5904aa8e30a0c0a183a525664254a20546f82e614742a5546da8d60c524f4d33b0eb627a2a35c1b510bd51a621f8143074a0c44875885c8fef21f43fb5467817e05746ba525f8a3215d492f53d78a464f5a96dc91325b64aa2a32c2cb0cc9518e216846ca8c3056c9e5545f82a215d499d88af201951762c084430381484617080b3085a0caa10ac215242142a600d90a8a8b70ce419e821ea8b312747e75457a7ae05a2a2ad023012d067e02f819ea8a7146c0a48538a8a30d440b1845f0821513e25a864ca2130184884544d85c202ca0c5c0631226062c884544b8e3a1c7c031849aa893054c7ab44d789ae13aaa23c46504d60cba905c1e7241546160a79184a88b1474439521d8a32184490e54438d624ccaa20c51d02e6049aa1fc33f067604ea784c1491e1150f6057819522114b660cd80ae87c3025c96c83e0a8770ed42189032a8731acc3285437817e0574023835101c550d63578650a36f149c8db510da2824432a19c191016550c600f8033042d50be3859054a32727548c9542d8e3e03f41bb542b881204bc20854298eca4a8293dc71d24f5509e0b1912103b54ef622d832ea70705549c1534f854a4d3a8b7c14522dd48160a29204a24f0a1c89350c38116430a99fc30b2779496e141925aa163052485852f9897a4cfa928c4c124a10f0e97c83c2a2af01548ab5153828a454a8d1c2852345274634489d0a013128c804433580720cd2838c37f20e104a628d8128a6e305149b848e38b12238a9ddc7ab27754d960099364a25713048954f6d853e3db2965c03f259530061b38c00a4f31ac493c52ab871a4aaa8bfc2ab22fd40f6143903ca6bf128c805459d8b3a4d7a9e7c42d279d4d5e0209356a72f106c9cb52dd89824b729bdc42126f54d463779350a57b03d495e52ad88424ab250cc18914314ede1fb93b68b3f18742cf499f8e3e267aa12c6b70c99508e1a88218a843184413d541f97da2ee43d78beea83b117c1974ff780ba127c7fb541b893a4d12a0cc4a32689505e07881aaa82b161c80f5413893e133aa08c4450621503e3448664a81b099c042463391ae18caa05c5190a95502624f83b0a6bf1d0c3105187875a19fa19bc3370666461a576caed0cf5275e023935e866b0cd419889d6830f05641d481870269501e15c9028a80b15e427984bd0a953b9602e849f007e3b92a01c58709a13fde0208ff6a803128c26753ff94f64b6c82c53fd8b6a086a9fdc26d0946017401f8080a7a3128c9e853f9873e034287cd0f909154fde35784d0a7eb031c01a53f39f920cba9f8c04b23e54fbe02490cca7db146429c4f1d89063c729f5c15b21b94fa61659030a4ab0b1c92a53e78d56133a9f2c47b0a3212f44395143830a149c059914327954f8e33e86810876187c9f0c55b075949f6291927ca7bf1dd433d53dd80a2474a9edd1c9112d4f66262924887631adc267413382660ec2038c2450502012c01c8070a59b05e426285750a324b329ebc0bf02793fa626280a480e301c44008fe3100621447f44fe785923f9c48244af8d7a134a247c4f300aa11ec30484c70a3215c445484af10ee208c45f88970a92123c33080a6a7ab146490e53d3852e025a9e8c6bd099d242e02b8a7b121641629e7c1cd26394ee61f891aea0e34ee4838923ca79b455404d53cb817e04d28a0c48100ce45028e9c4bd23a54f262c584d0a78f19dc25d53c58de21cc4313875c9e1b1be41a34e939d263c32107c2290cb2083a9e1c4b710ce07342b453c187121c8a0d4c4b9011606a417753bf86a2087a9dec3810dde)) (q (ReplayFast.packedGroup 6 0x92aa51c7150b1e528aa41d48305360a5c7b954839f0e0a847b75325817e520c0468ddd19de40d402090ff264a03540868377291607ac10e80350e123c72992c0bf206a1c34a3384eb09b24c926eec6c92a7933be37186d109d5319e0a48ddc878733bc1e18c6718c20eec6314c67879a0f0463353bf808e4efa079c0f101e602baaefc797176d5776a878bdca927524c40d40f783e203dc1bb55dba06610dc05755d98aa612eaaebc14901215756025816f22de000c4c64fe980963fa2ae9c6ff01a142865ab8b5106062d2a42cc285223120c641888592141555e41488512aae21da16dc0eb05b5574602b836706ca0bb481955cf86760cfc0c281550269573636886e306720cfcae5c4eb01c55726002900eab8f058c19d833908be0abc20355bd8a460cec19f95bcab8b05949a055c386ca0baaae0c4f312b956fe19d833908be0a9c20355bd831204f2addc84f061d391e1428dc09baf0b2c6eb48898596391a273c4e71111375e1648dd6ab731d9432455b7808e0aeaad4c35b06d20ce419f95a8ab6b10fc50e55b386760ce4a1fcb89172e0f145db5161811200f48b0526b86ca0da419d833f026a49aca1f55b182d64f5aad7c33b067e05ac0b781791bbe56bc717529985ca185c94c5161867a0cfc2409160836f0ee40db88a0ab5f148c09e4c7998f20f1463355ad86b60da408c55ab820e2be258ac33b06722c5c58a83b9163156a608c80daab4f0ae404c55a581ba0e44071519d851e4672ad1c2af04c216d4a218403043152261af836b08e148ae9158072875702fc1d594888a7b054429e55a1a7aa2032acfc7f30fde1ca43c28376ab3b1394a1b4753854a1d4aacdd53f051e39e2accc0bf02d145a61449168ab2f011c153826106a2565a872c03721ca440aacbc0e3005e275a5ffcbff13ad0ab602182acaa7f0984a9f518f84c216d48c750cd80724332acac3a30279564e25f84f327ba1ddcac8c89b117e1522ac7c523033604daac6c2b126e5562e0cd93d6a11f0a2c9054d718d0e1d443bb8d6f211e35c2ac4c0bf2911430628d81452181561e23d8519113f227c9ee53db88f64f7428c93daab0b0e24124453d8eb614f2ac1c6bd09a1560628c92f8aaff1a1c3bb8c148a9f12fc3bb857709e6153a984c03b261155f646b862ea6fb18449be920aaaf70a341498eb4aac3285c0fc8a2481eb03d427e542183ce50829dec28f05163dca84ac2af27790ab6156948c917b13cc0b9946f0a3a050c45d88bd10522264ab08124824742540914daf9b5e36b41bb55798eee362aabbc6d503e13c260a78f08a3af03c48eb4e4d9c9639341bb550d830a5432840c6cf210155d627984889bff1ddc5ee4dfd9bfa37fc1bb557392be159235ac2af0d6954a609e813702b20eba35ac6b52a5155c62ac84f89f030a4c7c0505d8da64172ab7c6cd0c4155b61e88c50aad7161480f556982c60d4420355678246049c00784ad04f54cf6935813a84bb0ffc070425184ba09441bb4c0b82de302c99e55659132214aab1c05d093e125aab0c00923a5557e960823706ed55761478fa2aab30d7caac43ed843242a494683eca31f1ac4328864b231e0cbc19486192766556e7e785fcaab30d7417a5557894a129c850555587464f5aaa9c16308be078aaa8c7551de9553e18b85fcaa9b10a4196554b8ba617f2aa4c4c7020e0b5c4c35547898a2632aa2c4a30761433e025814f219d550e05f815501b53c460a48f109f030a2c7c0554185163d12a9fc5b505b154f636b84eaaa7705e49295203807e02049018084aa73549c194832f085640e498e5537885e19faa9acfdd04f1548e161832885bf0b7ca91553380ae54c601f9008aa5f0574899552d8b0a134aa95c71d0e32180aa94c461065d549e19c833d042d54960b59252aa470b8c1bb551980be10b4a8c55218d7a53c2a8fcfc90651546693d9518aa3b12142cc84ba9f13011ca48802500be3e22a8dc45b0659546610e94d78672535aa8bc80b226d54568358090a8e70184a3955138f2e41c2a88c10128cd543e3ba90c50f461ea45ec54a18d921b4c38d94a0aa1b05640ed51b19dde46c2a85c6c90daa1c642dd85faa43b149c1d78134a33b48740a9919caa13098435d832e8ea71d4ca5451b18d7a54228a1d1b102aa450aa84c2e5223e404c26881d127c617941964ded9bd637b41bb55078ea252a2a82c6db0ed14dfe3bb937eaa0714445f5498d80962632a80c71b0d0153fe1a6837687db0fb409d401d805e007407154fd8d0e53e28f3c49d23cd53ee3438be6a0ef470c83b80d0a9f31d445f354f783b213429c3c4a3270d4d3e343934ea9eb161c26954f38946044404354a98d0e52a2a78c49d099d539e22f94e6a9df1c6438d87f085b30a9ca1140a5898e012c40688111fc624a405280a705b201baa76c6bf29d1514635f93c8a1d70a9ca2847838d7617248758d770f063f22a75c2d7121b243404950eb8d7643aaa74c58b09a553460498815101a1fe47f194d1014d4e3e250938ea9cf0a9c197534f82a64d3a875c5c904d2180c6bb80670e520ddc3c1c2e30f061a0247ec6050c06164c2dd42d981d2108c16c88fc828f0e940a390eb2339539611b92c08b6f16dc2d786e4a9c7053c860c7512181538601f890aa9bf512c0318481011600fc4ee890aa8cf0d44a3350f980a243e29a5c1632695) (q (ReplayFast.packedGroup 6 0x1342226c2ad008648b43b786bf0fbe134220ec65b05b71de434a825991de248207bc06b0231039e02193a320520ab417b904117c22fac35e8be701ee039c3ca879f0f721edc5f78bb717b63fec217831906422e8c2388b8316b60ccc20e8361044a540a07bc38507122edc1908b5a81cf1af45f394f117c22fac388804301364e8c81482ad05ee4104aa688ff120e23bc34a865301ee2edc18c832117062d6c99393cf0cb608945d18be317de0ccc20e842f10de039c16d8b45147a03b43c98eb117a503de17b86bd17ce010c04d8be117d6553448388ef0d2a2424448884b11fe1c4481482ad01ee2f8c32c865717062fbc18b8ffb16b62e8c113833311421054437824d1726113408192aa81ef0bdc35e8be70086026c5f08beb2a9a241c47786950ca6242444894f1274640a415688e504b22e0c18b8fcf264e1b345d188a1082a2e4c224844d019e4154585835d036603da12cc43d0ca62f9c17b82c70cb60cb45f7825904d63fec2e98ba30d9a2284b20554d8e4648f43768b9301b22f229e7c2290cb24f3aa81c2db168a28f42c653cf8d2a23b4469907b0b861b0c39140f781ee2d12993cd95086255325f0cbbd11ca0ab41c98b9305ee17b499386f917c14c9e2fc85ed0bc22d6c5f08be306fa07e41139326a557033c5854a3da746010c1568d95174625e404d902911ca41040448be709a2133c2c292ab176e28f47d187a70f722fbc5f595d90e7a17e43c6867706594aae18c832125564c742388b8316b62e4c5858379073208940748beb0e2221e4484923d0f3e142c5f7855717a528f61dc8b93019e0e4c5858beb03661ee451e40f7a746010c1db8d951746026c472904101ee540c5db40f7866640a447282f7076e0224191831906422e0c5ad8225083a0b6c07d80f720662ba40d242db97ce069c0d184d1014216142ad855925e64f3c5f78bd306f22c2c389865b05b5540e1db83b91726036406783931792540c58540f792f20edc1b0836906e20dd407d847101ee2edc36683b92c8341545c9563f9b2a0ebc05f852724294bb61b5835d04e14a1615e9028a4c31464262804b22b949268208f60a40b20c446f5179906222da41dc145240a05bc00181bf107647aa8acc523250a485c0ce939d24c10f5e29193d72a5e40aa1e9c5870322067c05984d107a60f5c27d5097806e45e496e507d898a053c9244cfb893a4a7a679c6a329e133c601b915889b70a348a343d989b6136409d43d78db6147cb01856887a7159c2b585212c050f3e1e783d307be0f6469d43d3879e33ec1ee8cf0879f0f4c1eb83cf19e5414646988ec9e274bbc34a49e58e621d7497689e49d631b6436d84ff06e2174a69ac38f276928f61d28f12944f0ce41c7837687b70f6c1e48d3494271bbc84b923c9413112483e923c93ef414475849f393e6284c4fb82fd1411284e18382f9147927ce51389f30602284a69bc3bb07aa0f3469b54df86be0dc408c4f8b851e3e2a6afc7751abd51ce12a9472a3cf1a8c8f35499893e537aa21c1c929314ca615393288317512c0c551c988f647224e8c4c713a120ce1408832a46702fc91944d78dfe135a9ddc2ab2885137e1c493ba81f303e426f510589824412887c4c3221d48560469214a4af011c92b515d850e4572b1ec73d09754eae98293ab016558ee2bf8d0cac734de401e94010bbe4e3ab1bc0bf24664c9294dc49d263d492692492cd101a4a6ab1ac0bf02b6148c0b58136ac6701543c080e58cfe19ec16385bd01c912be24e84aea3e713147f18873001a47cab18c0b1256e464ab17c5851f3958b630484c3281d52de23d94b69e330524263816f227220349408001000645ba770cf192a663b827c5c293050a3e2a7f3c001000a3f9a99cc0392671547e897805f05ca1a94908951ea51744bc058928aac570adc32556278ea2589ab14d0410b19589e2be8bdaac4b128c809562395da0baab10c67b15da4362b0fc751177958762228fa2ac3740d48bb52e78c124b9a8e8c8150ff24742b0cc6bf0b19585e24e9060a48f131c92354eb806e0a4c4ac51db852653aa8c8c4951aee4642103c20723b5585625196138d7253a2b08d5d301c1583e19c838f13a958361858b48ac1704440b181daa613054c98456098076024ab03c51b0ae205fc8be56059e363e3c0bf8ef0a93b527410d56038cea10e43c650678e06419c2dd4f6d8036008c0404ec39eda3b0aaffd5db05d9358637184fa9abb57fc6b08d5cac03357ca0f4d61abfe58026afcd611aba57fc6af4d618f3e1e9c3cc8d60ac031ecc6cc55ff8f721e8caff4d5f8f3e1e5c6af55ff8f5e365aafec3690dc613e2afdcec700aa3a429c1c03f270557e60b39340a17b206c85e5225a30a053c91288b70002205c94043ab8a4e0eaa8bdd1d322f65012a68c29f05925342afbc523011a4c8aafacfe3203140b6165828510b2111481640a5901a3f8c8a680a4abe720c445455f1a5b2066cac5806128f602caa36c6090d1251b2af7c19b0ad153e634694f8a27b162489e469b8eca1a6aaf6c03d280d57ae14f9119102a204c46e88b322be12b4a7152e98b0a4ba2af4c2870592457ca359410abcf244c2668559263d427e563909eabcb1a7426855e3806e025a9cec15f2739453e140914ea2fb1314279917d261557861cc86fd2a7b1f9406854978f5e525a947c345251e) (ReplayFast.packedGroup 6 0x308c6ca83390da609447fd8893263a1dcc5c4823d0d760e442368339263a035416e87e9067209441c8943d035614fc2ac8cb914420f7c2998aa487bf1ba4212850314022a8c55583df146d109655e8a3914062ad41efc38908490b7623682510bc2480c08c4133872210a41d7905d191a11b43a18ffb1126033c6118133263a1dcc47a80d5063208dc18f82dd171206ac32695730fca156465c83df14432aa455d850315d50f7e4ba8cc314422a8c1ef862b1f3d330e281895c997326e44da85031391325664a8db102a236d264ac14f02a637ba646c1cd03a6308e2148c2322663652611c4b12c7d307621483ae9837306c60e8c8d0a8e327260ec5450a86325260dcc1d183615046114be180c202ba5efc06105ba02d25d8c0c701a603545c488f912ae257c280895c974b1b2c1d74b9f973a2c842968b1c973b2cac5e4852f17b52e6e24884fa972b19648d9477383d61dca5c8c215285d2e361c8833906ee08bc1158b8981a64fd22e0c22f0b812e0e45c86e90e622dce146875c96e31cc421092a7123a0a1c9174a838e6642fc16592ba947b04449c149a5806e433a33bc4b50ada269433b84390b0a1e32461c8b7107a06fa29dc51b0a76514a417c57d0ea2514a415c7511de91f860b58fe88efb05e4aa3475989824c2cb1984ed096a45ca3a7c61705ca4a642ec80b30cfe033432440e580aa130407246eba506053c837461582f2491a309c20d1a69170611580348b7f1bac39144258cb61e7c21287230fc21df2277c73d0f15132e34e84ca891b022c8104337922602bc02f84fc840700e403641ff840600140ff4171a06a43ba073c49d29a902e60738a3d0eb6010c91693a31e56010c91693a3013604fc0738a3d208240a45b884ef0c2602e430a416d81563f7413a41298c2248a205cc1e7074a09fc04487550a361d643a780b9024e20bc41587f91132508413a827b11860b1c303812916e64b742de867d1f8a2ba47e0412989a202cc20e903301f615540d38fc121a63f0a05cc3a504fe05ac0b7816d02e22dcca9980b3015e447c163831b05c20b7402f827510a6215444c882d02520cdc05c8b831ca2394c7278e8f1f8a0ddc24683790b7e17045414b8395d23eba30ac27f0a3618540b5816f0eaa2dcc059891306363ef45748fba96e73c144468f068c2b184c1d28127105e1fe4a108755118618547d748c38d7e1aac7e2461595d23eda309c8e51f061d544468f8489df28f4021922d01ce4104814827f16e223947bd8579295e20a445d882f0ff214740b983a503ce508413a827b094e184c30a946f0a9a1c5c27787550eb24aec48e8e35118522f625e88bc96e31d6c7ae4b51aaca4f7251ec2ad20823d4c156804301ce48b47cf87511f461afca7882ad008648b47cf93a301ce28f428d87511f461afc5748f9d02e63e6c23d84bd297e501251ec2f70d7a53c43a8860f1e463e8c23d8ae91f3a13cc25e925f2b0e05e47708e6691d73dcc1d28f168b2f165c0f848a18dbe1b64294488d8d7e2ba2434c3a51e1d201630787f1897a561a39cc6cb0e711cde6608cb90cb6330a226c6df0d9a13aa20ec80520650d0e7898722836f0c5caad40e7a746010c81482ad245a0bdc04480e70ede41243ca86bf089a06dc39b8771068625bc95f434385ee1dbc3ca87370ee209fc1a1831708391cde38186fb0fe22e845ef837b0e6d10763b787350e5a21a43ca888d083a25f495f488d92864afa434c415082e2dca1a1c43d0ede1afc17b832d06861fc43b88a3d12ea4afa3f8c6fb0e0e2e421a1c76f0f2a0dec1a187710e061bec5d08bdf0e6f22841dc8633911a3c321a1c37b058e1dbc3ca873711420ee44478f9f10d23c341a181e72486183c81386328e6f252c95f42db8cae0b6a0dbc44d087a0ab4021922d0ede1afc3ca93a32092239417b80890fe20cb439b81b7169e48f4480906326a207e45cd87030ee21ce636c85ba8e6f412447583850e6e105420d8b87174a1c1c39a87708e6f1dbc3ca8737128e1ce43b886cf0dce1b34391890711de1a54329862109a212ec2c285288e73251c95f47378e421dbc3ca87070ee21b6439687390e6e1cd425d848112fa16ec2fe82db1617194c7e748eb8ede1e545cf896f036e2e3c38392bf0ee106de1c281b68fe311341c282ad008648b43b786bf0f2a4e8c82488e505ee34d43f88b9f171e06de37781b68fe323941568d35008640a418b844d070a48b43b786bf0f2a4e8c82482f70fe21f1c39a84d30ee2179437387231212224447588a116e24f3c5c648eb96e64f3c5ce47f1870a1fc44758a1307722e9432d8b7291d72dc432d8b948fe31a5447688eb20f642fc391923d0d822dc495d8b94889b0ab4021922d0ede1afc3ca902911ca0bdc2268317064234d45ba8bb317122c2c5da923d120e23bc34a865b17622ee2226c2ad008648b43b786bf2746412481488e50fe211341bc838906fa4ed45c887d917111fc63b7879505ee2d445ab8b4f0f920c645ae8b4b08421ccc20e444d855a010c916876f0d7e1e549d190490136239417b9041011211345cb832d16162ed45c188ff217e1fc45d8c7c709a11fc65d9894f0f2a2ee43f884210e66161416d86571762166c9bd8bd31756151c59b81a5086e02b4a56803497a7267c01a849301fe13f25c1d23d0e462e2437680d917512c2e3b78a3d8fae))))) (q (q (q (ReplayFast.packedGroup 6 0x4442a18472849f033c06a852f049e0e4408c84591719150e3f486ad0581096610583910e0203443f184d0841701e42a180cf0a5e093c21689c7174a082409981d9144211cc3ca87e516260e4406a8413249e082c12c8c6f183e328c6428c9f17221944618820d25da01ec63f425984b22c9a328c3330e2208941c493c111fe42fc437877b254e05dc0be82cb1e1509661c880d50826493c1058b2d0c4e196c4ce892111de1a3a105cc75196a317c6458ca1195a32c439986f70cb61de448f907b278230dc08c807b190501e659d80cf0a5e271c5d28209026601e42d0820b173a231c3b981d9144211cc328879511ea09643168f8b1d7909666298c4d0cb6267431382590d211dce06a8c8d173a1dcc29688f598ea09cc62848c78266271c29780cf04122e9403c820b050614bc0678b108417168406a8f87041623d46288c4518a630fc61d8c4f0f2e3e8c541890f0a5a4f1446348f59786194435688f497873e1c1438f9e91eb3e8c1e3cb2b165a1e5c594420b9f0e16841c8870116220a1c7cf86510fc6034203cc0cf0a5e271c5d28209026601e47c3820b072623d410885e7078e30ec61283011899082e7c380d50722082c47acc6f18b209cc624420ba85e084410583c7850e16d47cf420b98a231146298c3f1876313c61286f30f2e2a0c47f93c080f3033c297824f0266035447a8c8d00f2076422c8773238614345e14079872250bc10580d5026614bc06783c7049e0dbc5d28391023207b403c8a62978731cc65883c9189d231e4638c46973b315462f83c918752e4637686f31961092e1c4822504952e3658e91c326252d1e2868b28967b1eb43cd8cb29677033c81f4abb9962324c2818c8a8ee731b43b98c9a946f3e7c1418ebc8a87033c2a14a2183b252d22a1c133049e10b49e5452f849e10b4099813f279614bc0ec8e93027e093c8f493188a63493c326452f827e093c21681330a864f2c5108e9289c7138c29785331ad9138e6b385311ad507b61aa80c701a60ce45c481ed096212cc4af84e2944304fc2a1839123d204621efc13f07be2e724e5cf8702a6052c74b454382662e94127842d08b2470c06a8543278615ac4af89cb0a62288495f906494432f242868bea9397470c5cc8bd917ba15a4290906517b60f2c51b4543827e4f2c2a18547a082270a2a1c5411f961b3c36d876d0a862f0c2998bda8a87150c2a28bed0a1a2f2a2a1cb3b0a1a2d0a2a0c5470a862d1c2a08b3c9387436c7ce45438a8615145ea424f8722082423694d7026607340e993cb03b22e9406a89c329821c6438f824e938f2e94104813301aa0e44215846d29ae07640e681d30e3e1c64a6093cb049e270e8208c66937f02bc17549bb851e051a4dcc1cd136b10b40d34903885608dca6b424f849e306c48183a51bd126ce0e68a208ee70f2462342098d7a082222ac7a119690aa664c8c9b0f2e3272104c3910412415436786c901aa50bc9db839301a6033c55d82a9067211542359039023201ec03c938f0bfa4c6c55e823519721dcc5c484b90c91115615489b308aa128c98c49b3a9ee4c7211ecc7d0f561e5c65742099576033c11e91c31366082459449b3819e2aec06a8b1c88af031c069831908562e32104c50d04122aec0678b20849f31ac639850d18d9082611e91c30722035455d80cf06aa26d415481d91556308c03d892f17121324104423d8722035455d80cf06aa26d40f980c701a60aa417b846b023201ac03d8079047a115c4d987e70fbe082401a89a11386272c1c484df20e6093a104c0d301aa08240f595390e3e4c524d9c4570722035455d80cf06aa26d4154846b023201e4063807b067226cc5c48b9103d640e435d927a936726cc28689ba88af0aa4069839108d6046403d8079047a035455d80cf06aa26d422b89b8847b0ce438c85ed207217840f5823d192926e61c88355136a0ce464489c719322e2428081eb19221c7c81c445785520e44235811900f201ec22b80c701a6033c55d87e50fce271c5c48b91041249ec5c649b5936a257c4dc85030a022724a9e89be847b0c6411e49b79366271c28189b69bdf1afc2684b8d8722535c5c694e506512aee35e8aba992b07ac10d4c67992a054c6334c9586e60dbc6d7814b1b692aeea7b813f157640fc7494abb827e04cc1c88339018e40fc55d8c951bde535a71ac4c70c12476a154c6bd055137be9e581cd22122882646cc4518d60f24645425784ae0462154c2a90e16034c06787010d9204cc19c860506423f2404c8dee84af095c90142a985520764269454797ba2f342a38b3e8553323409980cf263a0e4482a82a91bdf2aec58d4cc38eaa437c7cf4c7d995a32c43cf8cb498f731ec641852d18f932361c89055191a097c08c4c8daa560ce422b920323d9298e6418c690792310a516c64d289e4a52510c42d1441240e2b58c1b1f390f1e4818a2d14c60f1c4e54c2380f22aaa271c4e30e8e1b925d2c71b085e535a55ec42b0e3a08e4a6b4a219442068a55dc42d08aa4f2c7494aab83b2046251cc2911d8128de3cb8fa294434cf409a48f5994231bc1e48c48884b08d42124773a07e548a099c391085204cc5d29054884b08ec5c4413388520e4419c80cf18460ebc369813321fe40ea1efc5330a622f0a16ec6f10c4e19848d94133826623d41c88429075e4174646846d019e) (ReplayFast.packedGroup 6 0x23fc3ee8779123a21f49568145029210940f794d7005608b4069868101323ab20f7c70b0daa36c41a8877a805700b41fb83f30fce1f4c2298461005607641c88373023200b41a880c701a61f4c3f3845303b20354032870b07e60fdc1c8833903de11643bd84e30d023ab2212c7d30fce00b4229846107220ce438e8fd708491f7612d802d07ee196c32b89170fba34c455e8d90922f00b41fb839117c60ce455e8fd7199d1cde43d90bf0e6d23d60be87d30fce1e5406a825b005a0f941fb83b7122e23d447f887b217e24842998d970e6e354a490cd811a961ccc956937b0416046c29f89b91975245e6c985331af923d60be87e7005a03541fb839111ea245c2998ce500f635a248bc7e719da01ec6b748f5805a0fdc06a87e711ea1e549e048f58dda1ba46bf417d805a0edc1fa879508c2114c3f3839107ee0f941f9825b01aa1f4c48188f5195631346578cad0e6205f447f86e9278230d403d8c8082fb1084388833310f642fc13992ad26f61de462d811b0a7e194c4dc82ed1842088c116817d186a0e2443748f5872200b41db83f707ca0fd41f9825b01aa1e543f387d3120623d46278c5118a61ba43988421122e23fc85f8779133a195c61d8abd1895245e62793c1184a01ec62148f591ea0e4401683b707ee0f941fa83f304b603543ca87e70fa6240c4858cb5121e23fc4908c3700f6320a487c733084242fc139877918be195c55e8ca892171cc4315875d17221ba464448f5872200b41db83f707ca0fd41f9825b01aa1e543f387d31206245448b907b11de23d4485892109be09cc62e8abd121d2486016879501aa096c1fa83f719621f74645490f860e137c3158ca71966195c348490b989e137c62848f5921e42fc19c8391005a0edc1fb83e507ea0fcc12d80d50f2a114c3f387d31206242c47a8c53184a10849538fd70cae312a485cc37196a3f5c21087330ef2195c65448f5921e42fc1c8802d076e0fdc1f283f507e6096c06a87950fce1f4c481890b187223d421092a7157a195c619490b872200b41fa807b1635240e61f8c7118ea31dc6358c730c561cbc5c8875d122a41ec26f8c2900f631a247ac273184d1096a6b823b0849231e18383890fba241c42588ef118e347455e8d51044e09340358aaa918f0c1c32d82250d220a34ac247e384e634ca39bc02d07ee0edc210873304164ab49bd8779023614fc4dc873719822af432b8cbe8fbb1bb49e047c98e6621ec85f820b255a4dec3e48cbc80f701ec55547c9823614fc4dc445992be116212dc0650bda096a3bdd5f90b751dce1458f088a8310bc1d644e38856240c9604459890a28b42dd424f885e1f3423a406581aa0192115c041049d06a616493928267183caf4407989c631ea032c0d3005a0fcc1fa809908b20fdc03285411d51019601681a907ea0fdc1c88339045601e423084530fca019203cc391005a0fdc1f283f507e601e40d4845906a2034c04c8db9035e0ce406381330ee6113c12b47739d6a3a6c7658ecf1d76051414c875118a104ce9e59589136643b425881328ca30a1c4fb464f807a02622a1c2932a8111661c8854303b204640d4802d07ee0fd41f986510a860764327807907ca0e4419c80d3018e0d4422c89b327962c6c0a78f0905463c42328cb6d162214cc5b244598ca2114c3f384588ca354cc23a836f1215019603284588c9f06a412dc7010e3200b41c8833901a2118c229811929ae096c901454789462aaa2a1c02d07ea0fdc11541a9805a0fd41fb81a90a83076411541a98722128c08c402b805606a44f94425805a0d4c06380d307e60f941fb83390e3a2af4a6b82350a8212e43a38f1d084a27cc01544b989724e322a0c4b7096200d222cc6051fae17ea1efd3af1d450e9e14289f683df121419c94d721fe07bc01a425383b247b2127c253192907b6a6081ec84130d440f88b8883db1c6438f85411bd2392410481ec845f0dcc884413380c204ca115c3df173d0826104822b023a2c843d68b2a84572e8c3d68b9884132cfc3d68b4483db2ca45d0811d168504ce1b583730265074e259864e8267022c960903280f300b41fb83f3286901960ec87e708e900b6104839100f20dac23681d900ca0354115822f01a6031c099802d006a23e44b8850d12a900b60168bb0826709541c940658722082403c836b08da074c0e6813301aa0ce40f6824f276a034c0638065279640fc4e5406586d611b40e681d3279607ac23787dd0fb21f240ec8373074e14bc2a180650ca2151c22c856a8a8f4f2c2a346518a7e03d42a0454391f200d404493c312f624cc2a289c28a5f25bc4a1830112710e9e1b58373046e06a447c92c112ae0b762868974849f07b41c8820900f20dac23681d901aa0f7a105c41f074d07b60f6820900f20e441b5846d03a6076406a820b164107b61c8820900f20dac237846d03a6088c1b9813301aa0e4c39587e30fb207cc0f5852f0a8607b4481824f0bda2cac5938b13165a2c8c16e8b24849f17fc927824e8a870dac01081a9209514be0f58373047624bc0f6445989f6147c2b4424f9856298c62b8c4305f23e1a03cc39100f21c1c12787d901a1096632d92ba849f082403c8259049e033c29780d51642143458e425983b21f7c239424f8a5e033c64c852f019e0354105cb47163901e612c8ba5167601e41058209049e)) (q (ReplayFast.packedGroup 6 0x82470795071c19082612d860913a20ab46e2909d04110ab63ce94a884b7393c6e08441008a3e7c15995268447012c1b2836706b60da442f885d036a3f8c8a680a71c9a3954253915e840b088c351820506ca1abc1b382f316be0afc15e816723d1092e15f8b5e844701ac06a86a30082113ca938643044607cc1b3836505e61b74368835b06760ce435c85e708de1dac125825b1992344c68c8d1f1a460df437a846084b70cec19c825b0702124c68b8d1d1a6234b41dc86ef0559124e1c0833b0672124c6958d1b1a2a089c1df86f5251d124e19d83390f5e525c7d183bf1a21096e6638ccd292e333a125c24b05fe096c71282d11b95092e1b286dd0f1a0cec19c824b1ac634f46b28d451ab633841c486e908c30f14156c227251d092e1568bb7044a0cec19c824b1a7235041be86f5078a4a3a125c6e904961e5c426890927810ab619d833919a6335c66e8cdf078a544a111c0d5089e0104a9386430b420acc6e786a30d0a088c6e18dc10c2249b4abe42238d0a088c02742059bae387416b8dc881ab1a8c2ef823f0d0a1b74368836506b617ac35c86af055a099c1028e1d1caa36ac230846f0ed6035471244619c3a115c6e18a6f102a21846eb830e88af0114159945a840b384c34286a30bbe17d42fb86b90d5e081481b8049047e0d9c1b282f308ad116616884c72751115e1b286dd0f1a375c1878b8116fa2e1442f865f036a4ea46ea8dd90f2e3d42102c6850d46177c156826706ce0d941798369067e01a47098dd7128624fc1028b5e855b0d9c1ad827126f208fc7098e3b1b9e0ab471444538c8a1e5c542444f80825242212c58f11a2108e45585a888430154afa441f909e0c32156c05509820b449d4426f86fe284a12dc33b0672335419d8339077e0f4466842579ffe1f3c4824253ac12381a111cfff11ae237c7f19027102e3f9c99b4209808a52420f6cb9307722e8a06ac4412b65034e2b1843b01fa0eb436d84fe80f3108c074886e80ef2f645ed879717b9019614382931d7500b624284b30b761ab4111402b805a019403b802b01aa17a41fa83f700f1031e3a38f1c80f71c6c0f6407789a200ae1c88065005617ac03d84ce8057031c35781d90056082403b802d07e60fd41f280d306a202642c682530417148cac440c78722151c016835100ca1c2c10585930b7601941c8802b03b200b41fb83f30e1603541a8952b04ae11d4215820b0b2610bc1b580c701a60ce493385970c9a28b42e984930971095e016833907220764227825b0e3e095a12dc02d06a2031c06a825b00ca1c2c1f983f7067223f4a958a2c84a71dcc1ef81451d2a0a3474f424d8f2e2d72111c64d0b75082e12d86028413082401683f504b62ca2104c02d07ea0e440ec802b041205f4215847501aa082c4d189a1185a140c617871f08ad082e01683f707ea096c0ec80d504160e44015820902fa01dc1f2822318ea32b4126823d196a4f0448788fe849b411455d4223805a0fdc1fa825b03b203541058391005610ac23a82f702fa2af41f983e5076e0ce4126871b174a411416f82230f1a1cb412987ab190e140c647425387120bdc1db93c1120e240442588b916e60922126c389041608f49e08903120e240442588b9121632941138b830491082601683f5162601dc01683f507ca0822105cb910dd2322a104c273162d07be3cc8cb280ef00b41f983f500ee2c420bec42b063e11d203bc02d07e60fdc5b685330056076406a825b005a0fcc1f283b7072233146818cf707121cc403b8d070f2e05f410592ad196e05140a4842d1d5e0ab423a417d90fa24749bd853f0b1901de06a802d07ca0fcc67b833304b6340c388802b076e2e948228077044633f465b841f041603b43fb4077885e156c1d683ab137100ae0ec80d504b600b41f983e50f2a11843f387d302fa23d4015853300ee07bc38e8209198a341c6818cf71a02137c2108657275a23fa104c53307e60f941fb83b70c56093470d826f289e56246ed41ef80ee05f4015853311ea1f4c016845308c21e540ec80d504b60fcc1f283b729ae088c129806b041218ac126826f03de33646a684df0712421a0f7c4250dd236140f792ad1af221f455e891d133a349a212c7310eba279448a842120f6361426f8cea84df05140a48ea52bf23d3a126c30705fa339c6758cd919961ba455e8b710cae338a104ccc51a0e340c67b84df07121cbc374842111fe241c48090bf109622e43bc824d0d121d7203bc1d9072204641c8802d08a60ce47eb817d005614cc06a8bc5005a0fd41f9839100f6114c19c817d005623d43e9879503b203541f283b704de193c29980771796351c0f7c4210cae4ab443f92a680ef05140a48db0805700b4229846101aa01941fb839100562a9c55481ef19d2084406980c70b82535c13886d500ee08220f7c02d076e0fdc0ec80d50f2a05f401583e51a9e1f4c6c387c9108e096c6c183f31a0a23d42298391060e0e2408c806b049a088c11394d70e3a35ea015c8f50fa600b43ca825b07e60f941fb8391005633e46aa8d5703de231c66d41ef805a0fdc1f2802b072201ec6a4402b8fa600b4229825b07ee00ac6cc81ef29ae1c7c2818d8c83df0dcc01683f715e22bcc1f98d0f0722034c06384e30fc500ae47a817d0fa61f9c01684530f2a076403283f307ea0edc21087330e6e) (ReplayFast.packedGroup 6 0x2c6e262851922b92c5e9ee951711391166344829f08b20b44000902e8dc30e6c370437f86fe16fa58ac1471be52c3e21e868506164282578d04d0a1e144c68140c3948a1ebc5214059811a01640614abf8a4657ba55ec70910df13642754419885a10ac05940e981d210644374abb88560c7423a4aa78df208a45ca4a838fca4fe2295c3450a563f32536c7b306161122531c0fd2ae128b68e5854c944310043094a1387de04ba4f0c395064211ba34ac38d07e611b232cc659041e414434a466dac7a19b24e0d209016926ae014801901b526064f089eb0a1626024d1c9a3135607e44e049f7873203424f9c031003e036a4f2c38d07e611ba4e9c10b005524164e9946291e319ec11c867e8d87185c34c867a8d5b1ab43af86488b570a7c16494d10c1e001400082771fba24122d3c5a70d8616aa328d059045a4ffa1d3c651074e23c475b49cb8eca0d4415a93588dc308b437049c783ca52aa4e1c26922ca005c603491786a2007448b441186a20ad420849b988c644f24d9c2c92061268638f871d092925ee34f92a292b31d94a1c493f86c20d740d5425d84ba0372499c38d072a087208fc11f10e524be47a864c9243007c8144917856a4efa48ac6b912dd2446536890f8e0a13aa485c75f0ec63c72481c21d120317e453548f58ec21d9c78e45358a321d4429a48c7a5da43a2426c28110991fde12280390fed157e2af93349173089418095849163089417f82489157148c09b428d85ae0a3491148a9a8361daa444c29f2002235c46f8fe3102e406400093368fbb0a6412287dc90ff0e5411682708a870fe423843df8a860f7a022c04505063e7a022c27f050a3aac1408f45008a523243ecdc7289637e243bc51f09751dce35785b30ee6193242fd5db034d17469ee88b122c5019e03385d1206d213e34e867e909b0b2c9be4819ab7620ca3fbc04b1b12206480c47e790a220ca3f1c5c923211f7634490c88f9f183c14890d686b30a8c5374181806e29bc2608959101a243408281091fc6225416a82d306b2494c89581808e9f1adc80f874f099d1f2614295c923751dee3ad932e8ee71d84372476b8556463a3aec2e528e61a94130912f01660cb400b80252a311cde5878b2706162c62398c33108323ff432f47118f864a8237ac3990fca574a371c351008e529a370c4372909197e37a83d10689193e88383928bab1bfc9fc453388064192097c12f11b103fe07f8f748a572324435444f81ba03841a88168867b15dcac941479c2614cc22b8da1006e051c7098e3701aa1b74368833d1c421dc4152875b02a6025c40688131166113c71795bd1bbe146c417853b1c7e2564235913d1b9e38ec99594b71c51113e19e8e2102a6115c6d08037028e38dc1528097102622cc3ad85190ae214e219ece1308be115c6d08037028e38dc19e8e2f0b0e554c0b181012b7e077c227819112b2373a19ece1308be035429f84d1028e38dc06a86dd0da20d941ad858b01a238fc1d687690679051e70995c70baa377c709852b1b6e388414784571b4200dca0a8e2f01aa1b741b29365233a051c71d82c70c2e3bbc8c345d59c4214ac6db8e1306760cfc0aa813502a62c540e8901e8b53075426845978c2212fc45445938f3e30222b1c609098e22a22a3c261043114ce05c8db68a5702e470944ff8f023d2219ec7510679138e28c917a8973041c58444a7957e21da249c5e5099d118625194f488af0354a00433d9abe35746b240d58d7a0cf43578e1901aa09fc2308e0305260a446d98f87008a115c2f5952688c30cf435e86af08c2386219ec6af01aa0a1c19e80d50502383219ec6af01aa0cf40478492867b035413f833d067212e42f584a7043d12e606a827f067a0ce410b84a7808a0a1c6e04493853e391a230c28d01a9113e1518e06883b04c40d3437d806e27c2159cd1f1a5e1e8c69542ad858e096e4888a6e84a714aca5b40d58d7a0352111c2ed0165035635780d5009d08162ba940a81ab03541b286a306ce0bb410292db016605ac129825b0a36052406a83650d460d9c17690590c1e384c15682231b550ab670986a30d0a00dc89189f1102a42c43a887f9001e403c35c8e5484b71a8c7098dc31b7612fc23d851b28ee1d4415642538d460354709820506ca0d9c176905925b602cc1299033002e1a1436e833b04b6370c6d682cb2b161e4c6de8b850eee0ab635c8dc484b70d9c96d860f0676096c6d58d9b1b3a369cac5885908f656846d4425b86ce4b6c307836505da0d6c1b4833b2246205440688dd10c23ffc2d0825b059637b4ac58e4327ca222212dc33d06722d7c18794ab057d094e1b3836506b60da40c881851bce37ac6cd8daf1bca130c28c847b239d081606a808b0d461b8436e836706ca57441768621083a03541b286a306ce0bb40599033002e026c09886dd0dc614a42af85550409088e1118da6840b0814266422388f612fc92c42058da20d6c37183690be613ac82188ca81ab384c06a8204841329bc7ed900081ab373c35183670dc2174c35785d50b7a0354342820922c2113c1118e4b0592370470684c72721088e35186851c760b4426386090cca238440782531b6d08266d086a30d721abc06a86850411081635c86af040a035435186851b9e3684104ce3b00960b4422c8223062209148a6881b1042203c0da88e714de))) (q (q (ReplayFast.packedGroup 6 0xacc57387a315bd034e17b82fd003e48b40db80d306720cec1ad83650da21b740a38b151c4211c42218a5b14920f143b68a84836f007c916802720121ac4259917f0e321c6c6dc8da51c16388c97582a11c7a06044e48647235649ec6e98317206506065188a290f3e28aa069c2fd01a63b040c089c91ff612cc358864d05fa272432484b100621d5480f8ae314ca0e9474d813b027a072c558843b0ab64c1459185430e9e24fa0c0c0d31d8212cc8bf8eb50d620bf42588027006206041448501036e28a452f901f074a3a6c8f7813d03963aa42218a7d063240cc4278a411d220b5c766450181a60bf40c08ec10962007c018873520ca45dc80f80cd027a3a6c0a583a5135e515c0ea80e0836f3b04259917f1d6a0bf42588031051206dc50d8a31074a1e9c3d2879f1d3628745118a2b23de04f41cc81d725e506de259917f05fa191c0db839305fa191c0db86fb003e120c0188b70836f1ac40db884f06320ace5be87a70f722bba0dbc48509023b340db802720663a4416b8a430f3e291a0c0c6b109661214241802709021cec78e90990df6192c9dc8ffb112640cc427836b08523a4476685d305ae0acc5208657148d034e35884b322fe0bf42588483090214040698ffb1392224c1b6843309f6407c2b6858d035e06024e4c6b10966192455c8ae715c61e5c4e48ade95731ac4259864915721eac3cc89c915dd2ae635884b30c922bcc3cf8aeb139317b41d849b193621e9c3d98af293632b9c3ce8ae2934717b454a40d381a61ac44b740d3896645fc358850105fa12c406981af1572280c5b989a30f7a1e9c3dc89c9158a2bbc06694569347191c259917f1706416c38389a3019a407a4d1c4b1006204f4a2b89af136223ac19089a297071ac417e848509022df418c8321109e17f4a4485d296fb2a243cf8a8096e7007c259917f090600c41c986fb16e313ac0d680e095732ae49a24b2396462a143d58a8096471ee43d98aea957312cc35886490bda2a8617e895d92ea1eac4bc40d3896645fc358850105fa12c424180310902060432490990e8e25747ac8aa1027a034c80f855b2b823d6a558c5ed26892a867a9886914ca1eac53085ed14b9257625986b10c9216cc00f84830062407c1d884eb0bda257409f915a92bb25743d587b31392075c540495d939a2bac0eb87b91509060613f8027003e4024259917f05fa1d244ae901f282a15bc50181811d0239d428c803b153f515429c4a03896200c409f815323de26160a48f20830315bc01b80270902025c40988b31dea514c29c8fa71e5238c471684ad259e060477e495d84fe009c00f9009096645fc2408f411ea639cc6fa8df11eb200ec0a98097102622cc77a8f5b0afa14e4a2984ad1e1e060496c8ee68a030bf425984830c96193484c8735277a28a451887a70f4a1e7c50e8a232bc228aa17ec4b3130a280c17e8e3f1c823b3c7db850122fe1ac47bf850f1f460a8449e4501930a3b3c2808f6105fa3edc7208e3f140612cc4ae88f50d5e193217ecaa1153e0bf42808f6121ca3a1a552c1791fc92a864c28ece953f12047d64a9d898216aa526d30b09da481a4aecb231f2a280c280895d1f450bf617e8b8092bb11ccada42fd803e009c17e90091f290bf6501850112a624f4264896f06120bf4183894f128624e41ca8aba8a2720348dd4507890612044ba85130a0e24b498d895c949700cc00f8027006223e2501ca03130a3b3c2808f6109023eb413f8953094643447434a03930a3b3c280814f1ec1280684c8648930f00dc4c349958462174a4c9c9690cae25f24c2c501130a264c4a7801f2052026c91691e29327261449082b105722652493c6af124d261605c8501130a007c04d902923c6253a4c2c98513264e947d1499391ca264a4c2c0b9130a26564c98fa2930b007c4c2948c93273e5421f9248930b02e49d382bc92bf257c50e83c11491257e1dd83b9142d24be00f902907f2026a493c4b30b6a58aa2e8c9470772252a03cc22500f2211c124450f89660abc497450d839602ba280c9270ba200cc00f85011516262c8e185f90bda292c500821d153e2a82280c9270ba2007c018895f0a0214342878511158a260e8e180e08a1b00cc00f89930a1a266c8e185f90bda261410e8983153e2652280c481124e257c241931b140614042818a9d1589280e019801f155e143455c91c30bf217b4526821d14062ac454fc1f91efd257e54785010a1e2a344af8988953b17cc26849278b0e120c24084f71f5a57047d945d1a0823b3c272801f090600c427589270e1a12c401884811f5a17440a48f2f026e49f40e78b7c924f120409f8fad0ba32dc47438037096212042e88fb30b0e0f4c78189272301262e54f8aa509061204289850713164c6c54e4b7197022dcc5b84b81894613325bec4811f5a120c27b8fb309e615c45574b7383aa161c240801f004e01f403f85f9090613dc49689750a16257216ec2dd11f1263e2818511131d2dc600f8483006204449c04b6586c242ea0c4cc7907720f4463a4159987a55b4620413982b2062409c484f8c2e213a5afd1f9201922f62bc88bc96bb0aaca124b4781be533c06d4b458d664f225a1c04706a20ad40b18bfe967713e4afb84fa965b146c9974b2b8a4216c2592cf9305923c02591cfa305363e5258ed60d16d10976070825d0725) (ReplayFast.packedGroup 6 0x29542c7837b07721be41a3411f85fa10cc0db811f056611e42ef8a0d0bee2a5a2efc7a3142217dc54d44798966192c1788ade836f10cc0e9811f05fa19040db81d30866033406982fd0906120438d84390e6a4a8484c83671c260bac22283d31be510ce0e980cd023e034c17e84b3090627f42198bc5143a11e438d87c50e6a192c2da90991c0e0a047094479856629f4229c5f714d510ce08f89fd03a60bf43228a7d08a610cc1594453823e074c4fe864514fa033417e84392542114c2198a8088a7120c3db8a750aae29c4281891083a7047c17e887f03a50c36577879d15d5074e08f82fd13fa283c59187b3141617cc4ff40cd823e034c17e802703a627f44fc80cd141e2e7c3d987b51416281434c930508a5033617e80d3023e074c4fe80cd0e3227e437d830d14161e9c1818a111c262e4a186c2fd01a6047c0e989fd019a1c64019801f01aa191432092c311ea27d4327830d079a27ea066c9f913fa009c5918a0d0f761e8c3dc8a051422282c066869908a702d412a42fb95020acc544845314f90bc63d787a315e6191457341d3823e0bf40e982fb146a0bc43098b7285e30bf423c8a470e3612cc47a836501aa0bc4520867d0f72178c52144798f4e1e8c52085f514850bee0e9811f01a60bf4259889308f20bec38c85f511ea19fc70982cb1c7511e606980270e3611e447a80b51c260b246e742fb85660bec53e8a8901aa1a642ef88f514f2198471e447989661c6c47588f50d3219f41b3847885f70acc49387a315be035432288f505f628aa493cae701aa191447a8a3105f70bec70b48eb88760bc2449c11f01a60bf40138b7d0c26095405a889311d62bac3dd87a315924c1457948eb85fa168c3d7879d260a2bba449c2fd150a2a043cb87ad15124c1453a41d3823e0bf40e9887f8c26150c2fb850e8c2712cc2fa85ef0c91095659282d705963bc20e9c25505fa034c08f81d3003e40a406982fd0c8a184c4a79041083d184e7c3894f12de0bf43dc8303148610ce1ce87d0861b3e1c1408f7283a712c4013803105762e145e281d3143a28ac69a87bb0f461ee45118a311ff6033450d813d016a257c4758f871df226cc7604255823e034c31182fd096612c4242848103e616d41338255061a3fec3579011109e192413f86130ba6224c8248ba310fe10cc55386c7083d0c3608f80d305fa249c18685b503e6188c25986af0c96184c5d18a03176221fa501c4b30b6a192c13f8267096200c4501813d157619f45d8c5e526892aee553844114673bc47c98f1b05ae0e945194a03896616d4325827f04aa099c240816b08f219f455384411f1a3aec7788e771f26280c16b937501552a9e7c38fa11cf23be434590c89353107c7c384451ea521fe53e8a49146a29dc5538a7888f3121424085d30bca499c066929e883f11042218f4a861b16d425986490bee17d4287411f81a60bf425984b1090624e41ca8bb1023e11bc1b78365085e10a43a390990c9217dc2fa8b82823f24e45d881d304fe10f406982fd096211e40188481056a0fe41f3813b1792107c7038f6f1eee3c5c43f8b7d1efa1a2c1658611097e0c3451989a9023e217220fcbc9006224e45d881d307ce12c41fc813b056a09fc0698481083e384c7c68f1b03ce21fc5be8f9315762e8c7784abb897e184402a82d722da28cc08e89a890ff0e54215822d15760bac43f91dd20bd2df625986990cfa176c324441f979224e45d881d307ce0ae413f8395087a034c17e84b30962120c0138b7d08ea2aec1b2842f085a1d1c05a90990c921a1434c841e96fb12cc013845116fa1a6432485ef0bb6140433e81d1045a26fa5bec45103a60ae413f843d0966417c5d18b7d083e1a1432485ef1571107e20f8ecd13663c0220fc8330596107a5e4c9391762074c15c82b501a60bf438e836f06e61c6c70b86c31c7a1a2c70582ed1b722e8c4d98dd283a712cc32685eb03a52ec649c839501a60bf4019801f176211bc1fe83f707f6569c5e4868501aa1a6432088f5043e385c71e8e0b27d236e25e4cbc50966007c32585b51792573447a4bc98e36385c705828103012f1625985f50bde192a5d8c0d305fa0dbc1b2842f11ea1abc5d8861309a211cc00f803103b22f0e85c80da976312cc32585b50bde060400f8ba0974b1ebc4ba45a38f5e1ed456243478b4623343fe83469747009c8194ba1a0522e1242dc35f10b52e7e507879d14212e762ab84f69733076406d4b958e362e4e39a8f1c8cbf0dec32f4b919f1a0a147634b8d84e6252a5c2d4831d823aec14a8eb497072a5c54c879715352df61658b2496e7030c51a4b23934e283a4e4d3bd13923b0255cca4114861eac52249a793fa1ebc506450f94d62a5c3d78a9881a70bdc17e84b3003e45fc35880d3055e192c32685a10e922ae42878b1508ae368497d8e070b0248b40f38db70516053c94189a7102a3f6499783fd0ff208fc2568c03064d2ae625982af0c9a1c6438d8e0b03022ae41598ae715be1e8c53e4ab9855e007c1fe8099051636e2558c2fd20ca0e4c52dc735056527261448eb4935f0a243d285ed143d1ec601b8a6f101e44123d2c4b30906192c0c0873521311b461d28e688a872c8c5718adf0f5e29f2280c501158a2b243d58ac08a03140457187b715d514063d887ad15bd0c5e5478a990f622a52150c735036f)) (q (ReplayFast.packedGroup 6 0x2a820bec2fd02fa2572238d57b0b450c96130943085f712cc127c42b2a6d05f60be8399003e00c4b08417d82fa0e6412783f902ce0334268802701a6007c8048101087a020c17e856f15061bf42a382fb14ae28bc569957b064707ec7bd42fba54a0becabd831f8c4e289217dcecb0dd63a0a127c4b1049e034c05c8168849f056c0ae847125e610a4a2b417d85fa27cc00f803101c617544ae4161803e026a069c0cd05fa007c018847302c2478c1f983fb01a612cc013842b085e10b433f80b504aa2904523879914890586066808305fa12cc24280270902058423a836b085610bc216867f016a09542e98a41148e28ec32b8f930d1a3ed20b0c473019a020c17e8033003e0e641cb838d02c20c94a4683a7145e28ac3d58a28819b03342f480cd0106007c018831f064605f41cb838d049e478c06d424f819a0c8c0be838d072e0e541e48083049e0c7c23982fd0066007c17d816114560c9451787ad0f2e288c51885ddac06132439c8600864b007c01883248647009c8198322864b0ff406d4323819a020c127831f08e60bf419191e30bc50c8e17d8a150d46095218fc04f06460c7c192893d12860d94abd943107ca2e32127c0cd0106013c019801f0bea17a412783232586184a127c0cd0bd2009c1cc817d206617d42ee85e70106013c019801f08e6093c341806504aa413c50a45e9803e24bc814832308e5033600f80cd0be617a41918643125e026c85c84cc8c8717a404180cd06460b0401985e7003e17d482745e9819a17cc04189210bd20d9450f45e99242117c17d8a1e819b020c06689210bd2117c17d893c8bd3033449080830aad033604186430ede0c8c3218083003e03340eb809b0581033619182fd0066007c066842f08de13342f489330579190e1f983f907f6114417e801f090600c43518643019a1e3436595ca8c87007c0188b988c2755ec49e45e387e60fec00f803112ea25e43cb897d01b60e5c4ed45a78ab61e3a2d1cecb05163dea2abc93d06cb4e141498a38868f2b3c3168ae285f7019402742f9871a036a069d0f108e9033606680d3159a1e5c56440d38f421eb457940cd95d62bbc3cd8ac481071abc04184b305f219242d989f709660be432485b30b6a020c17d80d305fa120c28085a3019a0d1c2f19098868f0bf428085a708e641540ec8556819b020c066823f01a6007c0138365068e11d40ec807c8bc712cc1b7837325d638f417682cb1571169e259864d07ce0fe41f982fd0a0212c400f80310e8e10bc5cc84748b4712cc326808301a6007c0188397071a155c1fc80da8aaf0bf4280801f00622f0a17cc0cd047e034c17e801f0b46155c2f182f906c60d6c47a8ba10f490be604193b705f6033406986131452294c17c81f51482381c70585a68bc7168c066823f0aae0bec2f18613860e24f22f1c08307321c649db82fb019a034c5148a5305f207d45208e070b4f23d4a5c45a381064ecc069808307f6216c066823f0c8e188c17e8485090217f42d185d324ce10aca5c89e506f2178c2d38ad5159e1e7c56845a783f21be42d388cd0ffa0d222f1ca5314aa1e7c52c45a381060fec069801f006210bc39a89e508de0e5c8bb80e08aaf00cc00f93fc8793121424086731f9d020e041894e862f047479042fb89660c5c220831701a6385c7098083019a08fc17e8033003e23d41e48a770aae191453e85a31ede0874832873523860bea2d1c1f303f22ac4524455794ee08fc019801f043628740fb8f6e87930c5c066823f01a600cc00f83c90c8a086c7b793b7083f55840fa81f7149d0f260698e131c2e23d423982fd083e11bc21784290791107e1cc838d0aad0f267c384b30962009c018846f297210b433f80b5027a28ca18bc0d31c2e384c17e85b51ede0c5c47a86410c8e26bc7c3431781a616d47b785b301060bf4242848305e2107c54c83170bce190c5c18a1f20ae29741e4828b1f0e57e475d431785fa020c178841f152a0c5caf08aa0883f034c24185b305fa12cc2588485003e00c42f685e90c9a2a8456f8ae30f2e2b9c217905713ca297c52983c51f0e0ae41fc8ebb138a04ec78d8141023a036c7a581cd13cd0bc6535841f0bda150a041c2fd087a020c2d1841f05e1177e2f68a9883a7107c0e945a3810612cc220c6af0c91107e2f485e70a1d0bc62a185ed15321ecc54a41d39346150a0dbc7b50f762baa08fc5a315d61eec5644083819a034c17e811f01060ce438381b703a63c7439a873b05e20c147c383bb14c21e8c53342f1887a0acc1788a2b0c8a2b7a178c7a305e228c20e9ce170882388a0dbc339087a08fc20088f50e3a0dbc1b9871b1c2e1b0c18282ed2195020e066823f01a60bf40db81d3083e020c2ef88f51c2611146f945df9c2e11146fb4083847e020a20fc34711ea385c6d282451c15074e066823f036e034c17e841f03a63e1c2228f530107044400f80270946020a20fc11f01a60bf420f8557890615f4487801f090600c424080e101c64c6c0ea8ac51316140c5574433a4fa3c6a1a3ce131b42091470341d39f0e39e41228f72836f00cc00f85b5043903360e980cd023f1bec00f84830062470c5b840cd8866074c066862305fa12cc2428483090206dc08f87c51fa210e432585fd25424ee451083470f761ee45608557156a140c23cc90f15450d1e5688ad914c2) (q (ReplayFast.packedGroup 6 0x1ffc464874b0b49033617e87b30dfa4fe42f389b11546265c0be83f68107074c17e87b3019a034c06180e9010626c42648a9a81070bf43d984b302fa169c98280830e5a058407685d70bce19f20b0c4c90bc24f8a076c653152a27fc5458a91151a297433886f309aa0ccca518a9281d317e42fa8a9481a70bf43da80d2819b074c17e87b5019a034e17e80b5816a17cc54740cd836e074c17e87b3090a120c4d88a4113ce05f420b8ab50e2e03b40668acf0bde1bf450593f920ae0e0411282ff132e297c0d98333077e03a422340cd85fa1ecc54a85f91416470c1c0822514a607e439840c389060c92041c43b27c101e60418079019a04fc00f803101c6175406d40b5816a2b8c3de8ac8816b1ecc3da8ac08107470c03cc07901060bf40fa82a11509020e066813f02c2033409f82fd03ea047c10b82b31faa020c0fa80cd027e01e420581f68107033409f82fd03ea047c10b82b300f2150c04182f103ee10341a8834d05f24c1405a831b01a610e411682f314f609c205ac54305f2009c06180b50d7a095217cc6a5057d07de066813f05fa07d408f8217056601e42a181f70d464c120fbc2f90f5e29840fb89ea85f329940fb89ee85e312142418fd306a6415a159c4b1006204ec2d38136842f0c343d787a315e507d60fa82170106033409f807905fa007c3b7840106a20acc04c84710f462872159c3390e0e2e5400f840106a202642388a30843f1c6c39a80d51e39085e066813f003e00c40718705090613aa0fbc3bd062d07d6241890f01060bf40668079150207d409f801f006207dc56f82b321364aba0fbc0830ede033409f801f009e07dc200809914560194acb847083ef04fc00f803101c507d609f801f006207d4562871b0e6a07dc06a8f1d0e0a426a0fbc7bd0f762b7a0fac1f5159a1e8c56241f58f761ea457741b78992254a066c93100f2020c17e8033003e03340db8a850ede100c20281f5042e087c38185eb0bde1da452d8a7c83eb01e40db8a8501061dbc20282f9143906de17e8083036e07d4661807905e20c6453b890113fa07e40fb832285e30bf404181b703ea330c3a480790a86114c03c82fd01061d242a1804f134e0d141788a76868b18b40fc8323943a0ffc52441b7836e0bf43a480790a862a043d68a75099229aa0dbc749238601e417e8033003e0bc448141658bf20872066c93105fa020c0668cc302ca0ffc0e981b7054e414c22281632549074e5d282fc836f0bf404181f50f660c640db8acf14a607e40e98a0a83eb1d447bd41d38bf22a520bec48309022e720b2c2fd0f66020c0b2832303a617d418c8a29159e07d4316817d14a5074e0418319036e282c5148acf0c5a07dc7bd41b7810606dc17e416585fa020c66187b30e9201e4019801f02ca074ca4e416585fa020c66187b3064617bc2fa826114522b3c82981810c5a11140b28f5c86470bf43a480790543020c2a181b78ea2013a066c93100f2020c17e8033003e03340db876f080610141918345043e1c0c2f582a10ed10d16041876f080a0d14238893c868b020c0b3876e864706dc49880830ede10140198403076e033417e801f042e419c1918033003e085c17c43239456285c4fa83850f461ee4377841f146228a41a287c510d6285442588b0836f033417e81b715920bf403c85430992143a190c70b0b75034e1e485dc819b24c406680d306460c841ff839286430c8c52b837b0642295c041831915a61be417e8a0f03f23dec54c83490be617844328ae315b60e1e467868711ed0c9637f84ea8633121418c43238bbe00cc00f91c3043a0c862fc8a9881a703340418033003e28bc069832115a6086c2fa826115c60c243148f90864300cc00f85ef2386085a18cc6fd0b7507d618c839281a70334517808305f10336498808305fa00cc00f876f0df61da439d8403080a033408e821f01a607d4512831982ce11c20fac403080a00cc00f86fb023a087c18c81f5142d0c663d38403080a00cc00f86fb023a087c1db837b0df205f417c8a29143617d44fa841f068a183c432863110f6236c95688b325bd0be600f81f5a05211c20bec04f1ef607ec51440d39262020c3b78403080a00cc00f86fb023a087c3b48735146229640698ad50c520c8a08ec4850b7617bca1840d38df6020c3b4873512621dbc2018a59080a28c4019872105fa007c3df8ae7124a013c2fa8ab725862844abd81f502be4b7c78b40cd8df6020c3b480330ede101439a82fd003e1ef43d48a3115ce013c2fa92c3205255ea03cc07901a60c940eb817d01060bf43b78cc3139901e60be80d3064a075c01880cd085e007c0ec807905f211ba03cc0d3064a075c01884b103a204dc0be80cd1fa6007c04d81d901060bdc18c8365127a252c4a18935125a0c841618333023a24e40f98de1070e01e218cc0d3064a075c0be801f0136020c18c8556819b05f4041876f01990fde2828ab4819b034c19281d70062007c0ec817d019a020c17e8cc315c62bcc3cf80dd0dea2baa192c0cd09a105f606980cd02fa034c22f8083124224f40c0c06526ce3e420bec3f307f20fec17e801f0062036c07181d90baa1402069c0d3019a25ba069c08302fa1dbc2d1817d01a6033404182fd003e00c449783fb07fa0fdc192847103021cd498380e28b474ecc0be454787ee40920bec17d2386) (ReplayFast.packedGroup 6 0x3a406380b501064f247a584b3005a1c2c3248f90805b02d404182310fd6120424184d10b0a13dc06380e9005a0b6c2588485003e009c018905709d604ec067807d12ae263c73b81071335036606382db016a020c9e48f4b09020b6c06380b501064f2426885851f0e08c424184f701d20bec06c836106ba0e440d38027015e58144c04231823a133c05a808309a216149e48211018e03a419c82db096612c4242848309021c042f687cb0dca19243a383eb1f0e08c49d1831f1e9e0bee7cb8f99117a3c7a118c4b30c920b0208ec0b50106133c06382db0966193408e87eb0bda0c747c8411d816a020c26880c7005a1f2c11840b5896603a405a83f30c9a0f9401884b107ea04ec49780c705b604744bc832512623d3c75e81411e3d04762318078816b02d49e48078816b03a41c68339005a0b6c242848108da0dac05a82fb0e161c04aa540d9896614c432440c7805a24e44bc80e9005a0d1c1c682db096625bc2978307085624f434a83f3249e1924199811d1f3e252c1e58931018e03642968956823b007c6ca9111058103a603c879501d225d44a3826f064600b449c896f060e24f41a3852f0856251c4bc82db0966009c1db811d078a252c7fd8a13015e26fc47882ee86630764802432381d200b4118c93912f225bc1918974823b25e44a383dd126103a619880e9005a00cc00f821d0966192416d811d063e3dc208ec02d03f103a60168033003e0874259864901d20edc16d834707321cac03c87e5023a0b0404d9443046207e649c894703f22592118c4b30c9208c418fc33312f108c62588569004e00cc00f80311f0625f447c8545126904760168033003e0874259864905b640a418e823081d300b416d84b3063e1934a18811d063a13440748f71068e1f9403c431f89660d0c26785ed0c92134438c802d05b6121424180790f961f941a38e131f0e0c7c39286e4863f0b6c25984b1003e0c7c3a34347927225bc185894e868700b4019801f043a0cc62f684ce864b25bc315893c86431214190431f87de026c15f4231927a3e7c76192f52601084638c871b0fd500b603c802d045a0d1c16d802709a2133c2c5821106a617e43f5871b087208c4ad686e1137d08c61a38979099e179410885f10bf20c9411881f3063e08341a186f100f21e541988a79150229247e6931706fd0cc63788bf906622b6452a83d10a550cc637880790f2a1c8ca4b890714a223247e6423183e60c7410682310c4e0d0a192c34712de0d1c26785f912ea00b411682db06a609c41bc8979068e133c03c85f9096617c4324832504221fac21c84d10b0a1e54391890711de0e0481a87930ca60cc43474381805a08b416d835304e20e3c1ad8347099e01e42fc85f104221fac21c871b090a120c38786e50efe0bb21a9c34728010cce4b2862712dd08c653e8adf292e294a108c34709a201e4016822d099e179416d84b308561f4c33d82ec841f536491e402d868e12cc118867f06660b6c4bc897d128625bc4b480790f32267448f88d320f6083c4b285ef0fd61fa44ba86e90e4648f41c58947125a0ce4108870b03b200b405a8694846301e411887d30f9a0d12199c48509022652118c97900f20d1c4a7835304621f2c2684231928625bc181841700f21e5425989750dd20e141c0867d046217942ed872325de0cca1c0c3850dd201e43ca919912960efc9444353868e2ba403c434989f603f42b443458066007c013803106890d1e2fb8952868b141c47c434395a629dc5689497149d0c7e041879512f225a44ba8965129e24f437483850c5a163c39193170b490c7618e8a2f063e28a218ec3470c5618a456942db85b60c744bc433392de01e43ca8485090225942fd86270ba6194c348431d80f21afc4b7879505ee133c2f885f90bca25944ba89690c4e196434b894311da0c7483d894f070a16fa198c62712c90b6e17b893912f201e416d897506461afc4b7432389be2424448890711de1a14374838900f21e5426884cf06861a5c2c286530c4e25942ec89930fa646644a7832312950b6e03c879505ee1aec4b784d1099e1f943e585e1129e25f416d8968864b121437386f10dd216ec5684323870210541df8a6c85b71cbc20d82da86371d6c76040b5885e02d208ec6fd02390c6630d86ac862f54cc328430d85064aca17cc48310ed0bc61578e38856711ec2cb42a1872e2aaa124c3d507b508a625e9486844b13742af40a5806e029210bd4ef2b3d07ee260963283ef044ca6341f59fbe4b920e9c68b205906de0308f8882fb54ac87341618e32528208fc15128b903b6351934681d721e448440e9883e281c4fd81fb13e9034e0bf8f0e8107020c4a740cd8452250a063ca4b03ae24c2061c559034d02d625984b106de10a4063408385fa020c3ce897881070bf421e80830a1e020c17e811f087a13242a140838106177c04182fd15a602d457180c315521bdc54c85f90bc2283c8e18adb07020c2c1138a570b1e07e41248849070e211a05ac0830be62a62041c2fd0f6a074c05a808303a6030c06680d309920f2454d817d2c061b2c396874127f217d44ff8a8b152226245468a5d15260e0411386f301d61c5c26a8333082a4c82069c0cd05fa1ecc242848113622a8c567817d1fa21bcc54a8ab515ae17e438b84d50b1e282c8e18a53066207e432f886510d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0498643cd970e0f345cb467f97662ed43cf8bb887a323c4175867e83db50fc0f683bf07a22e1a21bc43b086e19fa124c68f25fe092469d83c11a8510be34f82e3085d1a3e21e8d3725fd1a0e05f80472c6e038a217d267085e0c9a338c745075d19b67fd91a7075d0c4e02183128cc310ec950465f80164ce22fbc7550bed047e3aa811f088605acaca83e28cb3079c14082748caf012c05a465190be02ba102c81311662b1c40688a3029e05e426282052309193e41b883510523f8c9714643a33e14e231dc59b093518b601f859b0bb5081690d820489cf0abc22d832a86f30e941bc410b808e0d440b1810b1ae50de6141814b26d6536c44042df89d2139a087c51b02924b82043c26d2016021c880952b021e045c7f082df06f1034e0bc80d28a77052429d462b829a2c7a314c18504690fce25983f28c3f11142c081c08c2700dc1184601abae4a0478745f78afa514a2fac16b0bdf12f42798571281517ae25e95748bd3053cb1d45e78f0e1dfc2c645e3818202fc29445df8e6a1f1c3b645dd926e25ac185894c8bb7023405f80348baf1dd407245d5ac4619f216dc2db0ed917462ba88268a0f011c07095990a0d170e01181348b83427c40345bf8f0216142b445a7856a406a2d2c1491cd1168e0ef81e30dc20caa2cbc35102c635d22c7d5ff2065157e28d94ba8037006c98744f78c3613da2abcf1724fa3de22a2d2cb21fd150e0b591388a631d7c3f5452f8fce206a296c1532aa114ae23182ba89ff12cc27f450f8d7649d2283d4c524c514062de93de89ef14841c044d58eb63e8a18fc14b063d12ee15a94228967148430f8380896320f49cf448d856a256213ec1e504f912162de884c890720a4428956689030fd47ca84431f0d11e63ce8be888a711ec28c92652a75112628b924c888f1d6c53f441f82b6106e05f8387a4660e1a206c2cb24890fde9ad83ae87eb10fcb0e43f3a5d640741c04059872214a200fc01f00b10fbe00f863a87cb007c33643dd803e45c21edc01f2abd03fe00f80fe87ab007c8ac43cb803e1702077c01f01dd0f2600f8b88878b007c24643bd803e2f4a1ddc01f20290ee600f95d8842b007c10a43b3803e4f1a1c9c01f13b90e4600f92be8717007c9604387803e48521c2c01f24ad0e0600f84ba818b007c0624035803e00d2129c9f104a620321bfc1491e1d0de687f911286af0ad49994353901e21443e44347855616d49dd90a9251a47ba015c02b22a108ae12f953305561ac42da9279065208ac7fc43458512451a095c0b300be10ec0d3400f874a14740bf91df103620a4428800f02550d0e1e88538801f003c13a4333886e42ac17943258e8a0eca191d36510e90c86135951a863f184428d83a510620aca18ec71d2a010c0e0a98f5285fb48644e042fb806e3aa216ec15321e90b6e36785288177048405d4259a7463c3a015c10d005508ee16582450502206211ac155279508c60bf84c502923f920d5c709215d03ee00f80bf0086485c09b9233035624fc07880fb0e1a0d5c06d421f8f3a1e8c5f5421380aa13048b7800323e1083e49f91d7035507e600f8235047600d208ec01f0872557a06cc01f21b258f41d640cd88f6146488540c790663d0205ac14f1549020e1b0907480f30d8c1b7846e805b058c1c94027874a455a00fc953003e132403c401f804e0bf400f802d129e25bc04187b912ea1bec5ca835b1011020e01382fd003e253c4b787a712f9009e03c801f005a12cc24284830f2a1f6c3eb87c7018e02d42de867b03f20e1406683390e0e03644b7897d1326106c0138449076e047448586e50e5a1cec3bc894b123e0eec83d893d0b7e020a08ec3631c3e4ed41309509042617f2013c88b217e223c83d80c7083607e41c280b5005a01e43ed87950e461b0437687790cae009a06cc0cd018e00b403c87db003e087a066c079005a1f1c4be81f9016a16f40638079005a1f1c3ed87950836033406c811d0e6625bc4a38993041d03360fc87950462251c066891f20f648f2066c0c7083607e41c280b50b7a01e401687c70fb61e544b7899312961de491e8a090d8a23fc1e688cf127a170c9dc80cc8463031c20d81f90f2a251c1c283b9141107e603c802d0fae25d205ac079005a1f5c4ba891512d21c7405a8231018e01e401687c70f2a1214241897d128e24e420d923d267e241c1e685d1109624f419d873b27721b944a1870303f222e2118c079005a1f6c249421f868e288406c40b580f200b43e380c70e3a1c1c242848306721b9439d80b50e5a1e54240821f11fe42fc4be82590ef22c2c4a1421f805a1c74383848509060ce437280c7070a1e5439186ed206a255a041c08312c901e603c84d0823b00b44a5896f27720c0c4a1407980f20bf401687d5068902d620d841514cd01e600f80b5129e01e44b140b5805a1bec05a40e9880a41fa05ac0b512c5036649e830912dd011614e8044818f007c4a740b5803e253c01687bd0f5225bc10f897c80f31eec4ba40338d721abc3b7403186c60dbc2364027890611e200fc02d003e120c4878956803f01e40168033003e009c01887df0fb20b72016c02d0d7201e2016c0e9023a00b4311831f0107084c190402d823a133c26880b5010616149e480c701d20b6c00f8f4b005a0ffc04d84a309023e3473b8f8f19e23aea016c0d905b6) (ReplayFast.packedGroup 6 0x1fdc72c4697898e13cc46245358d2e14d23dfc2d1050a096a32ec7dd10e61974a0d94f311d2234c8d5941b1cfe015426387be91d33de473a8f770a3215c401b833d25f22c5c7bf816b0202233e2c591488cbb53cc32e88d323561af4741848f29e239fa32ec4c7119e3dea2abc5571cea19747bb48d3a3563a02467ce752af60b5c12d48c98d7e500a462c549239222ea32ec0370cb91f76462941b118a53cc3ee88c90a32396476388cd867a3b3a464d4151d912316a7988c51d96232435e849d29da194c7648d711d9d23262c384ae918b21cc72c8ec71d9618243f88ec890e71af4a01465d88f6131c28d81492bae425c4068fe310e6197488d4891898e2242460c0371c6922e63ad853b00dd22c67a087f71e95024e73b8d9f1b46024c741489f9c1238147b780931ef5224e01c804b048a47120bec16f1671016e35e826100823fdc9af84a320125034269805b0b0a05f483b872727f1224616b901709b521d643a8ec690f73aec7658ec910f63b3a445c0ef02312226b0082491f45050e0bc816f1d39048e0a1812290ff20048668e5890eb49447644129aaf63b240f3817902511f762c5901e82ff39cc7ae87dd1e8102ae73f8e811cd244ac0bf80aa8acf21d42b3487b85a218249bf48778a3a11ec304874690eb23ac2b2448d8b6a1232438c3531f1d21ae0b595548fa70adc18987d28d0707c401a45a388d649d4a7785a28b7718ec7c3454582ba1a0a16fc6c90daa16ec93d418d88ae00fc0c6419385be247a0c6c45f2c16058c08881930a8a0632431c16f29b9151601185448de31f7c197465fa2322434002919484af0b2412b8ffe8b8b139428342018cbe0802212c1b510a2239c0f4cfff1ea21bc4206946503d210942e242038092080a42fc52307011f4e787830d2bf23d4a389d5f91ee50a567a982951e811a962e491651aee13e20fbc0af002e07da334c7130e2a19a232ac8a30ca9120e0cd891284f71a9489642358fa608d2091c3a502de120c40d927300160024091827a8cab146432a93d4909740e43584849a47219423f2c2e12569047638d811c8d631ac49f9463b8c1e1f921eec0631226194407e863b07b9211e1458f42907b46ac7b748318a3a45ea413d493014d20660b791fb24411f960a2851b05221f92404c15102963c3a11cd23900c6512c04582ed06be08e424d899f07b51d160a4851b0e891ffe4078829291e4a023a2c611051e0e949b295f28e8755641ed46d98e861d121d7c3af0e861b623f3c0dd2b4a537c47d43878a460e1a26ac75109a91cbe23d87e6854b0a94397401d803a4efa3f2c7e5088d107e291841e8ffb14648f947e78c1e1d1a3f2c3a522f11f661918f528fab21a47a9432385220c8a3e9c3a922411f3601d91d123710fb6ad182a727761ac42da826107d91d163a28380881f0d4415a943702ba1a0c992844d236e0ea43b3840e8d070d44341462d8d1251b416888df10c642d2250c4a126ee017431647c982a215d43e44429885210b49eb47cb80ae022c9259059207e0bb482f90d5046603123e4c17916be18523e2c51923911efe30880cc8f7b44a440690fa895b27b4256872e8f77208ca9247b98082522c03e46678eee199a049c29f00a6024a3dbc2871f1628da3d7c70d10de0372377c7770ddd014e40a805310191eb63b0864c8dd3095437447a589e655e23d1c45d08a20dda3d0c7490fdd1e5e1d1903c8f1f04449b4474180764f4a1a9c2d1098e18441428353121a206c3a0478782d628f23bfc153130902ae44e882301551de60ae8b2680a721844738fe300a51dcea258e2a8ebf0a6414f8eb48e9715e4262851d0286193e32794788e8f12f444f425784ae235c005949a8e83000480c45018a02152239cc519098a05e489390bc8e670e8ca3041dd82aa077232bc0370cad1cc698f94cb222d0cde90683368e5f054c9a982dc8e5b05e4a2f472b820e2542391c6092b411c8621f90688bd314642f447178d1218244b693d48ccb2314a0543bd8b360ef222cc16f28f1014e14f86890c120b44263888908b240644e88fc7248e23043328227269a014c21388708b8301440a8843f0b824ce2387c68904751c0611f949c8deb10fc37a46ffa48e208c2b146f991ba3d4237bc9a11c891bd6165828506a62b0a277c4ef0f161cfc1c046f383ce0a2c8cb46ef8596199a376cab71249199e308866710651ba61778b7e8ccf23a433346bb8eaa1aea373d309204614b234bc7bf0a06152230ccaf10d2d174e30c85d2860342843738b0f06011b9e5d982ff16fd0c9e17a83268db319c46ca808d07011b360a794488b4f16d42d341ab8e3e06aa117c367045d1b162d68772889f011c227422f86e208ba11ec72104790f5604683d48253131c09443d3a6560f4a127c541049d17762ee8f9486030c045ba46c1a3861f4413282188d77054c99746ad8d9a1b643b6469f8c2e02241f94699803635d21e8c35f0ba9093e12783d08d2f33fc5fa40d381a63bf47ad816f1e51034e0698ee702e63b8a34ac6db206a4c0a28fc51f16551a46862950f2bba1eec5f64479976611e45f3467f8cfe1a443dc87a717d91a465f287a317d11a3e10f81ed1f4506260c48c6118ca0efc631421fa83e087caef8bb4849b2d6c1268b5888ab10ec06c42a985522cf422a8cb08a63543ca0f43cd8a6246943f543c1879a)) (q (ReplayFast.packedGroup 6 0x29e0158ebb0056029a002c17f012200140158f4b229a206c42881291d521f4c0488005005622c20bfc091000a00ac7a5914d103606d40948ea900d63d740bf946d274a3d4a002c4c7070a0bd48a6881f158e001419482b7020e57549cf83468653001417a914d103e2b1c0838893070a4e7c389400586520bd48a6881d125247ac002881f158e206c4288385273e4e942068f9e86530bd48a6881d125247ac002881b10a2041c449840d1ef50bd61c28107009600ac26395d505ea3c6c1898329056e3dba1c2c107025200ac32980a11d7615fc168914d10362074428892923d601cc00282ef16f62ddc80784c9060e1ba21a3d5f906263c82194c4c70ca60284189827f04aa48c217ac02b1f220bd408384c70afe0ea478d939d1f0e054490f84972c6a3e3a17ac04b005622447b742d782b602fc09b867128c1086ea0d8f76825300ac04884c706521efc7a540a7814e3e42042c6b92a5900ae094821b005602141a384c705ea3a0c2da82ab2022181c16b959b0cbd0d1e094832904350216094821b010a0ca608384c70fed0c9e083857f0dd500ae03580850252086c050865300820bd40a7802b00b6128c804940d009204048fe8fae8057115c15586b700550bd609480a7898e0b5c71a8293000a0004413408582520bd4094821b098e053c2bf86bd04da128c0428101064e00ec940880d10263f8c56381c5087a0cb416380a7009254c2193c3272a8a3dea193c4a304da021435e952b1eda115c094821b011e024405086530c46182478c803f24060434804802104be0b0c1568f1685eb1f3473a427d855e1eb210dc129011e0244333804704fa098417a8f5d055616d4a9f917f04363d4c30381e5051e235416b916a85eb04a4460827d81224f44739425f86520cbc21587428057011c12f802a825302e40948327020e0bd402584c70afe1adc1d48e9b011a123c75a82ab05ae029c40d885104c216d41f6917f21463b041a3860702a20e1413e850e8aaf149429385b12519143e083921f092e56c4764448f82520c9c01c9548864f02e428742f581723b2c2478129098e18246db850f020e15fc1d48e9b04c20c9c24e82d705ea09e602580a71036214455b83a91d363b041b28151267609e424b886b1d910c9e09480a10d7a123c130850f098e041c2bf83a91d36182403586531d8e1fc476485230aae0a9c0ae89d72a5e519c91981eb064d155e26383a91d3618247608151092e05ac9eb83a306ca0b5ca9a923a8a1f02447544327a0760c9a077c08d01de176a26dc52320564f5a247c48f1d95125e8fd9124891f04a402588911d690ea60a2881885eb0a9ca1b83ab05b2275c22681ab004a125a015c32f065210acaac82f506e600ac9ab422bac5e3e8a094c091098e194c09488e51cb23aa47fb805b04563b1c7648ecb08f605e4279860924bd04a605c86670d7a396401f84a32012134c02495451d6a3b2c238812909b616148138ecf11ae541a156c3a904161334b0c84ce814b157c0b7918881230ab4050848f011e155c05284c70ca60954287803704b6446c40d881d101e226404895d7027e054c02395cd10e24f745c88353008e385c78d8f87011a02fc08581872219143e410848f055a1cea253d18322c50ab6156848f011e22a42ab448f855a129c287848f013a197475d914d103a22649ee941b1d8d1976156848f013a0294764450f855a123c04e88211cb1129e15688a9091f06bc820865c88d7128c94f42ada08211ac76582ad06a63e42156c46b1d9620847418037009e02947d78557098e14642b8826129ce0ab47cf86bb1f6d11ae247846b1042234a247c46b0c12208405284c71d92396475d85190ae2012c8a6868910f6206c2c586b9094d11ae2ab8821014a131c13086bd29ce23a42358037055a1dbc24785190ae20a94a7e8fa2891f3e749a78fb288d7029474087530b16123c2578e7e855b11ac287832d04fe0ab2474c55704c21af4a738609104202947648e591d821fc43ad8ec7093a53b4767876f29f5234e460873b86a639da00ec73b0ed21c14381801c8ea73a1c73c852d13c61d4a052d04101490c36304940e814b06bc1868353104206bc333830d03e621cc70a8e111cee029401b95d7086520860d7904111a507a634481e887bb022c1ee47cba5a61f2a3a3c47b0e8d03ee0ad80fa879f042c9a54159879e05623dbc4bd23591a7e34e869e8d8b0bdc759456785ee1eda2b1c4b52c4108be1af822e823f054408f40cd897a033207dc08d01f510963629010861b199c47488c5061a161c67d848703e6131c72c8ecb229a1a2440d842510410c3697b8587098e194c7638e5908f6453440d881d1046214444c927d09163a6c276851b0ac63b2c35785b5061a3b044e582b506ae4a342b348e990e63aea469c667118b099c9c3483d87221da2077c0ef00d11fde16b89868fbb14642b882a48d2f05540ef45a38b161afc2d146678aae19743e68f408cbb3aa42abc5570cba0d4c75a87dd2c2a0b442638ec91d9e1a2c333465d8cba155c75d883d2c2a3e542be8f8f0a321ddc3fb86971f1d1fde7728f8c8aaf197429f8587118a1fdc2ab88d2913f4264808455785a2131c2ab803b052e0d2c12d880d01263f8c67d8fc71cfd155e73a8037113e33ec2ab48d38fba3ad2462c65d0fee3aec41ec83d1ced1fde2c38b808fbb) (ReplayFast.packedGroup 6 0x12749f3401f8356001400f96251f2500ae96882d72825007e00f857f035602847c88e77020e010c0158f8f098a487c9f883a9027e054440d8f1b01323e1c42880bf04fe03ec9ce87af1ede4c640f394170e664b1a015ce771f2215fc076802b1edd03b61ea93a50b763c6a015c0051f261a8c01c802b1f1a03b424e96170b92459497486810ab23e54163928728fa3c6c17a88548057041c2bf84c100560ea478d42f59166430213cc107107507ee3c0858503f5007e0d5801f1d7506ae0d5801f04f10b668fd925284f302e400296251d9909b692894131d8d06ae05c81ab003e3b2a0d5c0b9003e36dc72c810703563b2426293f10a32206c92680070ef906ae0028ecd04da167c130857f1cb2041c41d8e9b0a46023425981ab1d82106c0a8827926320ebca2b850f02d6230c87b42798636041c0028ecd1b7209e42608ec7093a1e0c3b78bfc84f33b040a8857f020e20ec74d808d000a3b34259860f0d56143c13c8c1d234106ae291835128ce50dca9782a705b240ec38481ab28561da42c2917284db15fc72c810710763a6c29180bf009600147668db91d6a00e443f802b226e409c7638803100e12743c18883158e11c476781e7258e047c1d1820b1d8107ee0fd8759096a22743dd8568816f1d6c3a8822a8057148c260810720062634400816b112a54bc52693d6803f007c002802b2c4a3ed2015c01f0055028e4d28e6e80572694741401f803e5894136401f803e00ac051825f1ced028e00f80a3016e00aa051c26d003e00ac12f8e75007647c40518e7e84d3097c1098e7e81471274355816f0282023c2e482692af6012404a880d1fc63cf405182c70d02097c0768e80805700ac73442d78d4e163205bc16f0282023c2bf851b00a6040414990b1016e3432156c141020e00dca8a886284db007c0028f2d000a097c742805d800a15fc10980531f56040424f805d23c102de05b84e5089d097e083857f00a5095e2519060837f0a947ce40b5a0da025200fc0b52c4a02d4002801f1f263fdc7d582930c1e067626080bf000a053c88c8453214a20544098fb102d6221c56385232a5e136c7d08585023e3ee200fc0b508ae00140508f931c7a023c01f80bf011a128c13686bd2016480c00f82ad0586097a05ac0b5134a39da05ac0b5008e02fc046808f0afe053c4d28da11b4a0a4c3079119102a203440988870ffa2b1c4598e8104ae05ac0ce8197037e42940808e7f28ce450473c83770a7a0d3c2e242578a4602fca9784db1cf2161408f8e86816b095c16b86ab017e053c4d28e751cfe00ec151929d098201548528815101a204c05a816b110e3f8c5638e8111564f5c7f8852302ba0e8c1638e790eb6047c1f18e87087a16143c086a11e910b5e355849d011e55ec8b284ed134202fc2bf814f20fa446440a881110261fe44438929158e0b5c6d08e751d021e0c29181e7258e3a1c1d1811f041639e216bc2690092005c8b285c9020e00dc03681bf047e56bc30182d18f064af426b898284af0014125c9a51d090246245889b114a1452029c16f0ffe20dc431402b820e53aa002c053012200ac168824b04ae57e400291e926de58e40ad827f02db3c3c04e80a11ea63d644348f4103ce0de40b68f6101a60a363598ae884af092c0298091098e00148f4815b02ce3c3c3ec8f5c800b014c00280911ce5092e029802b01220d4c754402b8122014c0158f4a836b0284052c31302b657e48f480a5017e056c02180fb0f5e4c64a0b82d682fb128c0be417f82b647a2052d5f9083d024e05f838680a7014c04995f9014a0b44002802b012215fc0bf94191cf210fc9c9841f1cd105feafc82d10ca602840bf91e902b60bbc06981a5166505fe73c87c91d0104a67ce862b1f4d024e02980a5000a00ac04880930ca6028417782d10d5e16d41a98e5904ce128c25d8ec1087e1f24764932d1d9e11cc3458d208127024c05280530afe02840bf81291d6a57ec297901882ff128c168956309da0d4c0bf8ec9265a12847678e9b088a4e4a0bfc4c702f2199430a4093814a014c0028e591cea053c3a0941b101a108473f4053814a0014263805301263a0c8f4813f02b6059c7958f9f02de146c2bf864e8127014c05282d1000a00ac32980a10afe18b404993a51cf247a40ad82ef1e4225040b7851b0dfd024e316868905a2024c8f4815b02ce3c840b7851b27261bfc1fa86b912d9024e34484c71cea0a34448884d1cfe01242de849d206d014e0528005005615fc029809302523b2c34482d1098e194c050826709460bbc09982571d9e168435c85ff147e34a42de913b0b0a1464764412986a60292049c73b1cb1014e0158005014a024c26380531d963dec1a5880d1fc63f7c7e38c0b1f521284795405389460b4426386890ebe014c75a812911ae21748009507061e1684767823f0d7212142ff4129898e3f8c7ef8fc718163b1c2508e9a80a71a2416884c72232205440688e71fc619a41868fc700a616f49bc8e268127396473a803b0125029e17783a704950296002802b014e0294afc8f871cee4dbc8f482b702b63dbc78d8345074a21544169370814b029c002802b098e15fc73b8f9123d2182409f815b02ce3c6c0528f86814f00ac75d80a70056384c00284c70ca602840948e771c2e0954308865f1e320a3c78d840f1f0d04a601587cd1edd))) (q (q (ReplayFast.packedGroup 6 0x3e7202ec01f0d3a494402e94131f35017600f8617011a0e04292852707760284029c15d24d6185c34e92eb04ae4264adc858c804f057493595e50b1a1d9484c92f0803f001400f802700a6017404980a3087e15fc05b81a91e7102de2bf8387014f001479640a3800a3c947cf857f014609e473e40a38a360014b1c817d1f49024e02e805302b6024c02e804302b60264053801f016e10fc0138005014215fc07d851702663a340518fc08267001439684471d1612c445b40b780ba014c00f8f9f0e72107c7ce40a782fe0172051c1070af205e49f891f90385017600f8005004e014c02e80a3050a3e84749809510262b1c2bf800508b23cb2051c0051db23a84762857f070d01760298027003e001402e8523017e3b3414286cd01463e7c2bf9119102a204c4438ac7023e40347e2816b0b0a136a051c0051d9a0a1404a881510261fe456380a3087e029c0b5857f0381029e3cb93d6814700147d0405d80a6009c00f800500ba0a143668133000a15fc04a8813158e40340bc8fb080bb3b64762872d1dad014e9d38053004e029c00280a3003e01742bf80b702de0ab4742416f8afe001479c8e712bd6041c90f8f3b160a161479b40b78afe001476c8ea11cbe05bc083921f08420694582405d8afe001400f8027014e014c01f80b7034606ac02e8f2c8357001476c8ea11da605bc9288b3f0842069676b85851db5068e029803f016e009c05380050146007c0b581a300ba3ce4799829f2149068e01f80b7000a3b647508ed30a3605f6260805522b902de24f9174814705140a78ea080a7028c0538027003e028405b9319276215fc002817d00a63ce4750831b1ce105f610581a4816f029c0138005016e05f4796405382de04fc0808053087a0fa41fc9363166a09cc5984053967e2cdc2c284451db6014c79d40b78146043405b813f0202029c013801f05ee00140508333034610b42bf816b05b20b245bd8b75088a06aa05bc0a7004e007c00280b7041615fc0d2420b82de051458641a59e723a840a795eb1642161479d40b7814e009c00f82f7000a028419981a3085a15fc1648b1316f62dd405b8585088a3b6c54e81aa816b053c05a40a3800a009c05380a30142069400f82f701420bbc1648b32814f057481f80a728ce009c134801e814f05741d580bf011a009c00f80a1058a0bcc10588ab032e40ec08c89ad069a029c023885f0c4216742ca821c814f0bdc15f83a7014e2d8417f8b4885e70284013801f05ee0b1498c94df05e60574a0b82c9000a2ccc589817903623b5c1938e8a858b0eac0468027058a113417a862110bd0bd6823956303d90b16013801f286e09a617b80a10592029a0f6c0051f6249447d541ab8b0a1564ab18fbe819f001417a8ed6816f3b640a08f38814705bc0bc8f36804f007c17b80a10146009c05b834705ee11cc2c2878110ce1a9c01884291e2a11b41af838d07321fa406784b308ed033e17b90ad0a0e1b141628618816f007c05180b7004e26640d5841f011212cc3b783f5020e01ac81f8afd019e4c6485b81ed1f3e3e8c2c1868d21c102de01380a3003e0bdc0508269083e02dc1a3c4730106241435387810b0a4ba42b5856909ba2e6c8a540b784d2589401380a30a7e007c1a383f50ede2edc2bf8bad0d462ecc05b868d0eaa3e7a05bc0b71d1d0d1e04486a70b0a13fa16bc08925a24de4ab194130aa219ac9914269804e028c00f82f70356266423941ab804e028c00f899907ea0bdc1a3412382d23a4c58c4027803e028c0918f9d04d23ebc0d593a3004d06ae0918faf01463e7413493a32c2e15bc31d8f28804f3ca40138fa68247048c083806b0146007c2bc817927e2487c40e881f027e226456393dd038610fc0d58f9a84d3007c05182691f3a10fc09183271d9109a6091801f020e028c2bc817927e2206c40f880f158e070c21f8f9f22463b02091c123089e3a0c0518f9f003e47a40ad82d7093e0fb41348fae889f048c741844f01463e7c00f815108a63b447dd820510b1114e9288b1f1da9113e0518f9f003e127c2bf8faf025305e49ec883526c1048e051801f025258949d182870c1e0b2409196170ade1ce47ce863b1cd9048e2278f9d1d1239b42608122889f05e426280a9103620a422794af24a239aa227d2511cf509a60b7874a8253028c00f812904d2113c88c82051d01113e72e872d1cad09a6149829d1cad04ce88c82051f3904a6051801f0e724ac4094887481474e9c00f96250266113c13484530afe028c1568e8288a7053c2bf82f7050a114a134c14f0afe0bdc14f845319e609a44d28e6888a702fc0ae88ab162205ac15f95110169113e099814f2c4a113c741921f1f5d113e099801f029e0a7c04a82052c4a050e4d28e808267007cb128ecb089e050c09989991d9d050e05081a5028621d424e8b38889f3b2c05f815d19e621d410588ab074605ac93491571cb50ea672c92611d91084e0a783a904263e9a215ca9d1e4d10860a290c1115e187a16bc4cd05ae133a20dc0a1034a034c5868875028239a47938cf11e510fb679a92511e610ea605080d3214a3c9a1c3c55f115e11621c2cafd175614145d4435396822cbc1858b368697038cad293b4868f0b042b38b60868b081488c43298b06438218dc29f0e550bd69288ed2835712744e1849d0fc50246279809081db) (ReplayFast.packedGroup 6 0x3e9c23d84c11dde3ecc0ba80a90afa06fa054ce3305ee051c054957b123229ba0bac5170a363ca40aa80bf0d8e05ac8929135103501562628055003e0bdc0a38e7f1c56012c01b85190ae208c41528f271f36055422f80a91f0229bc4a8880d02023f8c3f081da82df3e3c54e8fa682db13142d58f8c82873ebc7d48133898a015628c857109e6015424580cd0217226c30388bf0bae1522067d30920460b72053c01f1d96029c067810b0b0e3b1c75d86a301263b3c346857d17ad042e7638ec909e6130405095fb2256226c45f85710a3203342a486070eea1a8c07240cf803e033c76580a71d7602941d440a79d96007c0998e59009603b476380a702123b22054c45f054e042c0544133803e36dc01341298d9e459a033c49d00ce172435191e7200e17ea084c6ab2805009e355802681f7007c067c5872c2d02ee3518460814b3b9400f40878222011c0b1810b06a2165cae680df168e008c6ee87050f721144a40960a804f128c043401f800a007c0138f5e81271a9c0fd4071905e3c3a015c6a30b92127424a867b1aee1572013c01f004e024c0158e73019e3d2c9a180708057024c00f802701424dbc01592d32bda09fc7a582c9014a05b2049c01f004e3d7405d8f4b0592024c0258b1b1eb603ec038c0711e8103ee7a593a507aa3d4c787837913323d82067c0890c2e0e0434e82f727ce407c1588b15203625ec2d985ad0be2176434f832f0fbe158a05dc0b9004d00ae16b802a804f007c05d8ea919e63d2c7ac8027237a2c7c01d81531e82169c7a940bb803e1aac06796250176185c7548e731e820a2c0f38a6f101a4474163867d0b9247547ac40bbac4a033c00f8f5d07be3aa46f88df51ce63d04025803706b2079c40a880d223a1fe47f1889505aa0b4c96380ed1eb253ac23d84c1258a494c08481050fea13c405d40cf803e0bdc58a86ab2c4a033c7ae861719ea0aac8c692eb0e9203ec787812913323aa47398f5b0096184a094c51b003e3aa40a48e731ec200dc2be932e81f702342ab83ee819f58940f9801f01f63aa417b8df11bea3d6406787b11ce503ee13082f7162a1aac2e4935d093a180c24a8023002e268416840cf85263aa2053c60f0199024eb128e7280d30d041f040279e963d7454e8f58803f01a4013801f000a028405380932bf202e47d08f930afe10fc12a93928127009c0348093014e0014766825f1d09024ea0c801e80d3007caf28069003e1614b12869d0c2e009c05081330126022402195f901720e0425982f9077230041a384810aa2499c47880cf0c920bac8bb93190709033e30b869d25d64262049c01f0c2e1a7403480a1004e5894067901b0c9203ec04985530cf623c42a88521096e3fb42f085c70251024e30b80930701033e00f80690d3a185c06785530cf603ae2ec8fec819f007c06786470c2e0e0434e8623000a3fb42f885d90bda24dc33d896712d625c4853893b060e0e244368715044e1a4c0ba894910f223ca067c01f0c2e0e0400f80cf0d3a185c7f685f10bb224dc33d896712d625c48538977071221b438a822702ea137c0758948826701a400f869d0c2e04cc2a985c90cf504a609480690b0a009c0a141298ece0abc0944143a2ee05a474993148267007c8ff802126b9024e2c286170d3a4bac049903522ee0abc1fd811f211903ee07d816881270064ad480292116038c3f393190a8e4232034c01f2bca007c0499625014204cc9a1858d0c2e02241c080b900861a747f681430bb2172c2cd864906321f1c2f19267006a0bac1b68068828719ec33e85d50bce08dc11985e3006904ce00f8617012602241c0849d0d4a13748b24093803e57942c68cf3004e589404981690835024e00f8cf30d3609fc04941298d3a185c1dc83f32b86499a08fc69d0c2e15542ad83810932499a07dc69d0c2e406c2028648819f1a7430b86490bda3fb205bc3d101a1016602c838081530cac19782e304a1024e0138875068a084a02ec69d0c2e17c42ec842f25a9009e02e8027000a024c1258ecc8127009c046801f000a02fc049852310be181c0548ecd051e44640ce881510263eac4438ac7093e047c9968fb88153023442f86070a4600fc05f800501463e8471e8e3b02ba1514a9792cb24663df40cb8377051607e40ce93791f55028e0028ecc8127009c00f80050126028c7d881ed068a502414d8f92814700142bf80cf1dae502424f81291d7d024e013801f000a3e8471d81ed007e02342439563093e4de437b840f0779014e30b808d0702149c1dd869d017e056c3368052804f009c02ec1b5003d009e013801f0c2e02341c085170776024c02e801f0776185c04683810a2e009c04981510afe0edc292869d014602fc01f80a91f1e10fc14d8d0d012a13944068813112a2b1c45981c50a720404282874901c24c2c3268649249e3e9c1b08b3b2ac502a634e861728123e9caf280e50b1a47543e3880d16ba4c247bc40a3803e3b24049c151243e024c0518e58812705e42bf9225040a024c94088350002486c96640a38d3a09b2049c4c50d3a3f8c45180a90a9a0b1c3ba9266804f007c05080a5004d014ea308437041d009e00f83bb00a6009c02ec1431d91009e029801f0c2e02341c085250a4e1a7497583bb0142009c2628ec10cae39e2029c01f0c2e02341c085250a4e0eec050805d00a6)) (q (ReplayFast.packedGroup 6 0x3e14e8151001e221c44288b511b644fa07ad28310262b1c07a41c38046005c06d4193812e12f427985710a32203440988a327ca22cc3db85490c1618348b1882b0a72109c0c992a6837f02c417286a9251602cc196826b243106d60cd83d683572acc2778d8a83531afc03195db122608bc24e931f01fa13e4a1690391f921b3c36d8729065e1fac47e82a70ee10696279959123a5068e53d805723d200f40e3831700f9067635c8d24832f1ae43948604831b20f41c8956e8053188c17b81af0ede11cc24090e3005105fe36d852102fa0d242b2417d8a421cf41c041798dbe188417c417588f639fa0b7c6ed0f81050e23d8f588277146c91390c082731d6c14887cf00ba235c009949481bb037406f80bd29fd0486157941c8217054c3bd4109830a2f7c8a1815508be08d40ed40f58afe420a077c097102e0aca075c68906224e5c87e4015aaae048400a40e588f612fc8a740b785961a2446e88610ff24004187900f0b42271a055c6090d1227b2052c2cb24b6000c4dd40a3848a00e44948841040102861428037098614648e791bb00263fca04cc34d08110176307929280ab010c044815b017e148c1ea885f083e47a404c813b0c3a0fac06d94df03e203ba029c69d009d012e74395eb1ce500a68638fa2804f147c80d4021829e0dfa00fd5f900860c4c15b805280331a7480d90792545003e21f875b07c50016007800500523e4c0138021006e006400f80a104aa0a148de825b1f5613147d8858719f500a60078005004e008400c801f0d6e50547d8941b00aa3eaa013c01f208200a2010c00f000a3a14a0c80198032410400f40198052003c002801900423ed474280271f26448c40988b3053e012c3a4801f237e25447be81010a76011c796911528ce534a013c0290042001400780191d0a3ed43a48037001e007c00280271f6249f479695d71022204c49488b30a7644da013c00f000a007c01b84c50ae21464152932f1f4204fc22f94eb22060404406923503b50086014800f000a3ed40528fab004e001400780a51f56007c71e801901463ec40c688c90edd006600c80210052013c007800500ba3eac35e80268147003c00f80050ae21464b03917d0f0e3cb202ec04f0d0a003c00f800500ba3e4c7728e852246205446e86b9297a3ee202ec005001e1afcb138fb8804f2a747c9402189a20066007801f000a00642c584c900410066013800f003e00142c3858b0052006400780051f623eac02e80551d090176a79801e8053003c0514027803e53c4264858b001e0014010c04f2c3e3ee200ccf931f6a53e47dc400f803e4104013869d0c2e007c050800f00421bec00c901f0996178408480b68043003c013869d0c2e007c32480190bda132a00cc58702ca3fb2007c0270d3a007ca0180272bca003c013801f0b160394010935d011a006401496250d3a3fb402e816303aa075cb0d80e10a661cd442786c3058e176480d827f02de02ac4a889710a22255202ec0271fda003c00f858b01ca017480d85b50bb204e4075405d804e039400f858b001e3fb402e80192b9a00849ae96250d3a185c97580a101ea40d48bb824f076e04e420085cb0bca26ac8908413128a25ac4b88937267e253207ac27f011a0064014801f01c6037438389d30802040407a85df136e05bc4a885a480bb1a7430b917f01d60abc13e805d203503ae00c80292c360d2a007c0270d3a185c32492a304fe007c2c580e5011a00640148fed0bb21b0c33e8aed058e0eb481a80eb02c6075c4c88f2f1f46003c7d940eb8d3a185c3248fed0bb21b0c2da92a301c6569406e89d3285e0abc0a140e5804e579401380eb0722185c1c0801f0b1603940aa816305b5039600f802701d6162c30b838102da1a742b185cb1fda17942ec901b02ea0e442f180e520ca56dc07140e5803e009c075858b0c2e0e040b6869d0ac6172c7f685e50bb2406c0ba85c70722178c2b7802b0a2e5894975876707f6100406f81cf021605e418086790cfe03947d6417981423e3473b8f8f2c0a4be20bac3910d3a185c97582f7055e44040a3908120ca448402c815501bd03ae013861707021a7400f92a30c9216d4075901f0996176433e85630a561fb2075c0270d3a185c3248381003e162c075856282df19fc767416d8e0a21ba0b2c69d0c2e17842f686c315da1c4432441438bb217c42b18aed07024a844c885dc82731a7430b867b15da50a2085d1b7067604d2084c7c30bc21b0a07dd1c302c9009e00f9041004d02a6a5883250701029e3679504812715f459640658df222d202ac04b27ba225c44e880f1016208c5378a69238e09fc92a4027803e029c0138587021201540328e83006e3e44b0b91bd1f51019635180a70212015400f80270b0e024c0858065102622cc07d801f028649f4215882f01523eb2085ce771d0e0a7c346857d0ea2342c2568d8f1cf210141f88c9702721692049c01f0b0e2864b0b810b009600dc0328811102624a4459913701263c9c29d88b90e9226e47cd41439f2a20bc219406580ca29ba099c0372bae448c78d410b9cee2a7473f4109803e02ec01340a9953a3e5202ac01f0212009e0538cf3004e589402a816f1f5d015635184c500aa3ea474184f30a3215c43f8810b27b90156099816c804f1a8c6798143003e0bdc0a380270d4633cc05380551d02) (q (ReplayFast.packedGroup 6 0x3a0426182310ade162c74387770d0e146488780631cfe11ec279825283a739e48b48e7481330b5472c8e7303a6026413b8e76813316147438e69028215bc32982310116026445a88ad0ff20b6425f8e7f00c64aa448985590aaa126c98f951d28b10b661188e690a360b647418609296e44e4a668e7e85b308c40d0819f045e1adc16c41a18342513216cce691b4a36841bb82d70e8a39e216bc4e726520b1c8478e74813308c40cf822f1cd2146c0458da51b42538c2fb94531d0639e43a484f70d6e0abc9088377076a116c04c41d39cd20b5472c8e7303a63a0216ac2d71d020b5405c8e7685af39a42c28e87274e02e473c8e7705960de216ace691ce64e9ca388e7884ef39a473981d31d0216140e241d3828215bc26181730ffe20dc45d946f2436454c25340139cb239cc0a78012838b074c74340139d02134428c8e591ce6130c2b782d71cf20b5421f829b223217a440a880d10261fe44518ac7038a141432a8549002612ac32d827685af0d5c8d18e7485ab396437a8e7885a70be450042b78a46066c2df4269a74e010c05c928484bf15bc268425b8e9e4e8c15d415f8f1a06840af425797ba2efc2648be884a7472c2a4423ba232408c9f64223853e1a24304803704a6448a100c3a5055907fe7c98e77067a3e320d2c4bd034904b691c80ad0ca2163c09682330069039621c80d881130224072861b07221104072861b0112007c1c0873f0a4e0e4427b86af268a134432685ed0bb20ac433d822303fe163403087eb08320802111c01f01ca088c9a285ed0d5e134430d808907021cfc1c88b451f4658040eb81d12799088e30d86dd0db61b4c15c842483ff21248194131968a0f4a072d3a302621abc268941b2bf2027430b81ff0a7e500c574822b2b1a088c28d8f8708e608ec7ab8f3f01ca3d5211dcf87090242443458fa084473e1c2398f251e1e1a2c2408bb283ff007c35784d10ade04c4a0d94192bf2027430b8f9d208202e40ff816b0a3239e4109d2f91f3507fe7c38f9d17c202cca3f820125da0d4c7a981731e41068e94b879302bf10e4059413181120e040af82f90a4a068cac686af02621b7c00f809d016207c426780890702138426c82f903fe42042b185d90c9107fea0c941b099e05947c38795279240fc00f809d1f3a3dcc268856f01120e0428b813f008640a401a827f00be39e401c824503fe0d0413780e1135a2d620ffc1e703fa07fc42185a11166190a0ffc1ff107e225473c93dd1f3504c600f80890702057c17c86cf0a4a068cac686af099e134427084d9013a04c4109801700c2026c11193c904020d7498c905501c1088e8408fa30f1642e432485ed2c01084e36795db206602bc2c7879324720d7c3288b4503a242047d180d12c0108062c7805f034e088a0d1c01f2b8a501c00b865106e2080435b81a28403571415c84d10c9a1d942c641a38d3a163a0afc089070208040af86af034608ec3248257003e1abc268941b02620274109858d0eda1ab42aa86fb01662f847e782ed25da17f211dc20101120e040af823b03464d1435784d10c8e17b412d8fa3042611cc2c683b92c01096e357825795d24e8c294423b83461abc044801f0702027c81490110c9a005c83c95db206602bc57493c9247210720d1c6af09a24d1415890110c9a17c437890788263007c53991e925a6015c82c81a30f9604c44244213803e53241e9852882bf007c9a0940702be005c29480af0aaa4fda100c089003e0e043a795e5040257149a0940702be005c294811f015d080600f8fed2bca1d3c34e808907024e8c294853f280626641dc822b08e619ec2f0867e803f007c107820104261a74a01825084270804044861707024d0cb12802b033a095411882052bf217041254201840208d200fc201046a0b6405c8227035e007c13695f90ba2092a100c0b904024dca105c0890116093a100d04128320adc12a82b90496080413f941b04164e8c18f82688403194c17782b9040208fc12286af28360b2c12d830108e6020c574821309fa13cc5bc42018596194c17782b705722d2c4638b75087e0942032c065033a1a2411d82d50461067605c822680cb01940ce88e5044d067612b8065a746019434482d905ae09b2032d3a505b61a2417b82d90ca60b4c12f806504020bbc165819c85b71a2417b82d90ca64e7416982ef050e0b2c0ce8201282251aca8342578172095a16cd04104a10b5ea34824a85ab47a4b1c816702b602e4102824b04da089c23d84bf29650b4e169870f04a90b4e251823085a31a7494842c98c2e16d47f5401180225102162c3732aed02de14380b6855b183c3e7851b240901963a880652181049600884a90249079614f8095102a1fe492181e511ba3ffc9b685a10e010016002887c855700146e9428f800a3bfa13ec0051ded09e60028dd084e700146e7426d800a3b8a134c0051dbd097e0028edc84b700147314257800a3ba212ac0051dd509460028ee6849f0014748424b800a3be211bc0051e0508d60028f00846300147304227800a3bc2109c0051cc9083e0028efc841700147794205800a3bea100c0051dd907ee0028dcc83f3130c34586ee80370d5400d41ed83da2fcc684851119f907b60f68bf10a16340a0f6c5050a062fda0a8c15117822f442888b0282a305445e3850b1601054628285031611) (ReplayFast.packedGroup 6 0x30c9958be1033e35844ef8aad11c64482061c8c924ee16240c8856b0f0a030c9cd943282df0e545138248818726641e940c18dbe030434140998df61da2025c1c9136900ae04584b50cee05f42b6400f80c6244c98f95db01fa030a001cda11b4a08c40018e85001e026405583c5005639cc95b9631016211740b19121069a54340b880de805702641db80ab011239640018e8504621d3c73b83c50c2e012c0078e811b4a36840a7802b0a4a149c142823b0e922802015c0031d0a08c40558099076e022472c83c50c2e003c7408e6902e61ffc45d802b045239fa055c099274e02640018e85046236946d080ab1ce604c695b96310162046e22e81632242004c2c581e281573a0c72c82930c1e003c74080031d0a08c488c880d27ca39fc031935c8133000c7428231009639e40078e8101160264741874f078a39dc0558e7f097a046c77792b71d0e03642b192670b7a13cc163848906f2225c7348ab7299214b472c411b815639fc73c80031d0a08c404c8e830096003c7408da51b4239cc08d88bd1cd1046e1e2861709a2133c292852702ca227c84c858d0c921f7c3e3825b0b3e0f32055c0031d0a08c473c80991d060f143a7804b09a2003c6d28da100c6244c11285cf0156163408d91b70ec64bc495185b9157a1c2c85682ba823739e473b8e73001e3a042e88e68815708c495482c71226000c74280991d061d3c73b8eef030a3a1c1bc8e688133012c268856f0156026473f40ab8c1e003c7408519046212f4a3a93e5064639cc4568e6929920b7472c4099a9e2012e00186a31d09004e22e816322420d34a8680df038640d481993072729003e0018e85001e2664743400f9b42369411880031d0a003c73c819f0162004c35582e503420c841bb4013801e39e40038e831cee004c73995eb05b1004e118819f00063a14058800f1cf236946d08191256e1e8ca13400f800e3a0c0018e8504620edc00986850d4e1aac73b829d001e06442c392b7218642cc291813f040239a2007c0031d0a004c35380071d0e1aac73b8e830d0a08c473995eb0b02396400793eb0da1004e0098e69000e3a0c148823103ea22b412f855e8027001c741860f00063a14118819b056e3a1c05990dd2b160b9409f83a315c239da003c0031d0a08c4045861705f21d3c73b83bb1cd213dc34e8da51b425794a018999023e0ee474380b30cf60b1c2e3837905a61b943b38e78800708c40d58e770006004c72c800727d639a40258e8305960de41468e868097000c11880131cb2001c9f58e690296146c0d58e770eb651b446b88db296e22cc73f8539265615fc7394007802639641188003035639dc74084c300963a0c3048689053a51b44f488d71ce6532473480070296150a025ce81002639640d58e77013a39d402586af09a202642c581f88097077c009c003035639dc0478153053602ac741811b0d0a1a2c7438b451ce6012c740823b0e92004a025c0ab00963a0a08dc1ab1cee000c08d86f51ce5046e0558e83000606ac73b8231168a3a1c0988e810a5a15cc3bb816e8157000c0d580ab1ced000e73c86530462022c0018089268a046c740817509921acc74384ef0ae637fa0bac11b035639dc0ba8b450eca004a0bac23109a215bc74081ab1cee194c0458e8709de1a2c3bb825682373964025c1ab1cee1abc26894030b0a071473940039d06000c025811b1cb213340d58e77053e3a0428c84c30c1208c42b782531ce6446440688a327ca4e6473f411b9cf2000c0258e810a32130c0d58e770ca608c49d28e7529aa05d48a7404b8462012c72c93eb16aa0264266404b9d0613340d58e770b0e161402540039d0606ac73b82310236000c74085870b0a39cc04c8e8727d657ac72c4003899239e40018e6903a6077e9d18e5883a714fc1298e73035639dc34481d282373a0c73c81ab1cee08c40ef8e81000639a400381851ce615d408d8e59053e44644b0872282374e8c73440079d021824003823080071824118800302d6001e48980af1cfe01240664003823614642618609035639dc9d38e59053e169489c880d012e000c003918a83bf06ac741865304620b5c73481df05b34e9c72c42d7ab16066c55f843501662f8417641df8462067c6d28da105ae39cc0c88be10f46058c0ef42d78a3606ac73b92d7101a52dc24e8e7e83f307e474342d586e2017c2c741d3829e1de20d5c1ab111a074c16b84af05a90b5e11883d303550b5673f84bf08f608c432981ab03a60b547348e87203e3a0c304813b1ce50b56ac59237157d074e11881ab0342067c32985870b0a0264ac584830a46066c91b856d09f61b6c1fb41ab846208bc6d28da11d020b5473982d9015e40ccaed816b058e184416d80992a42065473f81ab0d7e40e428c949f22f622ec7e4800b10a247d419741ab85aa0b6ca908e7f1b4a08c46d082d9015e08bc04c90ed032a184481982c702d63a043298e870eee1af427e80b909e6153c72c81ab11761a1c4288e8305ae1dac0e942db84620b547398e810ca6022c2688def0d0a13bc74387770af6095a16cc2310c22018c73f8049019a3a0216ace81098608c432982d51d062d1480f93ab1d0e1ddc30882d91cb20b6c0248063019a39fa16dc5190ade4b3c05785a502d6072c4e78a2c85b3479491681cb22a90b56129958284ef15dc88742538c12))))) (q (q (q (ReplayFast.packedGroup 6 0x3402f8023203e1adc11783771f92425406180cf168a0614232813d026a12d4292852703aa426432490650eda1bec1d040cf801a1adc02f822f06ee3f2484a80c3002e48b4011805b1152506c80f856f0e9e54cc001858d20720cb435882c7015a09fc09e8135096a145c2928527027e42643248749011a3b247668ec11d8e3ad43088b5122d1023601b8a9e8117041c57e4065801a1274af3402b80b600ac0324087960e2bf41858af680db4fac0064065abe20032015c00d00ca01b41748523033600aa036c483001900ae0b9802b01f204f4a9783ae80cb00340cd80b280bb4d6c006405b801a066c02d852300460684ac7813d02ba0eba02dd2d90019007e00a86db02f10056045800d802a5064006805b0006005400f824f00ca1abc164825500a2017467891d304a2225c44e880f10164c24879824b047e048202ec05b0006005400f824f00ca1abc1648255006e083c02e83bb200609b4401828b028246a2032c015001a185c02d8003003e093c01b86af044e0194909805d0a32144c033c4bd09e6225445185010bd501962b8857f00b9016e102941b0029015614f82088073127c0014015851e016c127904104a2016c127819d00da016c1278299007207cc02180b90416589400a8003093a45947fa8067048a03fc2d0812909f218d4069403980ca08d200ac087053215fc820962500aa000c01c8107048a0814136847b2006014428d8145100648ac30781e70029021e03282352c4a000c102925d041d01b602d824f20820944036824b274a0952036c57f0c764e8c136405b80da021c006800300b60a3c0d7805d0c1e1fc40768204810f016ca79806c80b70a3c0438251011a01b4147860f1fee081406c8fef2c4a012402d80cd041d021e1288087011b000c00692130209021e12a803b029e0a8c04b881511ba203403693fb040a11ec06c9625046a5104a8380d3041d01b6036828f010e0234006800300ba089c891880d112a4f74082408d820600fc149825102220174155827304f207ec1138255040a14642b880cf0496058c0bb814904da023405f818702ae4b2c1e5915082ef11ec01d87410e46064a0abc163022200fc05f8a3d2a86061c9658183144e4542081cee504a1021e036825100da0a3c08180870006003402e860f0fe204166798204820701b4147805d0fba092a036c06d2232205440688dd11ce1fe4113828f2bd6183c06c80d3041e4f941028cf3046a20cc26181e881b3127425182490409034e042823680db0a4c142827c803b58044c880d8801b0034107800704a20034069820f003a000c0fb824f00da08dc2c284d3093a484c10240d3846207dc1278293046a08c434387510c12000c0fb837d049d01b635c86bd1f290176107800704a1007611a82310c1207dc1278003006e448c14f868913da27c440a88110ea223744308845125218bc069801d066a055c122830f059e09e402e81fd001601b40839123102a21843448157048a2044494803700da0e0c14f830f059e1824422833501a627c43a889ed0896223c082882480bb00dc1bd810300ba1fea081c37b0c66112a00ec231046a1a240fb824f053e18240019123102a237431787f9003a164420640eb829e03d200ec231046a1a240fb824f053e18240019123102a2374317803713e21d5c211801c81a70b34121830e803b003411a82310c121a240fb824f0006448c14f881511ba18bc4738861006e27c448e88d10596007202ec10303790076344860901d60c4418784bf0cc5003611a800d03ee093c0508002801b08d411881f7049e000c11384c30a3215c400e8815101a204c45388a31166003402e82370ea21a1c3bb853480bb146401b85710216092c3048747040a14fc24e94ed04a2053c07a91852b3a034a006c609003a20349ea847d001a11fc40988b3102224a440a88dd0a321d1c10281fb04f200dc12a82a32a0e08dc24e94ed04a2053c08380f5230a08ec036817b02ee13a43a68241048d007628c80370ae2042c12586090e8e0814139853f0c464a0c128801d04aa0a8c04b814904da02fc1d581870f26017411b849d29d9017626185190ea21a1c3bb805d0d7a2b9200ec16308be0a9c1a8956921d6168c00e423184a6000c11a828f27b608c2129c20f051e08c40fb824f000e0944124d213000508c6a0d820483f305ac07a41f7803e08d4032828e8323576c1c5903282ab0644ae7818502aa07dcb1841df8d9655ba0e9c51b244e14da0d4c58d09a1068e35e84d328964e24489931f0352298c36d81a2838b054c2b8877a83571b641da413b897e04ea0c8c18501662f84a3d862882eb0e4442b417381160e020b8c6170ba5030e1d78199086202ca05dc6b915d102962798b02800f02ec2c380a508d6001a052c0c302e202ec00f824f0b0e00dc93e826d2bae2044409892911661abc67d820500a243cc8df806f047e0954080853b168616d43a4824b0c92029430b823482e3030c4398226817721cc061822724fa02ec061826c8177161c061851b2082093c0b880bb224600dc4068811102624a4459882f046e1ae4042849d040a0144a5b88b900de08d4125853b0f02118c3d040bb818641041278171053e052411880c32082093c23080bb2c2a23143428235046e09543048751007627620b8c0c3051d02ae01b80aa81870f4c0c885892982) (ReplayFast.packedGroup 6 0x181c09d81371d9d04ee0b48e9323860e7c1cc80df0312139474c81d31d4d04de11e8c7d03de32aa084c6b729e204247638ec9001a0014a99800327ba226c45f8ea904523a6a084c00d1b7236dc35b94f1045e2d140959193288e09fc1578ec11d8e003400295330006042474e831f1dad042628c88cd1d9903f607e812b0d7a0422095c7e50019042605c800d01fa133c084846506c60d84268858b0c4604a400382f7028e08bc00294471f923b3c09d81370d9e1b7c0538621003a05cc8e1839f0bda21bc095413b802a00341b184d10b16001c81a8391003a470c1cf85ed025504de00a800d06c613442c580070a5205cc0ef818d0c4213ac00e859523860e7c095d3110237046c1614109801a188c07e812905ee051c003822f000a464c36986d50dae14a40844129a362003207ec6bd01fa134208cd31d025503f605c86bd01fa36dc2c28129001e00147668ec71d9e3aa408c8e9a812300346db81a1033e08bc0598091025636e490c412b801a40cc117800506c609ac190832d02d2535c0e14129801a06840cf822f000a0b9418e912f04f6024417e94d708b605a40e1400f801a001424e800f095d03f607e80b91d910366006800501b103f600680050a7e04a403189130ca203f494d412981723b1c00681290a3a54cc3978002825302e40028e9a82430034002812b20650466304847b02750426310817281f30034a2c8599114205ca06cd033065a02cc02f89b481a70d8490740cf801a182403187770d0e09da052c037012e4a0c1814091801a54cc15089ad0659016e06c8f68800b001402d80cf01221274052408d8ae2146404640a5801a4c7cafe81a2812302e4006809100b654cc00180a5019b3b1c76493db1d99029600680050122016c07f80a52a6603340d7811908ce1afc069839f233615bc4d6832f04fe0cdc067800301f23e9c09081af021214648fb895b0a0625ca07cc00d019a54cc12440cd8122001435f805b019e4f2406640a5801a0244002805b019e54cc00180f9017203340528fa724263b22052c0cf00b6001404880f9017203340528ecd02430034a99800319e23eaa052c00d2a66000c067805b000a024407c80b9019a041c052892b0213130c08286090a32473494140a5801a033c02d8005012203e405c80cd2a66000c0838337014a3b1a066cf5f1eb63d640069533000601440828609019903e60068185119d024600680050d7e016c07f80d3045e4e2417280b3063a05ac048903904f50246006953300060bdc58a8e291c5e15e4ac04005801a016c07f80d32a66000c17b80050d564e2417283370166061407c835b0dba2c547148119075a38bc71f81070b06024207cc005001a1aac17280ff045e0c7406983770642547c05980cf0172133c26882c327c617643ae40ed8eaa1d447cf40d99ed620147b340058d7a003402d80d30f22033c076800501b23ecca99800301f24cc47d693dd112e1f147dc40f9801a54cc00280b900b6034c3c880cf01da036400184cf093a03e47d640d9801a005402d80ff019e034ca9984cf09a20a842c692cf030a075401180b3026e04d433880d91f9217e4364883d00390366006822f065e539c9dc82df2c020e7c8c9409180a212f4279809118121e7c6064005801a0014067805b01a61e4407695330006040c06c81210b1a12bc082cf5d1f5e3ea46788eca81b3003402d80d9000a0d8c06780d30f2203b40948109001a54cc001858d1ebe041c2c1810518261e7c3d38c1107322fea094c00d00b61a1c090858d095e2f5c58383370a122f3a090c00d06c60422082c1af020e160c2c68c0e81b3016c7d980cf1f6e133c24e810301b23eb2081c00d299206a206cc00d2a66000c9ee8897097a11ec06c80f99ec2484c76740d9801a034c96781850046112406c4005801a033c02d80d30f2203b407f822f06ee390400680ff045e033c02d80d30f2203b41bb87190dae1b2482e80f9000a4b3c0c2876909d6008cb00930308be075c90e9528800b1c7c6fe80051bf6380434387a481f303e407fc00d00be065405740f9801a033c02d80d30f2203b4117905d06ee003438c871f01a6016c3c880cf2a66000c083858301f238cc006944b0e3e1ddc7228051097a13cc2c9809081f330546028c170f564c1c60c40ed801a54cc00182f706d20d6c0a38b151c76046471b8e2f1c7e041cabf40d9802a04f436c9528819f033c069c00d05c2066405940cf801a016c1d8901f019e4b3c06c800d019e02bc96780d302d6506c80f856f01da003402d9533000603fc71940ed801a033c0578195259e54cc069836302321c640b5805b28360cdc454901f0ade000c6ee8e0b01da0a240f682b101f103b60448db481a7003407686b7019e02bc0ca822f283622a40b580d306ee3f2484a92cf00b6407c2b79533000603e407f80eb1eb503fe28c92f91eb23e6c0a680f481f33b24ac08ec681db003406780af032a08bca0d88a901a64b3c02d901f0562212c2c640d3801a016ca99800305ee03b2067c00d00b622a4a0d953300060bdc06980cf01db381c58a8e2924ba38ba069d01f07620d8c36480d301da22a482a8015001a00941b19533002e222c0118ddd01c103b602d80d981b217c435a858c81b30abc4ac858c81a70034369802307621adc0c2952901a60abca0e85f12519034e8a1800c819f)) (q (ReplayFast.packedGroup 6 0x144f2423188320032117c01507b508a60028e12844f4b3c0064215802a0f22109c3c50019083e5f0800c841700147c34209800a3c52102c0051f290806b07800c81e703cc00641fba4de00320fcd5db0019067e0cf800c83ef538400641f5a63e00320f7c2e7001907b6a4c800c83d7512c00641e9800a510a0efd1930019076e00a821483b3445c00641d5802a0eca0e9c015264506fe954800c837b00148f141bb83ea00320dbc0150725068e00a83908343244c00640b1816200320cec0052165066e86e800c83332754006419594f60032030c0610019017e02f800c832700147c84191800a3aea0c7c0051e95062e0028e16831300147c74185802a0e02062c0150189060e0028f9282f700141764179800a3c6a056c0ad001905de002847282e7001423a4157800a11ba0a6c0050581051e00282bc828300147c6413d800a09c202bc057001904ee0028f6e806b005401a40b381660032057c0af001904de819800c8257066c0064129830a0032090c18f0019018e031800c823700543ed883c8233058c97e410f801a070c06d94ad015d03d6006800501e904160028eb881fb003400a819081f30034002821d240207ac2c740f5992a428c2c740ef801a001416a40e59eae08047b540d99eca08047aa40b9801a01841169032812300141af836b08e901c600a800d08aa0394059402d86ea0dbc0d3401d800a0afa007c0051e960a147544005aa4202e4038801d000e003c0028f58801f0034038801d000e003c3a78f5e800b00340028071003a001c787851b01220084a998003006e0acc40b809705163d0200ec00d00e2003c3a795330006024401b80050172007478795210042146c0168f691ec6211c077402d801e407ca90858d1eb20034048800f0e9e54cc00187f127ba181c308889705e23d1c40793091ead007600682f700e22c54117800f0d6e0ec4095801d055e5074a2385f12326192c303800d2a66000c71987f10ee5007605c807101b2003400786b708ca09ac19682c7288e09fc1b182f7162a5484095822f224200740ed816b001a0244a998003006e00143bf8097102a20343fc800d001e1d3c002802d1e2e482c796402d801a003c80f856f2a66000c0fa851b04263e7200ec00d000a003c35b83b10e9e1194135832d01f2511c13f94510256407c048813f039602bc011801701ea00b42fe8647003a3ecc7d68fb91f463cbc25e874481eb003400786b704d60cb416383b1203e15bca998003012200dc00283a101c217b4272961b0c92181c08780fd1e2d036600a800d001e1d3ca2884ef000a04ac0d586b701720bdc0388b15045e407c8c9871d0d921b4c36b87191bba1db482a8529070203d406f81cb03ae036207ac015001a0014007812b0356514435b901f03b2073c06cc889016618f4aa740b99152003a038c00d2a66000c04881af006e0014010928301ea20440b5892927de02ba007c105001e04a4038800d05ee051c117812b000e0364089919280e3003417b800f028e08bc0958105000e04a406c919300e202e206cc00d000a54cc0018e331c7a378c43b87728173003400786bd02560bdc0a3822f0122023c1b1811b288d01c60068091001e04ac17b8147000e08bca998003006e023c00286bd04c2133c26894e70efe0d9404b880d112a02e48c9834f00e102e60069533000638cc9ee877280e30034130804706c611941d087270bda2d1c0db850c801f0034002809100420414a998003006e01c4787851b017211ec00780b305ca04647af400f801a01c46fb82f7162a003c00281211ebe03640df80d282430034038953300060414002809100423c3c28d80b908f600dc08cc4bf0f7902e600680051e1e3d6408c92a912261824163816b017101c600680050122003c0109533000601c409081f9122504860069533000602449418813158e1afc0028f27210a2ba47d34071801a54cc00192130121003e0068091020a0014a9980030042003c0388fad24263d82038c00d012254cc001803721f60034a998003012200dc002880d1022204c44a8929116601c4a7190c1247e129487c8f2680e302440028070823300347ac93891ebd0416082800f001a04140028f2b00c644bc7da95db045e512c04882f7000e051c7d7811909861d142c58f9f2242554a08cc00d05ee051c082818b000e018caed912f045e512c04880051f6a3cac7d784c30e8a004c7cf4105820a04640038fae82330034a998003012200dc08c881112523d748018fa88233003408c95330006024401b81bb1eb9041629f8121001a02440479533000604a408241219f6a3ea4006953300064f7444b81190a3a472208cc0051e550366006822f05ca04a435580b3063a486409080d909261a02084cfdf024a511207ec00d2a66000c04880370de502e600695330006024401b829321f6205440687f91fbe4902048c0b9001a042404882e5016605ac89780490e9e04a49c486ab063a03f411780051d3e37047688eab243220c476a4109801a0244897805f05ca02cc09486ab063a00141ad835d01a606fc13d832101720462048c0b901fa3b2c76686b7012253c4763409188f612fc6dc8015001a36dc08480070d6e407c1d88091034255ac27b878d000a06ac0cf856f045e0ddc7e49095026e1ab43b6907928b2529209bc015000e05a474984f705a6) (q (ReplayFast.packedGroup 6 0x133c0ad80d3034e012c07b843b0602016c0b781a308ee038202dd145060100ce9d380bd2082000404d813f003e02cc0b580dd028600cc02d808b030203261d2875b03060884191408b9eae146c25f818a80b7410412c4033a08203747ac401f803e026c01984cf0d721a1409f93a72082096482080dd0286000405e818101ca036425f84d52985007e04d8033099e1ae400f806104b60754077820d208203dc0b3824b011500ce13480ef208208340ea80f7003e01840bd843904b64e9402d84c90d7217cc01985310191016e9d280ef208208340ea80f7003e01840bd843904b60094163800101ba02f426880fb04d616340a3805b0d123d6c261851902723d4a0a3c4d101de410410681d501ee007c030817b0872096c0568001017a051c2fc87d70bda021c1a981b317662ebc3138bb6828f1fac0d1847702a103ee9d28ae90ede03ecb0080c99f463d840838146803f075404d902901de037482080af03f209dc0db8a13002a07a412183730466007c07e816704d203e406485b70b5e05d40be817f0b0a41dc347420d80ae074c01e819103f2404c040c2430101082e26a8a871ea1051e000843f15f902f68208f5d028e4e9c05493a31f3e000421f8107041602f45cb420b874a3caa0a3d3a7007a40a40c98146822b04540cac19500f9060613f93730301082602b811501f9080e24e81f483ff10240fbd2b904f209ca0f6c39f01ed05be1c7820d00d5056605c8276825f0d8c0588057007e0454057807d06ca05341c7816f025e0562098c131037d079607f80b106ed07760838ea88107020c0ee410583ca011c08241e581be036c5a38709003604160a68105162107761cb80f683ab0d7c1ae817a832701040c981910101074e02b813681eb090c07a413d80ae00fc057813700ff0204370800280d701ac09e400380fe000a040c081000501f603e8002822f045c001410d821a000a08ac1150005065613180028327099c00141918946000a088c111000500f601e8002807f00fc00140418082000a02bc0570005063e09f81e483170a1c92c416f86ba05ba0c4c6af04e1060e0a582ac81f717b407d411b8e0a046a081c06d020505e614a8000801b02fc0064127824e095a061c5712b0102a606180a8828b0a04000411f800e047a03fc05700fd020602b808080fb015c03e414180c6126a09dc39502e504c633781bf0342018c339849b044a074a095c04701ea08741a8814c824f05f40af41258aa6156c0ea80b2821704a40ee40e7896a47048ec40dd80c64d740734001824a00047ef810b000e063c0b5812b02f2146c0a28127031608a4098819101ba02aa098d3a703fd04960578017032a000c0858007031e000406e819100da40a49d3817904fe06ec105410b8002228c44a81890ae2042c0a093dd0f6e000c0b58194821706242b881f7032204ec0c7818b000a05e40a4851900023f7c11481a103da05ac0018125006e506c0c994410216060c098820a83ef04ec0fb41ff874a082a09dc001031204ec0c88fdf274e4e8c10594af02f104ee09d80dd000504ee00088a3032a05aca4f81ed0281037690980eb028205ac0d04001915a20340c5822904060644000825f031215c4104818f168a001410281790a5a052493f820b09ca03740018037012e07fc023828b027507fe114818b115a080c0c8825f031208240c78001168a0814296820b0ae200140bc927f09ca03740b185190472008c03195a504a607fa11cc229031622b4101819104be0624104818f00022d14102852d041615c4002817924fe139406e8003015e04dc0fc816b2b020504679823881bb058c02b9387022200fc0fc80b901b90826101819100022034104425f8002080c0c8880d000e063c104d283025b5064001400184060644406818b045200040c48007031e4a0c055c12d000500060c98203032222b440680ab031e4a0c0a7800327da06540f6816b028211ec27184f3097a000492f8625012d02ae0c985190ae20b74105818b04520014098816302f2060c0a4882f09860814231858b0f1e26f405587bc840722b4101819304124e9c10542098412062499d81f68413001c036818f274e05e42bf855f0415080e4408089013a04ec14482030312001c146806d031e08140bc84430eaa2b72101c6af0a7e02740448203168a063c02193a304be05e445e81408407134429f962883ef41040c74155842609da096c4a303ed02d62bf9283016a20440b58929040602ba07cc0ef026e09dc0fc824306e60d7c07c80c9045d02f6118820915f5003601180bd049d0016006800502a9004e009800c802b00140068015025909e600a86d8835700540d540c3818600320afc15f0019039e00280e7001909de002858f001904c6098800c818300540604273a8760032138c01505a505d600a817484db005427b41ff800a07fa0dac1b5001905fe00a817e82fb00540be418d802a0632135c3370019098600a883c823f001408f40a9802a02a2099c0050265016600a805884bf0f74006425b800a51fa11cc0050472003212bc01509dd0956398800c80f3001403c4253ac620032128c6290019093e328800c84970014240411d802a04720c0c0050301020e0028082849300141984247800a26a2018c0050061090e002905e8483001442d423d800a2d9211dc01507dd08de00a83e4846b) (ReplayFast.packedGroup 6 0x5e00681810346004c13f87952052027c0448017020614cc1db8137235e0f02009c00d2082004c00cc001028a0a1475a40138f2a003482080130032089c094802300c202cc0c081870b4e05ea00cc795001a4104009800704fe06043b08019026e02bc0fc8273004a00cc320823b09a214a40e884e103b6101a019c00d04fe060400c813703f2406c02380f4804b100c0e584d12bca190401940198f2a00348208013030209fc01285b5277d004e13f876f1392068c83290790032086495c8158801b004c09c8795046208d40069041004200d4311934900a601641f3825100e21c6438d8db91bc60524154407188ba4104118804303be02e410781cd003a037c1e780470e122d1a02cd041046a055c03c89e1072e00140a1810480a741041fc814c806b1e541188235004200d41fc81c9048202cc268805304b500d63ca8231046a00840218035039a0e5c07980af041e0674011837707f60f9c09a807a806b001c06f810b206a43bc268804f0c720612010c23103ae074412481c3015d004e009800d000e1e54038821f001a001c3ca80710026000401084cf0bf200d423c8b5b06162eda01ac7950042001c03884790f661e645dc40218f2a001c03885f3177a2efc3ce8ba68037007c0a64013801a0004003813900861e5400d87190fa20e740108013268a05940ea830080270d741af80130edd008637d864504c1006e3ca800d000e04e400d80e920fe0fc408b802103a6191405380590cde0632010c00d0f2a04e400d80e920fe0fc408b80db0c8a013c0538685000e1d2400080590c0e18c446b88df112a205c8918e9b1d924f7428d8ec70262033c766401b8f2a001c03b867e801b04e43ca800d0042036c01a8125003641fc0d1876d0df619fa00dc0350f2a049400d80db0002087c04084cf08f217e4056830b0f662d6a040c4c9177a1abc076401b81b61e5400d403581b61e542c680710037020400d4021801a1e5401080350b1a15f41238bac810341fc26840358056091c0914021801a04e406c805d0102026401a80bd00420004222832880433aa417d8f0f254a008404940bd80021a3405684451eb902b63ca8bb70f3204945dc40358272003404c80d9010200040cf879502760ad400d821f0ade470c01a80f72ba6034406f80ad0dfa1abc9a2813f015e0b44071816b03ba578c4098ac708f21a2c5658f5e806b470c15a805d06be0d741cf81ab081600d405680af0aaa0552056c023002e097201ac71904da0004021844d01ae032c26b81f1006a062435780dd015a19da04cc795080a100405e81ad0fa2037c0e1835f206a05b40aa8098817b1e5406c80bd08021014040819f0d2219fc322811b0346037c84980f707361b8c00e40bd880210140cf80430e3604ec39a815f0ed202c43c487050e060ddc00e80df07361b8a040c795024a1e540a38057015e074c0cf8043010202f40a5811f2bc9052e01f814b003a04540f740bd8a6258042aa866f030902060a3803f017a14c40409600828f010c38c80aa8103015c0fc81d30992020205ec057015e1e540a38555017a06340c2414b8d921b4c3b441478322133206cc0d90f2a1634348801b0df606b48e187d1080a0fc41b080df0386093c1ec84ea81b31e540384077a6aa1984059401b80362ee45db879b1759006e00d8bef0f6a2f7200dc79d0f522f6a006c1390f2a06f4118817701b2035411a83fb07320e5c0a3801b001a1e542c6807d0002093403b82450b063d02006c00d1ae9036e15c801e80371e5409c81bd01aa05dc1fd80d907320e5c0a383c7033608c411a8091274e070c06f807d000209341228151168e036c384801b029505463ca8139037a066c06a817707f603641cc8397028e0f1c9d3807d000209341228231046a070c04880470297052c03b80210b023a8a0a5c0af0aaa055400e4147824a03641cb8399047a163434a854082871dfc74d814b1d8104e60a1813916dd050e3ca812780e2049609381250f12134411b86750ac202ca09dc127024a579209cc1390afa2d9a09cc13916d213245b141398f321e7c3d38b6d16d64ecc5b041178252170c113410387fa05da07dc04f09a103c611985da81cb03c407b40e38bf2000404380ef03d903861cc80d881bb133c2fc830081b308c40b940d5846204ea025c03f009501f601f807c81a704440f1409b8c46007a001c03f0222000a013c0270425022e04e801e8087010c02b803f036d010e0458cef01aa0d6c1b48339067e010c02380e10b5203da021ccef06b60da419c833f013603dc0708017008602bc0b58db701d637ca04dc08b2082058c003835b06ce01ac1148db71c5e381c71085710dce09145a9858b1c7d022e677833901364104ae680df008e00fc080808a813733bc1ad836906720cfc04d40bd8c7e061204dc0df01c603dc01f408b845236dc03a8e0680b708c423481de8097044403e403384860862014c041022e065200fc0bd000200cc00f93a70051007e00f80dd13321e5410680330d46134405e93a7020e00042b7860f00963e6c3f8822a809718ec39093a31e5100ce00f820d01ba410405e803313323d644028f5a8067007c3519041017a09a426893a1274a040c7b080010d1a3c3c09f856f0a36082a00fc043274e4104106809b003e00cc000813700c2008c059902901de02f401486b915d2)))) (q (q (ReplayFast.packedGroup 6 0x12e4002401d8066002c35c8001274e0072029c001060a0c245ab404d963a000200ec181003a2c72023c03300161ae4013812d03221c74a854033801a0d440f993a7076e00140d78033032607740238b8b15fe03cc0f690711775011e0068005035e4e9c019819303ba00041a881f3076e002c21e86b9008e03cc0f680f704ca0124838804b969a0c2c5c7404980022d641858be4808f003457c808720e217e4584404580ae02bc1b98ddd04ee50dc4cc802c8067064c0028029a5062044494803701d605ac9f780ae80170034002824b274e3b3c0068205000a00440058f7f052e00a40838245016900a60088027808602aa008c00d1c81002e01480050496002c1a8843d008a0044014800b000a092c02181af004e00cc320851f035100ce15a8351008e010c95c8917203603e2013c2b506a2011c021843d042600ca008c029000a092c00582b506a2011c021843d0022009c022816d006708ec01992b901f1011615a8044802300a4002824b00160ad41a8843d002201162da81fe802300140058029206a43bc0c281af0b1a0042019c2b506a21044203823b03ed00a60058005049606bc21e805d02ba50dc2c6841102da0614008c63709a1002e006800504964e9c005805d286e3ecc0c084e50bd2003a005c0050496002c00693a7001e3eb49098192801f0034767400b84060034002824b274e003c0fd803919e63b3c1a880470015003e0f58043092204f4006800504960d4402393a719e63b3c005c00b102a00341028fb7016e3ee2005c1af006e1802004c05701e209da002c00b001e0024014800d1c82001c7d980051e5e05240198895114600d402b8003015e00e40084035801a001c7d985711c8200147978149006e4f7459084a71f5a13940d081cf01be2bd48e18511165100ce40688ad22c6139489880570222012c05780df01720802014c00d00160024720800f008604fc0b180052aba3e8c019880d2612578c7bf8057009600a405780b9033100ce0068f2f1f4655740dd401182d617bc7d64009801610f4004801100ae02bc0e381630096015c0fc81d30486001c001803904d6012c05c803f00ae02bc2c58b4500861a9c0b0819900520e7406088cb121e1fca008c00b0012162c21e80d28013002c2c5800f011e000421e803302420024008823f06160c142c581e302262d140008043000e1ae4b0994ef06022da48908253046600748cd85ed025500962b88fae8023162c0f18101006e2d1403981812369002621e800b001e2d142c5803302d600940008007027e058c8988285101a3f7c01a80091e563e7c49183bf011900260058007168a10f42c58025001e00cc0b5813f02c600041428035006e146400481c51e4100260058007168a10f42c58025001e00cc0b5813f02c600041429131101a00d440988b3102224a401b90b10012004402288b91f410116005800f168a04fc8988811125200040b18285011e1a9c0a68b69061629a201ac0011f5e3ca40648f9c8067009401b8001011e04640f080af050a050c08080491236025a012c1290d2d003e0059041001a002c0038ecf1d922d142c580fb001e018c1138e9b0ae200946798ecc804b06840b581bf058e146400084c30c1200944b09270804b130c45d88e10a960c3427685bd0281003e006800b1d9e162c5a280fb1d8e003c0068db9000a3a6c0038ec91d9e15c49ee80c3112e05ac55b81190abe3b02007c00d00163b1c767858b000e3b2428c8db9087a015c0e981110096003c057826b03c608b4100857109e622ec09f81631a7e2adc1a18ec0801f015c2fa80ae8017003c1db800b00263aa2005c00d00320004007843d050a3d845378815101a237447387f9112a228c00580251eb24f740428f5a804b00347b081f503f616f467985cd1ebe00947ae92e70e9200cc7ad8571098658b4163825480671ae4021858509ea085a012c00d1ec21234063400b80020a1400c8a6f102220543fc88451be237d401b800f076e00947a08245237e01d4051800b070607f47868865009a105420b8658804b00340008285003229bc4088929102a23747b08037001e12742468f591eba0144879806f047e0c2c17f8101008e0d447ff818f0b421a6200cc0431bee02aa007c001001a003c012856f1ea63d847af85851eb6146401980191eba1d6ca3688db11664e8c40485388033003401980251ec216147ad800f1ebe0064359809d099e3d04419885311324f7424e8f58806700340128f610b0a3d6c0078f5f00320284754400f801a00942b780191ea63d842c286a71eb614640198ea9001e0a940528f5d101a185c0338cf31eb100ce00680251ec216147ad851900321a9c2b784cf0152007c0458f41048a33cc7ac8051034a1dd49d186c30faa17945a7402592fe008e0068f60803310f47a9812d0032023c02b81f9015e074c0a6802304ee090c1198057007e01f410a85db018a23641e14023887a3d4c0968019011e054c02b80af02d607e402180451eba37dc0648f0f03ca03fc02b80b1007e176c09781151e9a07c200cc01f008636c405540138112007a006c00d002600040c0801905060222009c013001a09fc01194350301008e00685b50301005e11894d680271e540068181024e09fc00b80130d5e506c2da86c12022008c33f4017802e006400640238122035407081710bf9) (ReplayFast.packedGroup 5 0x1600980b1002a002c311801f000a266413580211d5236e47638ec90b16016c2b884f30091008600980151332002c0009123101a225477780051eb24f747ad401580262664014800b0c46007c002800b1d92201476340138d7202ec0098015000a033200ac0050002002c891880d002a3eac38b8fa6802b00a4000800b2246203444a93dd1f623d6c34482230b162f5a002c0010016188c00a8cf3003e0084754829f1ebe001401140218016188c00f849d000e584c679801500c6002c0068023044e068401b800f026600cc0b58609098620340a48108802b06bc24e8065002a1634266400580161824344849d03f617340fa86b9224601541be88150b421d244308021004a08fc163819703b2014421d842d000a1fba00ac6b929e1004e04d800b8016004c00a81af009602241db80a900c20a340368177009a00ca030c09d011200049cf8835107222544949089048a086c9ee8f78809b0e94026404b801e005408381af051a506c764826b1d8e49742798eb500962c0c2468082802b00547548b45001d005600a86af283613447ac858b008d001600290908087010c03f405b8086016a02fc043027900360068fb280bb010c08e4059808608ba029c00d04090146021942c809f00140e0404d800a2e5a025c005175501260028d58808f00347d64037801a3ee2019c00d1e5d009600283108043001418a4017801a3dfa00ac00d2492014404483b7013a1acc5a28ae902f23d6c7a080c323a6079c0b5889701664e8c42882c710d209d2009c00b00260034002801500020c9c7ac8f61093a33cc9968f5f01423d6a00ac00d168a506c7d64013801a001400584870026001c5a28e411f6609ac2b880c309e605ac5e68bab004202bc107805f002d004e909800d000a00040288037011e002c14291bf14de20344088895125243cc037823f02023d847a0848d0b6a474c7a98f5b02a616140da81690faa01a434c400b801a3edc027800b1eba001c2c594e91f5e009424e8fa904d64e2a005c005064e007c7654005887a002c00a8005002500be017810f0e1a081a00ec03f021a0822009c6b9004e04b40b04005800a0054000843f00263b04075921302d606847cd4015801a011c1db800b0d7200cc00e8765009a012c13780490e4a0052026c04700161ae40198053009a000400281af087a0d341ff8737036206e41a980e5010d0056a0d800b051a09ac35c843d04224d1400280010602010c0d7872902ca17b4077864901ee039c04381b903661cdc1a980d70029012e025800080670034002804700660edc00580b900d61ca41a6839b00b209bcad54059808e00cc05c806b0736)) (q (ReplayFast.packedGroup 3 0x4c0058dbf000e000401f4017801a007a008c00d00363b2c28c80111d8e11ec25e94bf0bdd00460008db90072017a007d06b009d0036000812c8007002c00080130006003c01e8011000f064402140038002000c0c980168007006c010805300760a5c04b8813158e000c011857f009d000e00d800100a60a5c01d8021012e20344518007001a17bc0018039008d0086002814f0292008c1138032803705ac0094015800a07e2009c005015d002e00081d2800b015c000c0010016004c14f80050c46005426a876f00362db200ac0010016004c891880d112a001400a802302c600d200ac0290027002c311801f001e) (q (ReplayFast.packedGroup 2 0x40078005007e176c162800f003600140008011002a004c01f85db017e007407e807d259200ba003c017001a00440008471000e006200dc0ff001d004e015800e8023003c0028226801f000c00980010322584c042802d004d001e003801b0afe003c04a40078002001c0c880850005001e00b80110002) (ReplayFast.packedGroup 1 0x150036003c0058001001a00440018005008202fc08a805900ba1b243698719001201143b886a700621faa002c007027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32135 : (runProg 6 (evenMask 217) (s32135,get4 s32135 0) p32135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h46 h72 h74 h85 h98 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z4280,Z906,Z906⟩,⟨Z1544,Z5022,Z1544,Z1544⟩,⟨(R u116 Z2697 116),Z6344,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3598,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1096 21),Z4544,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5153 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2857 u103 103),(R (R Z6843 u34 34) u98 98),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨Z1208,(R (R Z4742 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 Z2224 44),Z5476,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2976 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,Z4056,Z747,Z747⟩,⟨(R u27 Z1399 27),(R (R Z4823 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2451 46),Z5813,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3245,Z7536,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3388,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z4336,Z935,Z935⟩,⟨(R u27 Z1566 27),Z5069,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2748 u85 85),(R (R Z6494 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z300,Z3663,Z300,Z300⟩,⟨Z1112,Z4600,Z1112,Z1112⟩,⟨(R u116 Z1854 116),Z5181,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2890 116),Z6930,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z630,Z3884,Z630,Z630⟩,⟨Z1238,(R (R Z4761 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z5538,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R (R Z7343 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4126,Z770,Z770⟩,⟨Z1446,(R (R Z4846 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2541,(R (R Z5990 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3270,(R (R Z7695 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z4408,Z992,Z992⟩,⟨Z1621,Z5091,Z1621,Z1621⟩,⟨Z2790,(R (R Z6568 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3755,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1145 u85 85),Z4660,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1971 37),Z5308,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R (R Z6982 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z673,(R (R Z3995 u8 8) u72 72),Z673,Z673⟩,⟨Z1307,(R (R Z4780 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2388,Z5660,Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4168,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1505,(R (R Z4868 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2613,Z6090,Z2613,Z2613⟩,⟨Z3288,Z7846,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1028 116),Z4504,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1647,Z5115,Z1647,Z1647⟩,⟨Z2824,(R (R Z6738 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z509 74),Z3820,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1182,Z4714,Z1182,Z1182⟩,⟨(R u121 Z2109 121),Z5372,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2943 121),Z7057,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4023 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1381 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,Z5750,Z2424,Z2424⟩,⟨Z3193,(R (R Z7452 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R Z828 u72 72),Z4224,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1521,(R (R Z4892 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u116 Z2681 116),(R (R Z6255 u34 34) u98 98),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z4298,Z914,Z914⟩,⟨Z1548,Z5032,Z1548,Z1548⟩,⟨(R u37 Z2703 37),(R (R Z6363 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3613,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1100 21),Z4552,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1786 u36 36),Z5162,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2863,Z6851,Z2863,Z2863⟩⟩,⟨⟨(R u44 Z585 44),Z3864,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1216,(R (R Z4748 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u44 Z2230 44),Z5485,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2980 121),Z7293,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z754,(R Z4084 u36 36),Z754,Z754⟩,⟨(R u27 Z1403 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,Z5820,Z2471,Z2471⟩,⟨Z3257,Z7638,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4356,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),Z5076,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2766,(R (R Z6534 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3670,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1133,Z4616,Z1133,Z1133⟩,⟨(R u37 Z1882 37),Z5185,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2894,(R (R Z6936 u34 34) u98 98),Z2894,Z2894⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3974 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1250 u72 72),(R (R Z4765 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2325 u110 110),Z5568,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u116 Z3096 116),(R (R Z7357 u34 34) u98 98),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,⟨Z1476,(R (R Z4850 u8 8) u72 72),Z1476,Z1476⟩,⟨(R (R Z2565 u34 34) u52 52),Z6010,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3274,(R (R Z7738 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3509,Z88,Z88⟩,⟨(R Z1011 u52 52),Z4428,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1628,Z5096,Z1628,Z1628⟩,⟨(R Z2800 u102 102),Z6688,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u74 Z491 74),Z3776,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u21 Z1151 21),Z4668,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 Z2054 104),Z5329,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2930 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4002 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1331 u10 10),(R (R Z4784 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2403,(R Z5670 u36 36),Z2403,Z2403⟩,⟨Z3158,Z7423,Z3158,Z3158⟩⟩,⟨⟨Z806,Z4180,Z806,Z806⟩,⟨Z1509,(R (R Z4874 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u116 Z2626 116),Z6122,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3294⟩⟩,⟨⟨⟨Z139,Z3566,Z139,Z139⟩,⟨Z1032,(R Z4514 u36 36),Z1032,Z1032⟩,⟨Z1651,(R Z5128 u36 36),Z1651,Z1651⟩,⟨Z2831,(R (R Z6769 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1194,Z4722,Z1194,Z1194⟩,⟨(R u46 (R u44 Z2129 44) 46),Z5388,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4032 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1385 91),(R (R Z4809 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u103 103),(R Z5757 u36 36),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3205 u110 110),Z7481,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4242,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1529,(R (R Z4900 u8 8) u72 72),Z1529,Z1529⟩,⟨(R u116 Z2685 116),Z6276,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z4312,Z924,Z924⟩,⟨Z1552,Z5039,Z1552,Z1552⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6453 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3619,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),(R Z4568 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1799,Z5169,Z1799,Z1799⟩,⟨(R Z2881 u52 52),(R (R Z6891 u34 34) u98 98),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u74 Z602 74),Z3874,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1225 u8 8),(R (R Z4753 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2239 44),Z5509,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7304,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z759,Z4094,Z759,Z759⟩,⟨(R u91 Z1423 91),(R (R Z4835 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2497 57),Z5866,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3262,(R (R Z7649 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3449,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4368,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z5082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2777 u38 38),(R (R Z6551 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3745,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1137,Z4628,Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z5190,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2898 116),Z6947,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z648,(R (R Z3980 u8 8) u72 72),Z648,Z648⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4769 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2345 46),Z5584,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z3112 57),Z7367,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,⟨Z1496,(R (R Z4854 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2574,Z6044,Z2574,Z2574⟩,⟨Z3278,(R (R Z7761 u34 34) u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z4452,Z1016,Z1016⟩,⟨Z1635,Z5100,Z1635,Z1635⟩,⟨(R Z2805 u102 102),Z6707,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u74 Z498 74),Z3786,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1158,Z4684,Z1158,Z1158⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5340,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2934 121),Z7006,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z687 46),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u74 Z1350 74),(R (R Z4788 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2409,Z5700,Z2409,Z2409⟩,⟨(R u46 Z3172 46),Z7432,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z813,Z4190,Z813,Z813⟩,⟨Z1513,(R (R Z4880 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2639,(R (R Z6131 u34 34) u98 98),Z2639,Z2639⟩,Z3299⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3574,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1036,Z4524,Z1036,Z1036⟩,⟨Z1655,Z5134,Z1655,Z1655⟩,⟨Z2837,Z6777,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z4730,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2172 44),Z5432,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2951 57),(R (R Z7108 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z727,(R (R Z4038 u8 8) u72 72),Z727,Z727⟩,⟨(R u91 Z1390 91),(R (R Z4813 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z5785 u36 36),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨(R Z3209 u110 110),Z7509,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z878 u85 85),Z4250,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z4957,Z1535,Z1535⟩,⟨(R u116 Z2689 116),(R (R Z6309 u34 34) u98 98),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z4322,Z931,Z931⟩,⟨(R u27 Z1559 27),Z5056,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),Z6482,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3645,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1108,(R Z4584 u36 36),Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5175,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2886 116),Z6921,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z616 u108 108),Z3880,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1229,(R (R Z4757 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5521,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7332,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,⟨(R u91 Z1427 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),Z5872,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,Z7679,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z4392,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2783,(R (R Z6560 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z424 1),Z3750,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨(R u101 Z1903 101),Z5233,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u116 (R u104 Z2902 104) 116),Z6971,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨Z668,(R (R Z3988 u8 8) u72 72),Z668,Z668⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z5605,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3137 121),Z7395,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z789,Z4160,Z789,Z789⟩,⟨Z1501,(R (R Z4858 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2585,(R (R Z6064 u34 34) u98 98),Z2585,Z2585⟩,⟨Z3282,(R (R Z7768 u34 34) u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1022 116),Z4468,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1642,Z5109,Z1642,Z1642⟩,⟨Z2813,(R (R Z6721 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u74 Z504 74),Z3811,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1167,Z4700,Z1167,Z1167⟩,⟨(R u121 Z2096 121),Z5354,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),Z7034,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z700,(R (R Z4018 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1377 27),(R (R Z4796 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,Z5725,Z2415,Z2415⟩,⟨(R u46 Z3177 46),(R (R Z7444 u34 34) u98 98),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z822,Z4210,Z822,Z822⟩,⟨Z1517,(R (R Z4886 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u116 Z2676 116),Z6166,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3303⟩⟩,⟨⟨⟨Z176,Z3579,Z176,Z176⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4536,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1659,Z5146,Z1659,Z1659⟩,⟨Z2850,(R (R Z6829 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1202,(R (R Z4738 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2219 u108 108),Z5452,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7118 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,(R (R Z4044 u8 8) u72 72),Z733,Z733⟩,⟨Z1394,(R (R Z4818 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 Z2442 44),Z5808,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3233,(R (R Z7526 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z898,Z4260,Z898,Z898⟩,⟨Z1540,Z4988,Z1540,Z1540⟩,⟨(R u116 Z2693 116),Z6316,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z4284,Z909,Z909⟩,⟨Z1545,Z5026,Z1545,Z1545⟩,⟨(R u116 Z2698 116),Z6354,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z191,Z3599,Z191,Z191⟩,⟨(R u21 Z1097 21),Z4546,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5155 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z6845 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z570,Z3860,Z570,Z570⟩,⟨Z1210,(R (R Z4743 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2226 44),Z5478,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2977 121),(R (R Z7136 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,⟨(R u27 Z1400 27),(R (R Z4824 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2454 44),Z5814,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3246,Z7558,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4344,Z936,Z936⟩,⟨(R u27 Z1570 27),Z5072,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,(R (R Z6496 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3665,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1114,Z4608,Z1114,Z1114⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5182,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6932,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R Z639 u5 5),Z3886,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1242,(R (R Z4762 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u101 Z2317 101),Z5540,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3074 u52 52),Z7344,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,⟨Z1447,(R (R Z4847 u8 8) u72 72),Z1447,Z1447⟩,⟨(R (R Z2562 u34 34) u52 52),(R (R Z5991 u34 34) u98 98),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3271,(R (R Z7696 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3493,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z995,Z4412,Z995,Z995⟩,⟨Z1622,(R Z5092 u36 36),Z1622,Z1622⟩,⟨Z2792,Z6594,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),Z4662,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1972 37),Z5312,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2916 57),Z6989,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z674,(R (R Z3996 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1328 u10 10),(R (R Z4781 u8 8) u72 72),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2389,Z5661,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7406,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4174,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1506,(R (R Z4869 u8 8) u72 72),Z1506,Z1506⟩,⟨(R Z2616 u52 52),Z6094,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3291,Z7847,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z4506,Z1029,Z1029⟩,⟨Z1648,Z5116,Z1648,Z1648⟩,⟨Z2828,Z6739,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z510 74),Z3822,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1183,Z4716,Z1183,Z1183⟩,⟨Z2112,Z5385,Z2112,Z2112⟩,⟨(R u121 Z2944 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4024 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1382 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z5751,Z2427,Z2427⟩,⟨Z3195,Z7456,Z3195,Z3195⟩⟩,⟨⟨(R Z829 u72 72),Z4226,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1524,(R (R Z4896 u8 8) u72 72),Z1524,Z1524⟩,⟨(R u116 Z2682 116),(R (R Z6256 u34 34) u98 98),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,Z4300,Z918,Z918⟩,⟨Z1549,Z5033,Z1549,Z1549⟩,⟨(R u37 Z2706 37),(R (R Z6364 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3614,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1101 21),(R Z4556 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1787 u36 36),Z5163,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2868,Z6876,Z2868,Z2868⟩⟩,⟨⟨(R u74 Z592 74),Z3866,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1219,(R (R Z4749 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u44 Z2233 44),Z5490,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),Z7295,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,Z4088,Z755,Z755⟩,⟨(R u27 Z1404 27),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2481 104),Z5834,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3258,Z7640,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),Z4360,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),(R Z5078 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2768,(R (R Z6536 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z326 u5 5),Z3729,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1134,Z4620,Z1134,Z1134⟩,⟨(R u37 Z1883 37),Z5187,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u104 Z2895 104),Z6943,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3975 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1251 u72 72),(R (R Z4766 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 Z2332 46),Z5578,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R Z3101 u108 108),(R (R Z7359 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,⟨Z1483,(R (R Z4851 u8 8) u72 72),Z1483,Z1483⟩,⟨(R (R Z2567 u34 34) u52 52),Z6022,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3275,(R (R Z7739 u34 34) u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1013 u52 52),Z4436,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1629,Z5097,Z1629,Z1629⟩,⟨(R Z2802 u102 102),Z6702,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u74 Z492 74),Z3780,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u21 Z1152 21),Z4670,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5331,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2931 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4004 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1344,(R (R Z4785 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2404,Z5676,Z2404,Z2404⟩,⟨Z3160,(R (R Z7424 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z807,Z4182,Z807,Z807⟩,⟨Z1510,(R (R Z4875 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u116 Z2627 116),Z6126,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3296⟩⟩,⟨⟨⟨Z141,Z3568,Z141,Z141⟩,⟨(R u116 Z1033 116),(R Z4516 u36 36),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1652,Z5129,Z1652,Z1652⟩,⟨Z2833,Z6770,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z522 27),Z3826,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1195 u85 85),Z4724,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5389,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2948 57),(R (R Z7085 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R (R Z4034 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1387 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2433 u103 103),(R Z5759 u36 36),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3206,Z7486,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z859 65),Z4244,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,(R (R Z4901 u8 8) u72 72),Z1531,Z1531⟩,⟨(R u116 Z2686 116),Z6286,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z927,Z4314,Z927,Z927⟩,⟨Z1553,Z5041,Z1553,Z1553⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6454 u34 34) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3620,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),(R Z4572 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1811,Z5170,Z1811,Z1811⟩,⟨(R (R Z2882 u40 40) u52 52),Z6917,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z603 74),Z3875,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1226 u8 8),(R (R Z4754 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2242 44),Z5510,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7306,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,⟨(R u91 Z1424 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),Z5869,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R (R Z7650 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3465,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4376,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),Z5083,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),(R (R Z6552 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3746,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,Z4634,Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z5191,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2899 104),Z6948,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z660,(R (R Z3982 u8 8) u72 72),Z660,Z660⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4770 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2348 46),Z5586,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u57 Z3118 57),Z7368,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z783,Z4154,Z783,Z783⟩,⟨(R Z1498 u85 85),(R (R Z4855 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2578 116),Z6054,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3279,(R (R Z7762 u34 34) u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z4456,Z1018,Z1018⟩,⟨Z1636,Z5101,Z1636,Z1636⟩,⟨Z2806,Z6708,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z499 74),Z3787,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1160 21),Z4688,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5341,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2935 121),Z7007,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z691 46),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u74 Z1352 74),(R (R Z4792 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2411,Z5703,Z2411,Z2411⟩,⟨Z3173,(R (R Z7434 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z815,Z4198,Z815,Z815⟩,⟨Z1514,(R (R Z4881 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2646,(R (R Z6132 u34 34) u98 98),Z2646,Z2646⟩,Z3300⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3575,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),Z4526,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1656,Z5135,Z1656,Z1656⟩,⟨Z2839,(R (R Z6783 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),Z3832,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,Z4732,Z1199,Z1199⟩,⟨(R u44 Z2175 44),Z5441,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),Z7109,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z728,(R (R Z4039 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1391 91),(R (R Z4814 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2438 46),Z5789,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3210 u110 110),(R (R Z7512 u34 34) u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z883,Z4254,Z883,Z883⟩,⟨Z1537,Z4958,Z1537,Z1537⟩,⟨(R u116 Z2690 116),(R (R Z6310 u34 34) u98 98),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4324,Z932,Z932⟩,⟨(R u27 Z1560 27),Z5065,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),Z6484,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3647,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1109,(R Z4588 u36 36),Z1109,Z1109⟩,⟨(R Z1817 u103 103),Z5176,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2887,(R (R Z6922 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨Z1231,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1231,Z1231⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5529,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7333 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,⟨(R u91 Z1428 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z5966,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R (R Z7688 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4404,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),Z5088,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2784,(R (R Z6562 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R Z429 u10 10),Z3752,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1142 u85 85),Z4644,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5281,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u116 Z2903 116),(R (R Z6972 u34 34) u98 98),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z669,(R (R Z3990 u8 8) u72 72),Z669,Z669⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4775 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z5606,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u121 Z3138 121),Z7397,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,⟨Z1502,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1502,Z1502⟩,⟨(R Z2592 u98 98),Z6066,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,Z7788,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1025 116),Z4472,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1643,Z5111,Z1643,Z1643⟩,⟨Z2815,Z6722,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z506 74),Z3814,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1173,Z4704,Z1173,Z1173⟩,⟨(R u121 Z2100 121),Z5361,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),Z7036,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4019 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1378 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z5746,Z2418,Z2418⟩,⟨(R u46 Z3178 46),(R (R Z7448 u34 34) u98 98),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4214 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1518,(R (R Z4887 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u116 Z2677 116),Z6248,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3304⟩⟩,⟨⟨⟨Z187,Z3589,Z187,Z187⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4538,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5148 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2853 u103 103),Z6830,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1203,(R (R Z4739 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2220 u108 108),Z5462,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z734,(R (R Z4046 u8 8) u72 72),Z734,Z734⟩,⟨(R u27 Z1395 27),(R (R Z4819 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,Z5809,Z2445,Z2445⟩,⟨Z3234,(R (R Z7528 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z901,Z4264,Z901,Z901⟩,⟨Z1541,Z5005,Z1541,Z1541⟩,⟨(R u116 Z2694 116),Z6332,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z4288,Z910,Z910⟩,⟨Z1546,Z5028,Z1546,Z1546⟩,⟨(R u116 Z2699 116),(R (R Z6361 u34 34) u98 98),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3602,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1098 21),Z4548,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5159,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2859,(R (R Z6846 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u44 Z574 44),Z3861,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1212,(R (R Z4744 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2227 44),Z5479,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2978 121),Z7164,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z752,Z4072,Z752,Z752⟩,⟨(R u27 Z1401 27),(R (R Z4825 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),Z5815,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3247,Z7565,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3403,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4348,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),Z5073,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2762,Z6526,Z2762,Z2762⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3666,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1115,Z4612,Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z5183,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2892 116),Z6934,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z640 u5 5),Z3888,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1245,(R (R Z4763 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z2320 101),(R Z5547 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 Z3089 116),Z7351,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z772,Z4130,Z772,Z772⟩,⟨(R u21 Z1455 21),(R (R Z4848 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2563 u52 52),(R (R Z5992 u34 34) u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3272,Z7703,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z4416,Z1001,Z1001⟩,⟨Z1626,Z5093,Z1626,Z1626⟩,⟨Z2794,Z6596,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z486 74),Z3757,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1147,Z4664,Z1147,Z1147⟩,⟨(R u37 Z1973 37),Z5318,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),Z6990,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z3998 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1329,(R (R Z4782 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2392,Z5662,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7408,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4176,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1507,(R (R Z4871 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2618 u52 52),Z6098,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3292,Z7852,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1030 116),Z4508,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1649,Z5125,Z1649,Z1649⟩,⟨Z2829,Z6743,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z511 74),Z3823,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1184,Z4719,Z1184,Z1184⟩,⟨Z2117,Z5386,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z7070,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z711,(R (R Z4028 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1383 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2429 u103 103),Z5752,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3199,Z7458,Z3199,Z3199⟩⟩,⟨⟨Z830,Z4238,Z830,Z830⟩,⟨Z1527,(R (R Z4898 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u116 Z2683 116),Z6258,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z920,Z4304,Z920,Z920⟩,⟨Z1550,Z5035,Z1550,Z1550⟩,⟨(R u37 Z2708 37),Z6390,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1102 21),(R Z4560 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1788 u36 36),Z5165,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2874,Z6881,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z593 74),Z3868,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1223,(R (R Z4751 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u44 Z2235 44),Z5491,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),Z7296,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z757,Z4090,Z757,Z757⟩,⟨(R u91 Z1421 91),(R (R Z4833 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2484 u108 108) u110 110),Z5837,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3259,(R (R Z7643 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4362,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z5079,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2771,(R (R Z6549 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z343,Z3742,Z343,Z343⟩,⟨Z1135,Z4622,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z5188,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2896 116),Z6944,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z645,(R (R Z3976 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1252 u72 72),(R (R Z4767 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 Z2341 46),Z5579,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3105,(R (R Z7360 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z776,Z4142,Z776,Z776⟩,⟨(R Z1494 u85 85),(R (R Z4852 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u116 Z2568 116),Z6038,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3276,(R (R Z7740 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3515,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u52 52),Z4440,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1631,Z5098,Z1631,Z1631⟩,⟨(R Z2803 u102 102),Z6704,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u74 Z496 74),Z3783,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1155,Z4672,Z1155,Z1155⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5337,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2932 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,(R (R Z4006 u8 8) u72 72),Z685,Z685⟩,⟨(R u74 Z1345 74),(R (R Z4786 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2406,Z5677,Z2406,Z2406⟩,⟨(R u46 Z3166 46),Z7429,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z809,Z4184,Z809,Z809⟩,⟨Z1511,(R (R Z4876 u8 8) u72 72),Z1511,Z1511⟩,⟨(R u116 Z2630 116),(R (R Z6129 u34 34) u98 98),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3297⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3570,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1034 116),Z4520,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1653,Z5131,Z1653,Z1653⟩,⟨Z2834,Z6774,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1196 u85 85),Z4726,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z5413,Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7094,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z725,(R (R Z4035 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1388 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2434 u103 103),(R Z5772 u36 36),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3207 u110 110),Z7501,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z866 65),Z4246,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,(R (R Z4902 u8 8) u72 72),Z1533,Z1533⟩,⟨(R u116 Z2687 116),Z6288,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4316,Z929,Z929⟩,⟨(R u27 Z1554 27),Z5053,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6455 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3642,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1106,(R Z4576 u36 36),Z1106,Z1106⟩,⟨(R Z1812 u103 103),Z5171,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6918,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u74 Z605 74),Z3876,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1227 u8 8),(R (R Z4755 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5518,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7308,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z761,Z4100,Z761,Z761⟩,⟨(R u91 Z1425 91),(R (R Z4837 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),Z5870,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R (R Z7651 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),Z4380,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z5084,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2779 u38 38),(R (R Z6557 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),Z3747,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1139,Z4636,Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5192,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2900,(R (R Z6949 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨Z665,(R (R Z3984 u8 8) u72 72),Z665,Z665⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4772 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5587,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3132 121),Z7389,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,⟨(R Z1499 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2580 116),Z6060,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3280,(R (R Z7766 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1019 116),Z4460,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1640,Z5103,Z1640,Z1640⟩,⟨Z2808,Z6710,Z2808,Z2808⟩⟩,⟨⟨(R u74 Z501 74),Z3789,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1162 21),Z4692,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2067 57),Z5350,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4014 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u74 Z1353 74),(R (R Z4793 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2412,Z5705,Z2412,Z2412⟩,⟨(R u46 Z3174 46),Z7435,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z816,Z4202,Z816,Z816⟩,⟨Z1515,(R (R Z4882 u8 8) u72 72),Z1515,Z1515⟩,⟨(R u116 Z2674 116),Z6158,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3301⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3577,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4528,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1657,Z5136,Z1657,Z1657⟩,⟨Z2841,(R (R Z6796 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1200 u85 85),(R (R Z4733 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z5443,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z7113,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z729,(R (R Z4040 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1392 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2439 46),Z5793,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3211,Z7519,Z3211,Z3211⟩⟩,⟨⟨Z894,Z4256,Z894,Z894⟩,⟨Z1538,Z4959,Z1538,Z1538⟩,⟨(R u116 Z2691 116),(R (R Z6311 u34 34) u98 98),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z4328,Z933,Z933⟩,⟨(R u27 Z1564 27),Z5066,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2738 101),Z6486,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3651,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1110,Z4592,Z1110,Z1110⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5177,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u104 Z2888 104),Z6927,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z621,Z3882,Z621,Z621⟩,⟨Z1232,(R (R Z4759 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z2291 37),Z5530,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7338,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,Z4114,Z766,Z766⟩,⟨(R u91 Z1429 91),(R (R Z4844 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2532 121),Z5970,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R (R Z7692 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3475,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4406,Z985,Z985⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨Z2786,(R (R Z6564 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3753,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1143 u85 85),Z4648,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1969 37),Z5283,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z6979,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨Z670,(R (R Z3992 u8 8) u72 72),Z670,Z670⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4776 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z5607,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u121 Z3142 121),Z7399,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z796,Z4163,Z796,Z796⟩,⟨Z1503,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1503,Z1503⟩,⟨Z2594,Z6082,Z2594,Z2594⟩,⟨Z3284,Z7795,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,(R Z4476 u36 36),Z1026,Z1026⟩,⟨Z1644,Z5112,Z1644,Z1644⟩,⟨Z2819,Z6726,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z507 74),Z3816,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1180,Z4710,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z5370,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),Z7054,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4020 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1379 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2420,Z5747,Z2420,Z2420⟩,⟨Z3180,(R (R Z7450 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨(R Z825 u72 72),Z4218,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1519,(R (R Z4888 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u116 Z2678 116),Z6252,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3305⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3591,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4540,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5150 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2855 u103 103),Z6837,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1205,(R (R Z4740 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z2221 u108 108),Z5473,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7132 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z737,(R (R Z4048 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1396 27),(R (R Z4821 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z5811,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3236,(R (R Z7529 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z904,Z4272,Z904,Z904⟩,⟨Z1542,(R Z5019 u36 36),Z1542,Z1542⟩,⟨(R u116 Z2695 116),Z6338,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4292,Z911,Z911⟩,⟨Z1547,Z5029,Z1547,Z1547⟩,⟨Z2700,(R (R Z6362 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R Z193 u72 72),Z3603,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1099 21),Z4550,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1765,Z5161,Z1765,Z1765⟩,⟨Z2861,(R (R Z6847 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u44 Z583 44),Z3862,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1214,(R (R Z4747 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u44 Z2229 44),Z5480,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),Z7171,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,Z4078,Z753,Z753⟩,⟨(R u27 Z1402 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2470 104),Z5816,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3251,(R (R Z7633 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z4354,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),Z5074,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2764,(R (R Z6533 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3668,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1132,Z4614,Z1132,Z1132⟩,⟨(R u37 Z1880 37),Z5184,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u104 Z2893 104),Z6935,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z642 u5 5),Z3891,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1249,(R (R Z4764 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z2322 101),Z5556,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3093 116),(R (R Z7353 u34 34) u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z773,Z4132,Z773,Z773⟩,⟨Z1470,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1470,Z1470⟩,⟨(R (R Z2564 u34 34) u52 52),Z5994,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3273,(R (R Z7736 u34 34) u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3508,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1003,Z4420,Z1003,Z1003⟩,⟨Z1627,Z5095,Z1627,Z1627⟩,⟨Z2797,Z6682,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),Z3763,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z5327,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R (R Z6992 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,(R (R Z4000 u8 8) u72 72),Z679,Z679⟩,⟨(R Z1330 u10 10),(R (R Z4783 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2401,(R Z5663 u36 36),Z2401,Z2401⟩,⟨Z3155,Z7409,Z3155,Z3155⟩⟩,⟨⟨Z804,Z4178,Z804,Z804⟩,⟨Z1508,(R (R Z4873 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u116 Z2621 116),Z6112,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1031 116),Z4512,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1650,Z5127,Z1650,Z1650⟩,⟨Z2830,Z6768,Z2830,Z2830⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨Z1193,Z4720,Z1193,Z1193⟩,⟨(R u46 (R u44 Z2118 44) 46),Z5387,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨Z2946,(R (R Z7072 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4030 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1384 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2430 u103 103),(R Z5754 u36 36),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3202,Z7459,Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4240,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1528,(R (R Z4899 u8 8) u72 72),Z1528,Z1528⟩,⟨(R u116 Z2684 116),Z6274,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z4308,Z921,Z921⟩,⟨Z1551,Z5038,Z1551,Z1551⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6398,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R u21 Z1103 21),(R Z4564 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1791,Z5168,Z1791,Z1791⟩,⟨(R (R Z2880 u40 40) u52 52),Z6882,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,⟨(R Z1224 u8 8),(R (R Z4752 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2236 44),Z5508,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2998,(R (R Z7297 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,⟨(R u91 Z1422 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z5848,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,(R (R Z7647 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4364,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z5080,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2776 u38 38),(R (R Z6550 u34 34) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3743,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1136,Z4624,Z1136,Z1136⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5189,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 (R u104 Z2897 104) 116),Z6945,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨Z647,(R (R Z3978 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1253 u72 72),(R (R Z4768 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 Z2342 46),Z5580,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u57 Z3106 57),(R (R Z7361 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,⟨(R Z1495 u85 85),(R (R Z4853 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u116 Z2571 116),Z6040,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3277,(R (R Z7760 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1015 u52 52),Z4448,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1634,Z5099,Z1634,Z1634⟩,⟨(R Z2804 u102 102),Z6706,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z497 74),Z3784,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1157,Z4680,Z1157,Z1157⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5338,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2933 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z4008 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u74 Z1347 74),(R (R Z4787 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2407,Z5678,Z2407,Z2407⟩,⟨(R u46 Z3168 46),Z7431,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z810,Z4187,Z810,Z810⟩,⟨Z1512,(R (R Z4879 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2632,(R (R Z6130 u34 34) u98 98),Z2632,Z2632⟩,Z3298⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3572,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u116 Z1035 116),Z4522,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1654,Z5132,Z1654,Z1654⟩,⟨Z2836,Z6776,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z541 91),Z3829,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),Z4728,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2171 44),Z5431,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2950 57),Z7107,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,(R (R Z4036 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1389 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z5784 u36 36),Z2435,Z2435⟩,⟨(R Z3208 u110 110),(R (R Z7502 u34 34) u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z872 65),Z4248,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1534,(R (R Z4903 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u116 Z2688 116),Z6308,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z4320,Z930,Z930⟩,⟨(R u27 Z1558 27),Z5055,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),(R (R Z6456 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3644,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1107,(R Z4580 u36 36),Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5174,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6920,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨Z608,Z3877,Z608,Z608⟩,⟨Z1228,(R (R Z4756 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2276,Z5519,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7310 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z763,Z4108,Z763,Z763⟩,⟨(R u91 Z1426 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),Z5871,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z7657,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4388,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),Z5086,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2781,(R (R Z6558 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z406,Z3749,Z406,Z406⟩,⟨Z1140,Z4638,Z1140,Z1140⟩,⟨(R u101 Z1902 101),Z5213,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u104 Z2901 104),Z6956,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z666,(R (R Z3986 u8 8) u72 72),Z666,Z666⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4773 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z5596,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3136 121),Z7390,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z787,Z4158,Z787,Z787⟩,⟨Z1500,(R (R Z4857 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u116 Z2582 116),(R (R Z6062 u34 34) u98 98),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3281,(R (R Z7767 u34 34) u98 98),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z4464,Z1021,Z1021⟩,⟨Z1641,(R Z5105 u36 36),Z1641,Z1641⟩,⟨Z2811,Z6720,Z2811,Z2811⟩⟩,⟨⟨(R u74 Z503 74),Z3810,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u21 Z1164 21),Z4696,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z5352,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7029,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z699,(R (R Z4016 u8 8) u72 72),Z699,Z699⟩,⟨Z1355,(R (R Z4795 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2414,Z5707,Z2414,Z2414⟩,⟨(R u46 Z3175 46),Z7442,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z819,Z4206,Z819,Z819⟩,⟨Z1516,(R (R Z4885 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u116 Z2675 116),Z6162,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3302⟩⟩,⟨⟨⟨Z175,Z3578,Z175,Z175⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4532,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1658,Z5137,Z1658,Z1658⟩,⟨Z2847,(R (R Z6819 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,(R (R Z4735 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2217 u108 108),Z5445,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2954 57),Z7115,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z731,(R (R Z4042 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1393 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),Z5799,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3219,(R (R Z7522 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z896,Z4258,Z896,Z896⟩,⟨Z1539,Z4963,Z1539,Z1539⟩,⟨(R u116 Z2692 116),(R (R Z6312 u34 34) u98 98),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z4332 u36 36),Z934,Z934⟩,⟨(R u27 Z1565 27),Z5067,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2740 101),Z6488,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3661,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1111,Z4596,Z1111,Z1111⟩,⟨(R u104 Z1851 104),Z5180,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2889,Z6929,Z2889,Z2889⟩⟩,⟨⟨Z628,Z3883,Z628,Z628⟩,⟨Z1236,(R (R Z4760 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z5537,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7340,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,⟨(R u91 Z1430 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2537,(R (R Z5989 u34 34) u98 98),Z2537,Z2537⟩,⟨Z3269,(R (R Z7694 u34 34) u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3488,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z989,Z4407,Z989,Z989⟩,⟨Z1620,Z5090,Z1620,Z1620⟩,⟨Z2788,(R (R Z6566 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3754,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1144 u85 85),Z4659,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1970 37),Z5305,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u104 Z2905 104),Z6980,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z671,(R (R Z3994 u8 8) u72 72),Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4777 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z5625,Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7400,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4164,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1504,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1504,Z1504⟩,⟨Z2606,Z6084,Z2606,Z2606⟩,⟨Z3285,Z7796,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,Z4500,Z1027,Z1027⟩,⟨Z1646,Z5113,Z1646,Z1646⟩,⟨Z2823,Z6729,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z508 74),Z3817,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1181,Z4712,Z1181,Z1181⟩,⟨(R u121 Z2106 121),Z5371,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),Z7056,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z705,(R (R Z4022 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1380 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z5748,Z2421,Z2421⟩,⟨Z3186,(R (R Z7451 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R Z827 u72 72),Z4222,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1520,(R (R Z4891 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u116 Z2680 116),(R (R Z6254 u34 34) u98 98),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3306⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3596,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z4542,Z1095,Z1095⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5151 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2856 u103 103),(R (R Z6839 u34 34) u98 98),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1206,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨Z2222,Z5474,Z2222,Z2222⟩,⟨(R u121 Z2975 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,⟨(R u27 Z1398 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z5812,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3239,(R (R Z7530 u34 34) u98 98),Z3239,Z3239⟩⟩,⟨⟨Z905,(R Z4276 u36 36),Z905,Z905⟩,⟨Z1543,Z5021,Z1543,Z1543⟩,⟨(R u116 Z2696 116),Z6340,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32135 ok32135)
