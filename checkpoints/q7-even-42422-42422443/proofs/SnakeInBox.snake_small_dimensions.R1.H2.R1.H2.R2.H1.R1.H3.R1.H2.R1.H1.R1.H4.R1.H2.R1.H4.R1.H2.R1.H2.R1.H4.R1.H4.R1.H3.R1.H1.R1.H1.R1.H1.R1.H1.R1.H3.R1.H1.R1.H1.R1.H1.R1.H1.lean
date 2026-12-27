import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1409068) (lf 57349) (lf 57349)) (node (lf 1342130966965354530) (lf 129751902421006) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 5302181903) (lf 17114816699)) (node (node (lf 11543879812) (lf 6641602571436743295004) (lf 11543879812) (lf 11543879812)) (node (lf 1387172460931514421) (lf 8781713109969049321492) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 140202833862875) (lf 1157563659344150720)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810925) (lf 127556637229126) (lf 68723570810925) (lf 68723570810925)) (lf 131407277777095) (lf 3326269)) (node (node (lf 53328528793625) (lf 129751499767816) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 9445777908613570691140) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 138554371817644) (lf 3482023))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 103365905588364) (lf 122055320911886) (lf 103365905588364) (lf 103365905588364)) (lf 14430150867) (lf 141304224653501)) (node (node (lf 188435) (lf 136349911810076) (lf 188435) (lf 188435)) (node (lf 1564823) (lf 8560136014899087638560) (lf 1564823) (lf 1564823)) (lf 8657838175) (lf 3260685)) (node (node (lf 2214830101) (lf 139653412798566) (lf 2214830101) (lf 2214830101)) (node (lf 9298023808194401697964) (lf 129757271130206) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273269289) (lf 3342663)) (node (node (lf 864779649745649816) (lf 7231844329804901122060) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027664488512367419398) (lf 127557308317776) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 2056437) (lf 3359103))) (node (node (node (lf 4764852231) (lf 1736788) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 108861583835156) (lf 131403519221927) (lf 131403519221927)) (lf 134154714497220) (lf 140203773386943)) (node (node (lf 117110136283283) (lf 9297996777246626889772) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 140748226822176) (lf 12953526441) (lf 12953526441)) (lf 140752589553824) (lf 3490073)) (node (node (lf 4093878293) (lf 96766150443016) (lf 4093878293) (lf 4093878293)) (node (lf 17114325167) (lf 127555160834096) (lf 17114325167) (lf 17114325167)) (lf 1117020816129425608) (lf 3490135)) (node (node (lf 15503532199) (lf 7305793435686459179020) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 9445777922907221852254) (lf 44535120453641) (lf 44535120453641)) (lf 16712114405) (lf 98966515908636))) (node (node (node (lf 9740205152083657170948) (lf 139654620758136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416605737) (lf 8707745989688981749780) (lf 35737416605737) (lf 35737416605737)) (lf 137453853434066) (lf 14167680482238421467232)) (node (node (lf 10671562903) (lf 7084387492795500675124) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 107764756545596) (lf 35738222026797) (lf 35738222026797)) (lf 128108474425541) (lf 3260715)) (node (node (lf 88521357582479) (lf 103363220307976) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 140750105870396) (lf 141300197744801) (lf 141300197744801)) (lf 16040943843) (lf 3359079)) (node (node (lf 101716705222793) (lf 9445777877827245113356) (lf 101716705222793) (lf 101716705222793)) (lf 1044949476249747652) (lf 140754200461544) (lf 136350046027806)))) (node (node (node (node (lf 286727) (lf 102266258800686) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 7674638246268285353998) (lf 7315267629) (lf 7315267629)) (lf 1712209) (lf 2072701)) (node (node (lf 1216014782356905990) (lf 94568469331996) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702859460757) (lf 108862389141536) (lf 134702859460757) (lf 134702859460757)) (lf 140202833862815) (lf 3318163)) (node (node (lf 101715094446217) (lf 136352864600136) (lf 101715094446217) (lf 101715094446217)) (node (lf 95509714830349899919622172) (lf 1704016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 127008828350631) (lf 3522881)) (node (node (lf 10625756950164884652056) (lf 78074720927756) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1459212463588810756) (lf 8560226107782356140102) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 61030076833839) (lf 3473779))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 129754989961356) (lf 140747018862606) (lf 129754989961356) (lf 129754989961356)) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 115458788458643) (lf 7822320299542938452008) (lf 115458788458643) (lf 115458788458643)) (node (lf 4362543157) (lf 8560172043696106668064) (lf 4362543157) (lf 4362543157)) (lf 8657838161) (lf 3211535)) (node (node (lf 1946329101) (lf 76974940848136) (lf 1946329101) (lf 1946329101)) (node (lf 4362592315) (lf 130857453863016) (lf 4362592315) (lf 4362592315)) (lf 66527500509225) (lf 3260747)) (node (node (lf 1008911880453079192) (lf 96766418878476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023060679) (lf 8781650092559614853200) (lf 127008023060679) (lf 127008023060679)) (lf 2056403) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 129752305074196) (lf 131403384938639) (lf 131403384938639)) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622825) (lf 9445732852826087604256) (lf 16711622825) (lf 16711622825)) (lf 15772459235) (lf 3244315)) (node (node (lf 103914654638221) (lf 114358336749576) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221944865) (lf 8560289146082511536176) (lf 35738221944865) (lf 35738221944865)) (lf 1117020815994978472) (lf 3277149)) (node (node (lf 15503581351) (lf 7674737324360576057356) (lf 15503581351) (lf 15503581351)) (lf 57729259970569) (lf 16980549845) (lf 116558702215196))) (node (node (node (lf 900803497552822404) (lf 6862891440528599253016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369129474381414440) (lf 8560181044298291658772) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 191323345518676) (lf 141304359002305)) (node (node (lf 14429642899) (lf 8412616116499787612212) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 129754989428796) (lf 33539064504349) (lf 33539064504349)) (lf 134705812644037) (lf 3211569)) (node (node (lf 122608365609119) (lf 107761266884616) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 108864805060676) (lf 106115557105825) (lf 106115557105825)) (lf 68726792478821) (lf 3178861)) (node (node (lf 828759099802173576) (lf 81373390077966) (lf 828759099802173576) (lf 828759099802173576)) (lf 1044949476249747592) (lf 140754200363192) (lf 102265856147496)))) (node (node (node (node (lf 1204357) (lf 136351119769646) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 7305793436785970806798) (lf 33538393350157) (lf 33538393350157)) (lf 184724396580942) (lf 8658067517)) (node (node (lf 96217938911367) (lf 9297969746852769595420) (lf 96217938911367) (lf 96217938911367)) (node (lf 134153036538004) (lf 127554087092256) (lf 134153036538004) (lf 134153036538004)) (lf 140202699579551) (lf 3383707)) (node (node (lf 828750302635278484) (lf 9298185950421209350228) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115557073053) (lf 130855843250256) (lf 106115557073053) (lf 106115557073053)) (lf 1044962122311188646) (lf 3227973)) (node (node (lf 123705863954589) (lf 5903624713299868942348) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 129755660517446) (lf 125907571875973) (lf 125907571875973)) (lf 131407411994799) (lf 3424633))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 87970862596116) (lf 7449485359) (lf 7449485359)) (lf 5704933445) (lf 70927023726687)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 8560181050895361425440) (lf 8120705081) (lf 8120705081)) (lf 141302345490641) (lf 3326223)) (node (node (lf 237581) (lf 78074452492296) (lf 237581) (lf 237581)) (node (lf 4228243487) (lf 107763951239216) (lf 4228243487) (lf 4228243487)) (lf 128108608659625) (lf 3211601)) (node (node (lf 15167963299) (lf 1146892) (lf 15167963299) (lf 15167963299)) (node (lf 126457260597382) (lf 130856782774366) (lf 126457260597382) (lf 126457260597382)) (lf 8121131109) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (node (lf 1071953480082833550) (lf 8707655917696434176020) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 122609976631447) (lf 70927023841377)) (node (node (lf 7822122132367603810436) (lf 9298276000423524368428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499771) (lf 8781713116566119088160) (lf 499771) (lf 499771)) (lf 15772442787) (lf 3178785)) (node (node (lf 103364831715476) (lf 129751499767816) (lf 103364831715476) (lf 103364831715476)) (node (lf 96718788228421268288241712) (lf 108864268189756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 893035) (lf 3211615)) (node (node (lf 31339370061833) (lf 114358605185036) (lf 31339370061833) (lf 31339370061833)) (lf 110514274869385) (lf 16443416757) (lf 1277980))) (node (node (node (lf 900812294652502148) (lf 9298023787849274884120) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 106114751766697) (lf 127553281785876) (lf 106114751766697) (lf 106114751766697)) (lf 1567320846488993820) (lf 141304224751809)) (node (node (lf 7895918115861830975622) (lf 8412616123096857378880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 1605700) (lf 68723570860061) (lf 68723570860061)) (lf 1099005867797004484) (lf 3391797)) (node (node (lf 999887088878010510) (lf 108860778528776) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197695665) (lf 114362363281476) (lf 141300197695665) (lf 141300197695665)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 8560118009301034123400) (lf 96766553096206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1925339) (lf 8523833451) (lf 123156577386536)))) (node (node (node (node (lf 89070240841860) (lf 123157382692916) (lf 89070240841860) (lf 89070240841860)) (node (lf 103915728511117) (lf 108861181181966) (lf 103915728511117) (lf 103915728511117)) (lf 1712328) (lf 141304224768189)) (node (node (lf 11678236815) (lf 7822320292945868685340) (lf 11678236815) (lf 11678236815)) (node (lf 1564857) (lf 96767761055776) (lf 1564857) (lf 1564857)) (lf 1144037465621446814) (lf 3326217)) (node (node (lf 155035032076316) (lf 139653010145376) (lf 155035032076316) (lf 155035032076316)) (node (lf 139100905971885) (lf 1933420) (lf 139100905971885) (lf 139100905971885)) (lf 66527500755045) (lf 3162439)) (node (node (lf 106113677893785) (lf 8559955859918876213260) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276696404100) (lf 8707863110767084290118) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139654017663150) (lf 3219847))) (node (node (node (lf 1006706695) (lf 125357748158536) (lf 1006706695) (lf 1006706695)) (node (lf 4228243471) (lf 9445453623052120358932) (lf 4228243471) (lf 4228243471)) (lf 7852433429) (lf 141304358887647)) (node (node (lf 86321931657363) (lf 6862999537914772619308) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 122056528871456) (lf 12953526453) (lf 12953526453)) (lf 140752589668560) (lf 3277077)) (node (node (lf 33537319477261) (lf 81372987424776) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 108863462883376) (lf 12819325103) (lf 12819325103)) (lf 136904835899593) (lf 3342673)) (node (node (lf 6912598055) (lf 7231916387398939181068) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 140753058660456) (lf 44535120453701) (lf 44535120453701)) (lf 7852564565) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 1884262) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 103364025614356) (lf 1450033) (lf 1450033)) (lf 118211594469526) (lf 70927023611969)) (node (node (lf 7822230220957885309060) (lf 8412616113201252728878) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16778756283) (lf 1441840) (lf 16778756283) (lf 16778756283)) (lf 59930430971973) (lf 3375401)) (node (node (lf 2214846479) (lf 8191147077034557440008) (lf 2214846479) (lf 2214846479)) (node (lf 106115691421857) (lf 122058407919676) (lf 106115691421857) (lf 106115691421857)) (lf 1007723) (lf 3514795)) (node (node (lf 10920940896786378440712) (lf 129751768203276) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 128107132035269) (lf 1693423836756607032) (lf 95668115193886))) (node (node (node (lf 147337511141389) (lf 136349643374616) (lf 147337511141389) (lf 147337511141389)) (node (lf 105564995961000) (lf 8560289130689348747284) (lf 105564995961000) (lf 105564995961000)) (lf 12913288357932668993614) (lf 1157564759124410560)) (node (node (lf 31337759285257) (lf 125357211287616) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221912093) (lf 140750642741316) (lf 35738221912093) (lf 35738221912093)) (lf 61029942616135) (lf 3522871)) (node (node (lf 18144022470681) (lf 114358336749576) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545776) (lf 129755526299716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639725) (lf 3244399)) (node (node (lf 7181131821) (lf 114358739402766) (lf 7181131821) (lf 7181131821)) (lf 7449747535) (lf 16980599003) (lf 98967589650476))))) (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 130851414065166) (lf 1417261) (lf 1417261)) (lf 7449862223) (lf 16846250171)) (node (node (lf 11544002701) (lf 6862963500321660567580) (lf 11544002701) (lf 11544002701)) (node (lf 11363716799950966136852) (lf 96767761055776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 123710025195679) (lf 3162371)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570810909) (lf 129755660517446) (lf 68723570810909) (lf 68723570810909)) (lf 131407277777063) (lf 3350935)) (node (node (lf 35736342732825) (lf 130851011411976) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9445804930211334963268) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 3359091))) (node (node (node (lf 1409392645) (lf 1523770) (lf 1409392645) (lf 1409392645)) (node (lf 129754989985965) (lf 127552879132686) (lf 129754989985965) (lf 129754989985965)) (lf 14698586323) (lf 139104664527037)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 1368215) (lf 7305793446681575456800) (lf 1368215) (lf 1368215)) (lf 6510338081) (lf 3293453)) (node (node (lf 2214830093) (lf 138555109113976) (lf 2214830093) (lf 2214830093)) (node (lf 9298023808194401697948) (lf 130856782774366) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66527500738633) (lf 3162443)) (node (node (lf 1008894837821505688) (lf 87970325725196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12027736546106405347334) (lf 129756331606096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007267) (lf 3383707))) (node (node (node (lf 9597689991) (lf 139652204838996) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 114359142055956) (lf 105015240155279) (lf 105015240155279)) (lf 117112082825364) (lf 1153061709118554334)) (node (node (lf 86321931657349) (lf 9150449846254446313516) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 8560289137286418513952) (lf 12953526425) (lf 12953526425)) (lf 6913040483) (lf 3522841)) (node (node (lf 4093878285) (lf 103363220307976) (lf 4093878285) (lf 4093878285)) (node (lf 17114325151) (lf 129754184122416) (lf 17114325151) (lf 17114325151)) (lf 1117020816129425576) (lf 3178845)) (node (node (lf 11745419427) (lf 7674728317161321299980) (lf 11745419427) (lf 11745419427)) (node (lf 57729259986953) (lf 8781713150650979549278) (lf 57729259986953) (lf 57729259986953)) (lf 16712114389) (lf 102265050841116))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (node (lf 11215908654132681343016) (lf 8781532965983954173972) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8389402709) (lf 14167680482238421270592)) (node (node (lf 10268893319) (lf 102266661453876) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 108864268189756) (lf 35738222026781) (lf 35738222026781)) (lf 130307497681093) (lf 3309867)) (node (node (lf 122606352326807) (lf 8560136001704948105224) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557171377) (lf 8560289152679581302844) (lf 106115557171377) (lf 106115557171377)) (lf 16846282987) (lf 3408231)) (node (node (lf 128105521225897) (lf 9445804899425009385484) (lf 128105521225897) (lf 128105521225897)) (lf 936859236700815496) (lf 1153058410180968632) (lf 94569274638376)))) (node (node (node (node (lf 286739) (lf 105564793733166) (lf 286739) (lf 286739)) (node (lf 4094009357) (lf 96766553096206) (lf 4094009357) (lf 4094009357)) (lf 1513262256791076936) (lf 8389615725)) (node (node (lf 1216014783430647814) (lf 9297933718055750565916) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103366442524820) (lf 114359947362336) (lf 103366442524820) (lf 103366442524820)) (lf 140202699612375) (lf 3326211)) (node (node (lf 101715631349897) (lf 138551887888456) (lf 101715631349897) (lf 101715631349897)) (node (lf 95509714816837451367415836) (lf 122059750096976) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 131407143297191) (lf 3547567)) (node (node (lf 10625756967207516225564) (lf 7231763265011608305676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459221259681832964) (lf 8781587036667273412678) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 13503584176538450182222) (lf 3252619))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877965025420) (lf 87970862596116) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14698569875) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 8781532972581023940640) (lf 3825639449) (lf 3825639449)) (lf 6510223393) (lf 3244303)) (node (node (lf 4093878293) (lf 76974940848136) (lf 4093878293) (lf 4093878293)) (node (lf 4362592303) (lf 140753461313646) (lf 4362592303) (lf 4362592303)) (lf 13282128667113555558440) (lf 3293515)) (node (node (lf 1008911880453062808) (lf 103363488743436) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127007083520135) (lf 9445732879214366670928) (lf 127007083520135) (lf 127007083520135)) (lf 1859795) (lf 92369177608216))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 130851816718356) (lf 131404458745999) (lf 131404458745999)) (lf 52232641470535) (lf 1148555359906676926)) (node (node (lf 117110136316053) (lf 125355869110316) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 8707908125872637149216) (lf 16711622809) (lf 16711622809)) (lf 15369789603) (lf 3277083)) (node (node (lf 103914386137229) (lf 1114120) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862567473) (lf 8781650074967428808752) (lf 70922862567473) (lf 70922862567473)) (lf 1925227) (lf 3293533)) (node (node (lf 15503515783) (lf 108861046964236) (lf 15503515783) (lf 15503515783)) (lf 57729796874249) (lf 16980549813) (lf 123155772080156))) (node (node (node (lf 900812293645844612) (lf 7822122132363240767512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 8781541973183208931348) (lf 97318524526761) (lf 97318524526761)) (lf 191321466372124) (lf 141304358969569)) (node (node (lf 10671546503) (lf 139650057355316) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 130854501072956) (lf 68723570860085) (lf 68723570860085)) (lf 134706081079493) (lf 3244337)) (node (node (lf 122606218043535) (lf 8707745983091911983112) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728433) (lf 8560181070686570725444) (lf 141300197728433) (lf 141300197728433)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 1044936280432255142) (lf 87970459942926) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1044949476249731208) (lf 8523849851) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 107761669537806) (lf 59927477755949) (lf 59927477755949)) (lf 184724396580936) (lf 8389500989)) (node (node (lf 95668115988614) (lf 7084387479601361141788) (lf 95668115988614) (lf 95668115988614)) (node (lf 466967) (lf 129753110380576) (lf 466967) (lf 466967)) (lf 1144037465621479638) (lf 3178761)) (node (node (lf 828750302635278472) (lf 138552693194836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472877) (lf 140751448047696) (lf 139101174472877) (lf 139101174472877)) (lf 1071984270166769830) (lf 3260741)) (node (node (lf 106113677910169) (lf 6936642381429482881036) (lf 106113677910169) (lf 106113677910169)) (node (lf 125358554284229) (lf 130855172161606) (lf 125358554284229) (lf 125358554284229)) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 8560009907512451268628) (lf 61026184060967) (lf 61026184060967)) (lf 5704933397) (lf 14093889002893577404510)) (node (node (lf 83417800140907063963435012) (lf 126455112319016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825541145) (lf 114359947362336) (lf 3825541145) (lf 3825541145)) (lf 123710025113761) (lf 3178773)) (node (node (lf 499741) (lf 5903624711100845686792) (lf 499741) (lf 499741)) (node (lf 12953575599) (lf 8191237171017337569328) (lf 12953575599) (lf 12953575599)) (lf 136904835915977) (lf 3244369)) (node (node (lf 1368103) (lf 122055186694156) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 140752387571806) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8121131061) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 139653010145376) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410574) (lf 8781442893991406600212) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 122609976533143) (lf 70927023841345)) (node (node (lf 7822230220957885309074) (lf 9372062976718496792620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12752224443) (lf 107763951239216) (lf 12752224443) (lf 12752224443)) (lf 1053968771944571042) (lf 3211553)) (node (node (lf 103364831715468) (lf 130851011411976) (lf 103364831715468) (lf 103364831715468)) (node (lf 96718788228421268288241696) (lf 8191246184813662093372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449960547) (lf 3277151)) (node (node (lf 57727649128457) (lf 8560226075896518934540) (lf 57727649128457) (lf 57727649128457)) (lf 128107132035271) (lf 9298276040562678857908) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 8412616101106624823320) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 129752305074196) (lf 864788446912544936) (lf 864788446912544936)) (lf 1826911) (lf 141304224555201)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 122058944790596) (lf 35738221977645) (lf 35738221977645)) (lf 1099008066820260036) (lf 3506485)) (node (node (lf 999903581619609750) (lf 8191246156226359771144) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197695649) (lf 8191291225207982391364) (lf 141300197695649) (lf 141300197695649)) (lf 1639378441399468076) (lf 3342701)) (node (node (lf 1044936280432255112) (lf 103363622961166) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 1917146) (lf 8523833403) (lf 125355600674856)))) (node (node (node (node (lf 1089541) (lf 1474612) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 8560181040999756775438) (lf 130304812916909) (lf 130304812916909)) (lf 1835217) (lf 139105067180221)) (node (node (lf 95668115988614) (lf 116558702215196) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515687) (lf 8560081971703559094304) (lf 1515687) (lf 1515687)) (lf 1144036915530088606) (lf 3178765)) (node (node (lf 155035032059922) (lf 126459138850916) (lf 155035032059922) (lf 155035032059922)) (node (lf 139100905971869) (lf 1949806) (lf 139100905971869) (lf 139100905971869)) (lf 57731273498665) (lf 3211591)) (node (node (lf 123705863938201) (lf 9445399575458545303564) (lf 123705863938201) (lf 123705863938201)) (node (lf 125358554259588) (lf 8781650087062056714310) (lf 125358554259588) (lf 125358554259588)) (lf 139654017630382) (lf 3375485))) (node (node (node (lf 1543577607) (lf 1638472) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 96766955749396) (lf 7449468943) (lf 7449468943)) (lf 12544308434414017740820) (lf 141304358887615)) (node (node (lf 99516071190675) (lf 7084360466799689891884) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 127554087092256) (lf 12416622761) (lf 12416622761)) (lf 123709957996704) (lf 3326229)) (node (node (lf 2214830093) (lf 87970057289736) (lf 2214830093) (lf 2214830093)) (node (lf 12819325087) (lf 8191246178216592326704) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3490133)) (node (node (lf 11342766243) (lf 96766418878476) (lf 11342766243) (lf 11342766243)) (node (lf 57729259987013) (lf 130857722298476) (lf 57729259987013) (lf 57729259987013)) (lf 7852564533) (lf 86871887822876))) (node (node (node (lf 9740205143286557491204) (lf 2031736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189365801) (lf 8560136008302017871892) (lf 26941189365801) (lf 26941189365801)) (lf 122060220711062) (lf 70926889590849)) (node (node (lf 2080579607) (lf 116559910174766) (lf 2080579607) (lf 2080579607)) (node (lf 16778772667) (lf 122057602613296) (lf 16778772667) (lf 16778772667)) (lf 64328745918533) (lf 3408169)) (node (node (lf 6375612447) (lf 8707655911099364409352) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744829) (lf 127555966140476) (lf 141300197744829) (lf 141300197744829)) (lf 16040960235) (lf 3391845)) (node (node (lf 97318121824393) (lf 130851279847436) (lf 97318121824393) (lf 97318121824393)) (lf 114912455598217) (lf 1693419988130267192) (lf 98966650126366))) (node (node (node (lf 1206988891270258692) (lf 6198817663272125448220) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105564995944616) (lf 8707863083279293595668) (lf 105564995944616) (lf 105564995944616)) (lf 12913153249393488019486) (lf 9482770506747171569856)) (node (node (lf 10330428900450345598996) (lf 136352327729216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311917) (lf 114362497499206) (lf 68723839311917) (lf 68723839311917)) (lf 13208364209916567371814) (lf 3178813)) (node (node (lf 35736342749213) (lf 8560226073697495678984) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 130855037943876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573) (lf 3285391)) (node (node (lf 1342104577880981538) (lf 1163278) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 5436465167) (lf 16980598971) (lf 102266124582956))))) (node (node (node (node (node (lf 286725) (lf 138550008840236) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 140747018862606) (lf 4094042157) (lf 4094042157)) (lf 6375989263) (lf 16846119099)) (node (node (lf 1171471) (lf 7084324429206577840156) (lf 1171471) (lf 1171471)) (node (lf 1387172460663054356) (lf 103364830920736) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 140202833862871) (lf 3227907)) (node (node (lf 88520954912905) (lf 9150611991234194735176) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570745373) (lf 130855172161606) (lf 68723570745373) (lf 68723570745373)) (lf 128108608413863) (lf 3408193)) (node (node (lf 53328528777241) (lf 140746616209416) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 114362497499206) (lf 55531042054213) (lf 55531042054213)) (lf 138554371768492) (lf 3391859))) (node (node (node (lf 4630618117) (lf 136351925076026) (lf 4630618117) (lf 4630618117)) (node (lf 129754184654988) (lf 129751902421006) (lf 129754184654988) (lf 129754184654988)) (lf 14295916691) (lf 1153060609606975724)) (node (node (lf 14161191059) (lf 7084387486198430908456) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 107762877497376) (lf 104465954029718) (lf 104465954029718)) (lf 70925010329681) (lf 3326221)) (node (node (lf 4093911069) (lf 139654620758136) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401632412) (lf 140752387571806) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66527500738601) (lf 3195211)) (node (node (lf 8265006124671624773784) (lf 8560009903114404757516) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736550504451858438) (lf 130855843250256) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 2007251) (lf 3441023))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 1212436) (lf 131404458762415) (lf 131404458762415)) (lf 134154714497172) (lf 1153061709118554302)) (node (node (lf 99516339658901) (lf 9298023798844391161900) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711688377) (lf 8707863089876363362336) (lf 16711688377) (lf 16711688377)) (lf 7181475939) (lf 3162395)) (node (node (lf 88521223348365) (lf 107761266884616) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 130853695766576) (lf 1581121) (lf 1581121)) (lf 1049465172316979368) (lf 3195229)) (node (node (lf 15503515811) (lf 107761535320076) (lf 15503515811) (lf 15503515811)) (lf 57729796874309) (lf 16712114357) (lf 105563585773596))) (node (node (node (lf 110512261243017) (lf 6198808653873847435288) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369121227842879528) (lf 108861583835156) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6510256157) (lf 141304359002361)) (node (node (lf 14429659287) (lf 9297996781644673400884) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 1540156) (lf 68723839311931) (lf 68723839311931)) (lf 134706081112293) (lf 3326251)) (node (node (lf 105014166282383) (lf 8781496930589865377800) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557171361) (lf 8707908141265799938108) (lf 106115557171361) (lf 106115557171361)) (lf 1126030764565946594) (lf 3457383)) (node (node (lf 128104984289417) (lf 81373390077966) (lf 128104984289417) (lf 128104984289417)) (lf 8560226109437932765320) (lf 140754200461496) (lf 95668786282536)))) (node (node (node (node (lf 1161947396767268868) (lf 123156980039726) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 7315365933) (lf 103363622961166) (lf 7315365933) (lf 7315365933)) (lf 1513262256791076936) (lf 8658067565)) (node (node (lf 1216014783430770703) (lf 6862999529118679597084) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134153036562613) (lf 1310752) (lf 134153036562613) (lf 134153036562613)) (lf 122610245099679) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 9298167936022699835476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139100906021037) (lf 127557308317776) (lf 139100906021037) (lf 139100906021037)) (lf 1071984270166999238) (lf 3178821)) (node (node (lf 10625756967207516209176) (lf 78074720927756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1459221260487139332) (lf 122059079008326) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 13503516619794991923246) (lf 3375481))) (node (node (node (lf 13221568645) (lf 1572928) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 6936696429023057936404) (lf 1433647) (lf 1433647)) (lf 981902380739747986) (lf 1153060609204256956)) (node (node (lf 46730922074131) (lf 8412670153098246389800) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639541) (lf 9445615759235775758368) (lf 8120639541) (lf 8120639541)) (lf 8657838113) (lf 3260687)) (node (node (lf 237589) (lf 8190984947447971807240) (lf 237589) (lf 237589)) (node (lf 4362592287) (lf 103365904662576) (lf 4362592287) (lf 4362592287)) (lf 13282196222757367775272) (lf 3342667)) (node (node (lf 319523) (lf 107761535320076) (lf 319523) (lf 319523)) (node (lf 126458200129735) (lf 127558247841886) (lf 126458200129735) (lf 126458200129735)) (lf 137455329886418) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 1835104) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 140747421515796) (lf 855780697969049742) (lf 855780697969049742)) (lf 1540282755446358038) (lf 2105473)) (node (node (lf 117110136348821) (lf 138550008840236) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150449853405299277976) (lf 8781695102167609573408) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15772475619) (lf 3293467)) (node (node (lf 846764701413179532) (lf 122054918258696) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 70922862567457) (lf 107764756545596) (lf 70922862567457) (lf 70922862567457)) (lf 7449976939) (lf 3342685)) (node (node (lf 1384489) (lf 8560181039900245147660) (lf 1384489) (lf 1384489)) (lf 114912455614661) (lf 16443547861) (lf 125354795368476))) (node (node (node (lf 7379454317793297612932) (lf 92369177608216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783085) (lf 114359142055956) (lf 106114751783085) (lf 106114751783085)) (lf 191323345518620) (lf 141304358772929)) (node (node (lf 14429708439) (lf 9298023806540972556346) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 108864805060676) (lf 33539064438813) (lf 33539064438813)) (lf 1099008067021611234) (lf 3309873)) (node (node (lf 122608365592719) (lf 8781532959386884407304) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728417) (lf 8781541999571487998020) (lf 141300197728417) (lf 141300197728417)) (lf 1639370194860933164) (lf 3244397)) (node (node (lf 1044931881915957384) (lf 6936696425724523053070) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 876623) (lf 8389615723) (lf 116559507521576)))) (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 8707745986390446866446) (lf 59926672416781) (lf 59926672416781)) (lf 15034097864) (lf 114852675792889672658419772)) (node (node (lf 10604372102) (lf 9297996768450533867548) (lf 10604372102) (lf 10604372102)) (node (lf 516119) (lf 130852622024736) (lf 516119) (lf 516119)) (lf 1008928926708973726) (lf 3211529)) (node (node (lf 828750302635262088) (lf 139652204838996) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 139101174472861) (lf 1818718) (lf 139101174472861) (lf 139101174472861)) (lf 1071983720075411622) (lf 3293509)) (node (node (lf 123705863954585) (lf 7231790286609372577804) (lf 123705863954585) (lf 123705863954585)) (node (lf 116561655931012) (lf 140750776959046) (lf 116561655931012) (lf 116561655931012)) (lf 139654017663206) (lf 3539321))) (node (node (node (lf 882786900221427845) (lf 116561655005256) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026184060943) (lf 8707583860102396117012) (lf 61026184060943) (lf 61026184060943)) (lf 7852433477) (lf 14093889002893577404478)) (node (node (lf 83418980732527781374738436) (lf 136350717116456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 8191291205416773091360) (lf 8120639529) (lf 8120639529)) (lf 141302345490593) (lf 3195157)) (node (node (lf 18143888187405) (lf 81372987424776) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8707746005082144538672) (lf 12953575583) (lf 12953575583)) (lf 136904835915945) (lf 3260753)) (node (node (lf 3154452519) (lf 127552744914956) (lf 3154452519) (lf 3154452519)) (node (lf 126458200121478) (lf 129757942218856) (lf 126458200121478) (lf 126458200121478)) (lf 8389566565) (lf 1245208))) (node (node (node (lf 7305658333200028598407) (lf 1867876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 7231970434992514236436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122060220809414) (lf 70927023808609)) (node (node (lf 7822230218758660702340) (lf 9372080991117006307372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451705696443) (lf 108863462883376) (lf 137451705696443) (lf 137451705696443)) (lf 1876069) (lf 3277089)) (node (node (lf 103364630315148) (lf 140746616209416) (lf 103364630315148) (lf 103364630315148)) (node (lf 96718788228421268019740704) (lf 8560181066288524214332) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 909419) (lf 3318163)) (node (node (lf 57728185999369) (lf 122055186694156) (lf 57728185999369) (lf 57728185999369)) (lf 114912455614601) (lf 2039929) (lf 138548935098396))) (node (node (node (lf 147336437276676) (lf 125354526933016) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318457409704) (lf 130851816718356) (lf 97318457409704) (lf 97318457409704)) (lf 69825498701911) (lf 141303956119745)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738221977629) (lf 129755526299716) (lf 35738221977629) (lf 35738221977629)) (lf 1099008067021611204) (lf 3359031)) (node (node (lf 999903581619609742) (lf 8560181037701221892104) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 141300197630113) (lf 122058944790596) (lf 141300197630113) (lf 141300197630113)) (lf 139104127639781) (lf 3162479)) (node (node (lf 3959791651) (lf 107761669537806) (lf 3959791651) (lf 3959791651)) (lf 5436465223) (lf 17114833147) (lf 1376296)))) (node (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 9445624756539425865742) (lf 130304007577741) (lf 130304007577741)) (lf 15034097864) (lf 141304224719085)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 7231970441589584003104) (lf 1515671) (lf 1515671)) (lf 1843297) (lf 3195149)) (node (node (lf 155035032076306) (lf 136354743648356) (lf 155035032076306) (lf 155035032076306)) (node (lf 139100905906333) (lf 2097280) (lf 139100905906333) (lf 139100905906333)) (lf 66527500755017) (lf 3227975)) (node (node (lf 123708011454621) (lf 87970325725196) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 8781713137456840015942) (lf 1630279) (lf 1630279)) (lf 811091) (lf 3416479))) (node (node (node (lf 2617319431) (lf 138551887888456) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 103364025614356) (lf 61026049777679) (lf 61026049777679)) (lf 117112149942421) (lf 141304358756543)) (node (node (lf 99516339626131) (lf 9297969755648862617644) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 129753110380576) (lf 12416622745) (lf 12416622745)) (lf 140752589668512) (lf 3375385)) (node (node (lf 4093911069) (lf 87970057289736) (lf 4093911069) (lf 4093911069)) (node (lf 17114325179) (lf 114361021104176) (lf 17114325179) (lf 17114325179)) (lf 128108474212521) (lf 3359063)) (node (node (lf 11745435815) (lf 8191147079233580695564) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 140753327095916) (lf 40136939708425) (lf 40136939708425)) (lf 7852433461) (lf 92369446043676))) (node (node (node (lf 9740205152082650513412) (lf 2064508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622125) (lf 8707709960891962720276) (lf 35737416622125) (lf 35737416622125)) (lf 14967070931) (lf 70926889394241)) (node (node (lf 5838675991) (lf 126455514972206) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 129754184122416) (lf 1548349) (lf 1548349)) (lf 13134604257418583777378) (lf 3162411)) (node (node (lf 52229017165839) (lf 8781442887394336833544) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691323553) (lf 129754989428796) (lf 106115691323553) (lf 106115691323553)) (lf 15906726115) (lf 3457381)) (node (node (lf 128104984289447) (lf 140746884644876) (lf 128104984289447) (lf 128104984289447)) (lf 128106595131529) (lf 141303956283625) (lf 123155906297886))) (node (node (node (lf 94568470126724) (lf 6346436651858344083484) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482805) (lf 8781650059574266019860) (lf 1482805) (lf 1482805)) (lf 12913288357932668928030) (lf 1157564759124213952)) (node (node (lf 10330428896601853558792) (lf 139650862661696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 1622086) (lf 68723839311901) (lf 68723839311901)) (lf 131407277777123) (lf 3195197)) (node (node (lf 53328528793629) (lf 122054918258696) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 140750642741316) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 138554371817700) (lf 3309935)) (node (node (lf 1342130966160048162) (lf 122055320911886) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6375989319) (lf 17114816747) (lf 105564659515436))))) (node (node (node (node (node (lf 155655) (lf 139649520484396) (lf 155655) (lf 155655)) (node (lf 3288702989) (lf 7231916388498450808846) (lf 3288702989) (lf 3288702989)) (lf 7449731087) (lf 9372081034554964132026)) (node (node (lf 1215997190170861574) (lf 7379472334386467536924) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447573) (lf 107762877497376) (lf 103916265447573) (lf 103916265447573)) (lf 123710025162911) (lf 3252619)) (node (node (lf 101715631349909) (lf 126457259802696) (lf 101715631349909) (lf 101715631349909)) (node (lf 95507501207548606221221916) (lf 140750776959046) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 131407143526599) (lf 3440961)) (node (node (lf 53330676293657) (lf 8781650052977196253192) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459221260487163973) (lf 8191291226307494019142) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 1957999) (lf 3424627))) (node (node (node (lf 4630683653) (lf 138550948364346) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877965025420) (lf 130851414065166) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14698602707) (lf 1153060609606975676)) (node (node (lf 14161207443) (lf 9298023796645367906344) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8191237162221244547104) (lf 1515577) (lf 1515577)) (lf 53332689952801) (lf 3162383)) (node (node (lf 270365) (lf 139654889193596) (lf 270365) (lf 270365)) (node (lf 9298023808193998979228) (lf 129757942218856) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 57731139051561) (lf 3244363)) (node (node (lf 1008911880453079196) (lf 8707583855704349605900) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511622) (lf 140751448047696) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2056419) (lf 3309953))) (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 122055723565076) (lf 131403519221903) (lf 131403519221903)) (lf 134154714382484) (lf 1153061709118423230)) (node (node (lf 117108525703317) (lf 9371810775139363586092) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 8781650066171335786528) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3195163)) (node (node (lf 103914654638229) (lf 108860778528776) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 140749300564016) (lf 35738356162593) (lf 35738356162593)) (lf 1117020816129196200) (lf 3244381)) (node (node (lf 11745419399) (lf 8781532961585907662860) (lf 11745419399) (lf 11745419399)) (lf 44535120437257) (lf 16980549861) (lf 109961632350236))) (node (node (node (lf 756688309476966532) (lf 6346382606463792283672) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381430828) (lf 8191246162823429537812) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8389304349) (lf 141304359002337)) (node (node (lf 10671546515) (lf 9298023803242437673012) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 127555966140476) (lf 33539064504365) (lf 33539064504365)) (lf 130307766132933) (lf 3178801)) (node (node (lf 122606352326799) (lf 7674728314962298044424) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197728441) (lf 7674737355146901635140) (lf 141300197728441) (lf 141300197728441)) (lf 1941613) (lf 3309929)) (node (node (lf 128105521160329) (lf 6493920524759159963662) (lf 128105521160329) (lf 128105521160329)) (lf 1044945627757707400) (lf 136905574121656) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 1425454) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 8560136005003482988558) (lf 7315234829) (lf 7315234829)) (lf 184723389923400) (lf 70926889492541)) (node (node (lf 9961593105864873598982) (lf 7084360458003596869660) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134152768102548) (lf 122056528871456) (lf 134152768102548) (lf 134152768102548)) (lf 140202699612319) (lf 3547567)) (node (node (lf 720660063086346376) (lf 125358553464916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557138605) (lf 129756331606096) (lf 106115557138605) (lf 106115557138605)) (lf 1071984270166999206) (lf 3195205)) (node (node (lf 88521357631641) (lf 8781289767206029213708) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377215173) (lf 127556637229126) (lf 125908377215173) (lf 125908377215173)) (lf 13503584176538449985582) (lf 3408249))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 3288719375) (lf 7231844334202947633172) (lf 3288719375) (lf 3288719375)) (lf 1744981) (lf 2089087)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543145) (lf 108862389141536) (lf 4362543145) (lf 4362543145)) (lf 70925010214945) (lf 3293455)) (node (node (lf 4093878285) (lf 78074452492296) (lf 4093878285) (lf 4093878285)) (node (lf 8523341883) (lf 7305793455477668479024) (lf 8523341883) (lf 8523341883)) (lf 128108608659657) (lf 3178833)) (node (node (lf 811043) (lf 114358605185036) (lf 811043) (lf 811043)) (node (lf 117661167575174) (lf 129757271130206) (lf 117661167575174) (lf 117661167575174)) (lf 8389599349) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410598) (lf 96766955749396) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 122609976631495) (lf 70927023841401)) (node (node (lf 6641530511650192507012) (lf 139649520484396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 9445777888822361391136) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 3326235)) (node (node (lf 87971467526284) (lf 127552476479496) (lf 87971467526284) (lf 87971467526284)) (node (lf 70922862469153) (lf 9445615774628938547260) (lf 70922862469153) (lf 70922862469153)) (lf 8255283307) (lf 3162463)) (node (node (lf 26940786663433) (lf 9445624755439914237964) (lf 26940786663433) (lf 26940786663433)) (lf 128106595147973) (lf 16443547829) (lf 126454307012636))) (node (node (node (lf 900812294652502150) (lf 98966247473176) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751783081) (lf 122055723565076) (lf 106114751783081) (lf 106114751783081)) (lf 191323345420316) (lf 141304224751841)) (node (node (lf 14429642887) (lf 125356808634426) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 114362363281476) (lf 68723570860077) (lf 68723570860077)) (lf 1062977070778040516) (lf 3375413)) (node (node (lf 855771900802154638) (lf 7674737322161552801800) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115288670369) (lf 9445624786226239815748) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399517228) (lf 3260781)) (node (node (lf 1044936279962468488) (lf 87970459942926) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 22146793550) (lf 8389615675) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 8781532962685419290638) (lf 59927477723149) (lf 59927477723149)) (lf 15034097864) (lf 141304224768237)) (node (node (lf 11678113926) (lf 9298023790048298139676) (lf 11678113926) (lf 11678113926)) (node (lf 1396149973103722518) (lf 140748226822176) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1144037465621479582) (lf 3227913)) (node (node (lf 155033153011730) (lf 138553498501216) (lf 155033153011730) (lf 155033153011730)) (node (lf 103915996946589) (lf 1900648) (lf 103915996946589) (lf 103915996946589)) (lf 1908841) (lf 3342661)) (node (node (lf 123708011454623) (lf 81373255860236) (lf 123708011454623) (lf 123708011454623)) (node (lf 125357748953220) (lf 8560289158177139441734) (lf 125357748953220) (lf 125357748953220)) (lf 131407344877742) (lf 3187075))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (node (lf 3154436111) (lf 8781370836397368541204) (lf 3154436111) (lf 3154436111)) (lf 5704818709) (lf 141304358985967)) (node (node (lf 83418980840616371454885892) (lf 95669054717996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 9445669802431304302624) (lf 8120639513) (lf 8120639513)) (lf 141302345375905) (lf 3227925)) (node (node (lf 2214830101) (lf 6493920521460625080328) (lf 2214830101) (lf 2214830101)) (node (lf 17114341567) (lf 8781532981377116962864) (lf 17114341567) (lf 17114341567)) (lf 128108608430249) (lf 3293521)) (node (node (lf 6912548903) (lf 130851279847436) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 130857453863016) (lf 1646665) (lf 1646665)) (lf 8389566517) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 7305757411287486660628) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 122060220809366) (lf 70927023808577)) (node (node (lf 7822230220957683957892) (lf 105564793733166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 137451705696443) (lf 114361021104176) (lf 137451705696443) (lf 137451705696443)) (lf 59930162520133) (lf 3326241)) (node (node (lf 1302559) (lf 96766150443016) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 114361826410556) (lf 106115691421873) (lf 106115691421873)) (lf 876643) (lf 3342687)) (node (node (lf 10920940896786848227366) (lf 127552744914956) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 128106595147913) (lf 13872528070710125199416) (lf 139648446742556))) (node (node (node (lf 147337511018500) (lf 126454038577176) (lf 147337511018500) (lf 147337511018500)) (node (lf 105564995961004) (lf 140747421515796) (lf 105564995961004) (lf 105564995961004)) (lf 53332690001951) (lf 1157564759124410592)) (node (node (lf 18143619751945) (lf 123158187999296) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311925) (lf 130855037943876) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3506487)) (node (node (lf 1318945) (lf 8781541966586139164680) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 127556503011396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 130307900350637) (lf 3211631)) (node (node (lf 7181017123) (lf 108861181181966) (lf 7181017123) (lf 7181017123)) (lf 6376005711) (lf 16980599019) (lf 138549740404776)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 114358739402766) (lf 130304812884109) (lf 130304812884109)) (lf 5839167571) (lf 141304224719037)) (node (node (lf 172051) (lf 126454307012636) (lf 172051) (lf 172051)) (node (lf 1564839) (lf 103364830920736) (lf 1564839) (lf 1564839)) (lf 6510338129) (lf 3244301)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 127558247841886) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66527500754985) (lf 3293511)) (node (node (lf 123708011454617) (lf 6936696424625011425292) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 122059750096976) (lf 56630687899719) (lf 56630687899719)) (lf 1666398940121808978) (lf 3539325))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 107762072190996) (lf 97318524477583) (lf 97318524477583)) (lf 134704470204565) (lf 140204578824415)) (node (node (lf 117108525670547) (lf 7084387488397454164012) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 130852622024736) (lf 16711622837) (lf 16711622837)) (lf 1153045214564843680) (lf 3408153)) (node (node (lf 1946329101) (lf 8560009900915381501960) (lf 1946329101) (lf 1946329101)) (node (lf 12819226783) (lf 122057602613296) (lf 12819226783) (lf 12819226783)) (lf 136904835670185) (lf 3473751)) (node (node (lf 11342766215) (lf 103363488743436) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874311) (lf 140753461313646) (lf 57729796874311) (lf 57729796874311)) (lf 16980582645) (lf 94568469331996))) (node (node (node (lf 9740205152083657170950) (lf 2080894) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35737416622121) (lf 107762072190996) (lf 35737416622121) (lf 35737416622121)) (lf 16846151899) (lf 70926620958785)) (node (node (lf 5838725143) (lf 139649654702126) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026805) (lf 130853695766576) (lf 35738222026805) (lf 35738222026805)) (lf 130307766132963) (lf 3195179)) (node (node (lf 6375596047) (lf 7231970428395444469768) (lf 6375596047) (lf 6375596047)) (node (lf 141300197744817) (lf 130854501072956) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3539301)) (node (node (lf 128104447402121) (lf 8781650055176219508748) (lf 128104447402121) (lf 128104447402121)) (lf 128107132035209) (lf 141303956185273) (lf 1294366))) (node (node (node (lf 10470137988) (lf 92369446043676) (lf 10470137988) (lf 10470137988)) (node (lf 1387141674337476628) (lf 9445777882225291624468) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 123710025195735) (lf 1157564758855778496)) (node (node (lf 88520954929301) (lf 8412670170690432434248) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661785629) (lf 122059079008326) (lf 33538661785629) (lf 33538661785629)) (lf 128108608643271) (lf 3277117)) (node (node (lf 35736342749209) (lf 127552476479496) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933327044768) (lf 8781650085962545086532) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307833233580) (lf 3342703)) (node (node (lf 1342130966965370924) (lf 127552879132686) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 7449731143) (lf 17114816731) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p27785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c60f2806f80de003c0384d47807e33026a2c04d0492025a6a1c5c70c55350615d80ce9753108c2304b87970e0ff41ff8ba89a7f2f442a14c5f83ce0a92366c6e30d991be614b870b0df11b1e3cc86c68e8b317c3a24d3d8a92151c26385149a7704c4093899e9a731a5434ec7990d3934de1a7882c9a6b0d3c30688309a67007468c4d31869e2d825a7c60d169d1d263a4877b0e2534be21b89e89a5b17fc3234d2b8c2615ba612c01d03a601dc6128268998700746614d29886e29d2466c2271199349e021802b00cd33561f6861319a920be16888208cab20cc4158655105d349611180809a4712b4236427d84fa0352690c34904cd347e08d800b0401347625a86390cf9346e21085ac99ab33542b74d1983a6300a3c2c7850b3d345e0a988889a2b08b40ab80988b27164c1f94d13804a13646074d1181c23292687c46b0ed7336c39846b58ed61e6439840618f321ad202fc0610002017a686c3d90829342e15083769903307c26c8c809a131a8436a818c8d6f1e2c35b4d07813e046a362c6c50f2e1c32682c1bd049d340e36287970da13406021802900d533fe39c86d78e061b5a67ec3f319a7158c2b085ac97170d240c546e199a60b4437086cb02312e1e67d8b8b08062e1a67dc3f907ee2e6a67cc4b3083533de320849699eb18e42cc45fb844e222216ac5fb05a933ce014807e8dfb1e6437e4cf185860dda677c4a108d9334e1f68cd299db1b743b44ceb896e106a674c10500d1339e08382a499cb010c04b4ce3812a003c03f4ce1822e002c6004cdf8962106a37fc77b0dfd1a9638186a499bb18dc2cc46d58ef61b5266dc7990e893366168882699af003c04a4cd58ede305c2364cd385a207fa668c13d08d9333e0218094999b007403b4ccb882633261348cc78dda1cda662c3ed1971330e03a869b0d3a1e5c3cc86c50d2a045c003805c9983007402e4cbf8246329c04f8c7e8d971dec3654cbd89562a9230cc6190c3e16b265dc04907a20ec265cccb300ed32de3098217028615bc14a8078996b32743a5437386c20dcc1524cb3852a15ba3b8c7550ee215ba658c4ab157130a600e81d3185132be28083cf07611bb63aa86ec995b1d342354c7b804a31ea655c3b9172932a60f3810900d9329e011813500e932960358069058e0442651c16102ca0a92650c1b71789327e2558412993b1d543b84c9b81d2115a62cc33d18b11a9e35387970d251cb639683ee99331c3c3984c97804a325603b840d19271a94381873886770cec1694c9180ee1a7c02e86978f161a5a647c6a9191b1e643b54c8b98b60a0a3d1c2cb17fd05be14e829902dd1e863d187a099130b242f14c8782be045a642c09f022d320e354870f8f321c3a640c76d071531fe08b8c7d97ba1a6a63dcc7700e931e629f844698ef0e2463ac6a50e061c5a3cfc71d0f161aaa384c7090e161e7a639c0b1050531c6137825098df137c2d64c6d82ea0a0a635c2c918a931a619a837e98cf06f412b4c658682165a5fac1d7052e2fd436c47918b960a3a3c6c5f50c851bd614b85db0dea1e8c3c647078e0e1e4c3c8478f8b8e189a0bac6f10f1d05c60b882a102e9318e0c48c618d3a317e3cc86d28f07172c313468f8d1e1c223b2c73f0f021d92348c6910f06167a35fc6f10d7d3176263851098b71c14378c79d0de1316630086468ec31e8c3b04c5781f60a5c5fa86bc98ab16fc2f146c18b9e0a3a120c24105491a3634686c098a71d843d186d88e7b083c2a8856e84a71e8c39e425184a20a7c12946b98e2618b63bd86b88c5318b42d0862898a317ec16c4c4f81ca313621084569897170461a4c498b8e18ac623c5a709d913d62e4862a89df0714267850e870316842d48444822b13bc2d184f4821f045414e810e86fb0e0414c837c97db0fbc03d8bed0e4524962e185e692470a6414f81ee91f723ec491865312493116018807e98870b1c0f84c41828a1d9e017807e86bf0dc41af82a48d131a243b3476d8eda1c463c58710987f0a7c1bc4c3d858a17a261dc031072d30e60188080888f0b242f44443888616942234c378b4216a422041f38382144a0f6c1ed053607ca61ac2c90bcd30ce16585e898630724617c4c70a1d30b62e085e09857115c2d48646985301dc613c265184b1a743cc86e89847025404b806b00d203b419f82c717a9300e1e18c028dbb1e5c36e4c2189b200841c54c1f89b215b260ec0f714ed306e2368c198d42305e3bd8748982b0564609c04108020222371c6890dc530462ad83f2981f0e2c343c6870e21303622e85ac9817156c2bf46df8f321b7a604c041180f08d40454bd997b21b7a602c6130ae1300e01f805c9803155411881fc97ff16fc2f24bfd83ca01aa5fdc06b00d22fe616381ea8d0f1a1c34f80768e331e5c38c4bf78aa215b2377c281052e1bbc5fac7a30de92fce1de8b9497e303dc0c44bef8dba2fb63cb869a97d713645dc4be98082022a5f3c02500ed030e1a185f501852f961f681fc97c71a6c5f0c7970d4d2f7e08182a497bb1e5c3624bdb8d8e2f663cc86a8852b1dc43aa86a285270a4c14a835297af107c22640c38912199c32340b98172030c00c4bd583820a925e9c33d0c020b5a5e8c1c90a292f3e48f851b11692f360e0850e9797039422b4bc983c607741524bc780a20ed21a8c2a905be0d425e2c4c309f5) (q (ReplayFast.packedGroup 6 0x3ab62a8868a8e4b1c743924e2d87ba38b2755c6390b293aa6667833f19c93a9e0b68cce9d4b11ec22483ae9d4708d40464ea18aa208240fe4e9f845e3a762a881fc9d3701241d8878b075d3a6600581fc980f101c6034e97886e21143a48e689d2b183425684709d270ab42eb4e9184762fa2747c2a3049d379e05a800700b5180604f8e5e867b180419e86449ad700e40138e391ad621160138de6873f20dc422839f10953a3610e80809d1710842224e5382ba128c7294e8989c613ac2d64e87982e0fba742ce691c8e1ac43a64e838efa1aba740c01f007238e434a86c71c951d4636387509a2334440344e7f82b2353a267c1c5099e06c273dc0431ad21e7473d4e7d854a39ee0848d269cf303b422d4e778a9a15b262fc1df18bd39d62a88c1e9ce7100c3454d69812a35a404b4e719c4201ea737c6bb0e9939b6124824b054939ae0b5816d054935a619f8d689cd3128c2354e67845a025a732c6950d3a35ba228c4510859398e052844f0859398614c81729cbf056c08b4dfb826a37ec71c4d7387fe35ca72ece1f07e5314e0db8c531941396e0ac81171cb3340c0c44e5782b236b408b4e5582123562729ce470312394636a86ac9c9f04041524e4d80a60a92723c4051c8d392e0ac8c849c93027c05a4e4782ba022271ec3bb1c793916020840102b2048c721c08917c601d2720c20f1a2538fe01c805a9c7b009426c8e3b9c4201d271cc0f700b538de2738c3a9c6b14042a24e33843a020a718cc75071938be28283b29c0b17147024e2d89ce3082715c2c103d538a6202815f0119389e06785d101a138960b38cce9c470aec1464e2198ea0e2a70fc55f1c3b15742d64e1b819e03442e8828c9c33173c1484e17813e04a46434e15874608b427b85969c27081c2aa8ccd1c231a943964e0f8aaa1c8a706c50f1c1716ac22b4e09839a0172703c55b1aa937d62028df49c0b0afc2f240d987461e7c5f440d381b200440694e03999a34e46604e018aea0fca6ffcd4b048e35140b2816119462f241b782788ec71d8c3aa84dc85ab0ce416a4df99bf234ca6fec129190937ee69c80749bf334e46664df7827e10dc63d4df582be02226f9c69b17c2376a3a8c75108f537c621b80b49bdf1a7403d4dbb805a36ea6f6c043031e05940b08deb8f3a019a6f4c61d0b591e5e351869b0dc62f843cb4de7886e0e226f2c4270916115a6f1c21d18713786304857c9bbf1a6c03d4ddd8d0219fc2fa864a98df1394637472789ba1d743934ddb845e2fa26eccbe51a91375e203823b1a91375665180950132012c12182a49ba7025402582a49ba318242374d8b880e362a6e7c6cb07dd373626a857e9b97074c1e4805d1ad60e226e4c1f502352f7e0858bde9b8f1a9403a4dc58e321c3216bc33905ad35366a6871a9b8717243134dc18e321a4a6dfc4e70afd363e0138d8e9b7b10940544dbb87a236e602480689b6f18e42494db5813e04b408b4db3854a36c607380eb003136be5f080889b5b1b2c35680889b5718342b94da9802601a26d3c50107593696345870c9b470e546d0c5cd09d9367e306856e9b3b08bc6cd86a90115366e2a887229b3300343964d979ad60e2a6cac3bd071136366c681fc9b271d0c2354d919ab2019a6c7c56d0eda0e326c6c6e50e59362e01c8c069b130fc42ca4d878c9619e26c2c37503511d6e3ad87629b07079413c4d8188920e9a6bfc43d0b5935f61ba82789af704fc011807a9af300cc1cd438d886e0e326bbc77d0b1935d6016804907a201aa6b9c4f9074535c61d1858d0efa1c7a6b0c35d1ac135be00e80749adb091c04b4d558a02165a6a7c0390111339e10a8ccc81ff03fc6734d4b848e02626a4c039011533ee027809a99bb01dc000808a995308d45f44c9b82be321c63fc0070111308e28083b0970f013c65747a78012023a3cec1db03c20a923ccc04f01291e5e045800903f91e4e00e8d548f17010c6114789804a303a3c3c02318fd1e161fa8d4e8f030fd46a5477587ea35223acc56319b91c2e0158ca886a30ca41a84703970e0fd467d46c38e161b0a2cfc7930b3d0036381800c8e031c0c38046e58e061b92367c7030d9d1aee38186ba8d631c0c35847238f321c8a3a0c7590e811cee3ac873a8ebb1e043ae475b8f3a1e123aac79d0eb51d3e3aa87a68d0b1e2c342471d8f161c72345c7970d151a0e3cb86828e571e5c3ba47298f2e1d3a2cfc7870b3d1c9e3c4859e87df1ca41f747258e4e0fba391c72507dd1bde39583ee8d171c8c1f742978dee0a5a006c68b00191a16342800c8d071a0c0064c4b879213640108d5097d310045f44c21805a0e5a214c42919351dee1e48c208a7714ec62547538ef61d4a63fc129013e31fc03d4d6b8e1e1a52049c1051a4e07840ed8ca3012606826b4c23f05491df63aa877c9acf138427485ac87d30fa41cb4d658c62163a6b1c2470b2d024e651835d04de0a9402580929aa704146a94d6186de35626afc0410d2a1aa438d805b00ba022404583a101ba0cc40da8d5483471a54354805b011203cc0ab81a29ab301146ac4d5d86ba091413c4d5b89ee15126acc0470549354e6a980d09aaf15342c74d559982016c5fac2b317e9354e009806698a7314c0eb4d5187161db42b64d4f803a353a34cc7030d31353e6a487311a9b1a7403a4d4b877e103a6a4c3c1081d) (ReplayFast.packedGroup 6 0x131c286501b8eae1ac4044501981e612740d4501787f600e420790159dba0172809c40f1dba33026e0c0290101300e01f83c3180637046b943098c220c22100c6e3040140460a4821900f9403e1688133023540360ac818b0da61b443638be1010e001c08b500b809e308a804c0a302020352803c131022d4016117808a9fab15547ea50039e7a3cca800c1910f313ffe24f8ffd87ee10427fdc3f907ee2dfa1ccc02d07313c261fc884519323c227fcc15d117d3b4601087310e5e1ccc38787190d2e3b441c54ff787f2104224ac401092912161e98415090a369a7fac20700ed3cd61e28f931f3d38560208be10e32385404546f78aa2083416883ef0dee1b2c371811b00163cd27f9c21f01053fc61a482689fdf049c08b4d1597ba1b7408c8d1503f515b6104855108221ad42b64fed80420f1c1c44feb808634446674fe9804a0e225e2c3dd18411d6e1e683928a9f130c26c854f0eb62f12752c72917c2128c723815d006e3a9224ac71917c201041d0808908921252780cf0117893f9e01f83a29fcb085403b4cc5842a3312234c3890e9211a27f1c715193a15aa7f0c0ed08ad3f7e1e68394994b01a41d780e519493f7609d8dc788da371c3a64fdb896210527ecc5c9088939360b387988c6718842c240df81be2f5a2f5c5eb0c6538be0298e2e80a301447264fd799361a6a7eac6310b153f4e1e3803907f61a6c34f8be10d2e022c044805d1f563f4606d8331036a0acc62b4fcf80620e6a778cef100b53f3601f83bd00b53f2e36a8fc78e6a10325d1cba31f8e2de237ac525039e1bd27e4c04f075d3f1e1e3898086f70b0c1bd4fc585420a640894fc3878e10327e0c2e1102d3efe20083a09f7b1ea43e080b10f913eee1fd840c9f73057c6a74fb78b9218927dac489068619227d9c9f513fe136450048bb8762116245cc2f905fe0bb4470488591720ba444082df11090ba645c82e305d222ea45fc0391dde017245cc88311720bd445f48c197222de41dc8ba2917b3ecc46288bd05be23027d9cfb3117e0bac45d4fb385ca0bdc45c4faf9f5e2e147d8c3c716d13ebe1de83c116e13eb65bc8b91077a26026cbc0211b2e3eae1e3802100b53ea61fd808a9f4f1cbc2074fa58e5e104264dcbdd17c2101464d4fa38d3a3e86398840e9f3f13641e2838a9c77009471d40e981d200627cec50707693e6e07380189f3300e40434f9787f60232047c0410802023a7cac3fb081d3e4e64c840e9eff103c0138e4a92073dfc4814f9183a625427c7c215042626aa749c5b31d25227e28f889e8d0f009434383889f1b0fd42074f8b807201727c4c0510761372e0108dca9f0f0f044bf4f8597b6321a7c1c52f18b93e061e283bf16d13dfe7bf88b50a4e24727bfc5290a4622c2481c8ab120614944844f7d8d3601da7bdc54d07f21a2a6d7c0391b5e1a6a24ac15709293de663f81169eef00a40344f75827e3ccc7b9cc1908d53dc63988f6f8e1e21127b6c3f70e453dae64986b29ed301041d14f679e7633327b2c33f049d3a060908e809ec703ac07080689ec300947794f5f80d201ac0de8bf89ebb305c2384f5b80523a327acc21901053d5e16381ee9eab32cc03d4f5386d209da1d0c04107413d4601683d11d3502de68380b705d611ba7a7c61308dd3d363a4846e9e970f5420b47018e021d327a4c6cf0e993d1e083836f03553d161c48f438e9211aa7a0c10500560d741b4836f1c3635640518dea9e7f08fc5ef4f3d9926104279dc01d007235240448cc100b60cc406d825b036a1e4a79cc3b91dc13cde14380ce9e6b15441004f33804604fc03a4f31807e0e82725cc9907111afe09886b3804a01d2142c0f70242027c05a86b317ba392a07ec2850d7e03f2797c6490c860a642d085e49e5b14fc61a4f2b87720ef44bc4f298392143a793c01903860a922fbc5f70bf20fca792c24b1e47059404c4f21846207fa78fc3d70092308a78ec3b908193c6e33f867d0b7e30d2383c04f012d176632d82b10bb21c1c1a94f1987f6103c773808a9e2f156c2c045f58bea191a629c69f0d3a1c44629838a9e2b0fe42074f13893e102a788c6390b353c3e01f8d731e1b3b6c3ba4f0b8686192a784c4a908153c1e2168e1c9e0b080c03d4f038a9618242c0459d8d161da42b7444d89f616742264f01835a06e40fe4eff835e06b40eb4c53807e1a5438d805b00ba0e8c1598c528eab156c2be41d783ae1d5426e4efd87e215fa3aac7550db50d7e025835e9df7047c2364e39803e38e277cc43f1afd3bde77a8c931dc13bd600e8ef3827601d2778cedd08193bbe6d786929c3b16142bf85f71c393bb62738c0a9dd7059c04a4ee98b561592773c6b10e713b96345872e9dc705640444ee18956103276fcd730e4b15343924edd8d321ce2768ced1074509f604e827c9bf700fc00e8dfa9db71c743994ed98ed611c276bcc9d0e6e103a14ac56d052a01da76acc9300ed3b4e0b38d4a9da3146c6014ecf97c21b9a766c4c707613b2e202815d01193b260048ea09d8f14141524ec597c2304a761c55b0b313b06358872c9907008420083bd1a9e320c1c54d779aee1bda6e7cdcf02353afe30485829ceb082473a4ebd839a09d2707c3ff1c1d3aee34c805c9d7335a475bc16b01293ad626385ac9d671b1c36f8e999d32045a758c45f08ba3a22757c1c30361))) (q (q (ReplayFast.packedGroup 6 0xee44ba89cd1a23010c01489b5999e3444672478b876e26d487e804f07620ebc3c589ae936b0edc1e29131009e0ec41d7878b136944c61e383c512fd44be1e289d6a1af156c86b512d895a0d340c5512b8086013c1f351298486026419a8276a24f2f441e9850ea24700940989123224b306403d4eb780963ada891c13108d944861058964a23f0da4193511d87e216026eacdd522370a8c0268d68a233090c04c5117809e1e640b08d68945b050c09f8a2c9e8710dc7a18844a22b10842204c7798ee01ea100c025025e0b44100807aa227082c57551118486059404d510f80c601ba362c8450d8a36d2886c707048608fc03183d722172f7c037497787f20fd44bb510986d20dd45b0510786de078c13d5105820a349a4b9c3f507ee25ca848d0911089440e0128ed59daa103a564c49f09522b22519c13f14653e6e031870717ab090c8668e7a80c71c1c1218799008607847cd806307620ebc0768bd49f3707840f28707048608fc3cc8d3b00863a6c86c83b509de3e6a734c13b1cd144061fc840aa1ff0ffc79850fd97420f244bc50fb8aaa39ca87cc69f0d2e1a6c38c83fd1a8e146c7f350f7807e42da87ac0431d7143ce0ad811897fb010c0158bfca1e30fe453a50ef878a103a876c3b91f1943ae0098094a1d3010c6044ffd894e3ff264ccc990825439e0128ff4a1cb324c7fa50e38e623ffa870c4190a7a302a86fc1c917fe150a79ecf3d00e943761f583b0a1b7059c04c4dd38b42169c2784d639946374a075c2470ab6358c6b6859904ea09dc04c80eb06860b045ea50d981da0a9286bc5011ac5435613a8277058207ba727ce4f1b2135962018d64a1a70eec1c5492189f218c44904f9b80861e740318f9aa1a30d8c13d50cf87be1062866c1011a4d432e318885ea19341e439750c787163264789500781c20442185c20b061503f615580fc9caf049c72b478b80521e2a72dc1271cb533761fd8cdc8d9b08143664ff98262401a1a9c65b06a53f562028ff89173100c7ea42e991720ba279cc3f51e71365e1e38d969e1f0f2c78750c587be2ff21d0c401074105d615681749f0f0efc7c34285803e0a121c6c0270719402601590089ed310047b44d07825a341a650c51b1941430e0b683410135430633787a2a17f00c41ca50bd90c220cc85dc65b10c542d685a840ea1730da413d50b7877635ca85acc99071508063518555040142ce1e98418a1630d3c133425586660952857c3c50716326478a50ad878a3c52855c3d5083142a60248c08a14f191c2cc4c6598ca165282ec3df00e2079482e841ca14b131c2988bcc9c6300947188f32a14712a420850a1806201f284fc0f7016542761e88c20a1370f6c6105099807e3eaa84bcf711dc142561fa83c11fcd3a5e09b8e9699d3087c0404c09805633a23cfc04108021e7c6045093999e3d94672509198ea35ea847c215211b40e46499044a11700b41ee8bfca11313e442c4ca5805201241ea8ca49d931cbc5f087310dbe08bc7649004834700e40d15087979209ea789c3f71e2541be1fb906ea10b00e47235083842a344a75dc3c903a63aec3bd46018242180275fc46d0a963afa35dc4ab078e008421b80f7026e32b434c86bb1bcd39260908e48a1030f3420c507f8b86178283ec6ff0d253af61168ebca0f708a43ff507987fa1a2a83bc5970b360d0c2b184890c8d41d61e18ede87d300cc1f4507387b2139c1cb4fc788d60fdc60b8fc69d4b10147525071805a0f441ca506f894e10321d0c3bd07413c860ae840509463c82836c3fb1dc141ae017807c97cb08bc5f290049d773aec38b506988421152833c043199e00b41ed841720cb06540345063877e35ca796c3c31ae5373e1ed84189a77010c6b64c87813e321a186c30d05a905d683181751d252fbe16885551b9d1c262dd82828baf04cc69d42b58b62149415a85d68bdf2fbc74e45af8b863cb21a9c2b10b5e0b942f783530e121852831c5b3050141862e5828c8ce319c41628bfea0bf16fc2f0505d833e09ea82dc3410c914166191905786720b6a82ac3390b31058e0b181691bd536be6d78d6ea0a71b745ee81fb0016046a2c7c4070b1d41461078b188bb316bc2ec5007a00e31f403c4e65803a00e4732805ca09f2cc41e28b409bdf00746f74e158b8a38526ecc69b17c21a8c3718dd89c2b0afc2f346ff88023852185c12f05a201ec18586ff0d41413611682789b3318842c041f583ea07e46cc504ba09627bc0ad8a20a097057c0ac8ab8a093083c03d4d11867e01a40358f631a2204240de82a48f3f1e7c6b9501b9866111c0374f21a03611ea3abc6b10ead321e0af8c8717b6023a366c2d1201e1b34790504786220df2822c13b00f10abe13282af04cd410e108814300f1404e1fd803903a60f2c80940a18142036c08b503b9b1608d481d5041a00a3e9e5f08fa69f7310147dc503f845e40f6802903b9d9e099281cc4ab08213456168900f001634525f8c13717e10c261a583089e4315547905015807e0f0480a50378966105a80ad0150ee940d61fb84110e621a7436380750006397a819c1b10031163e2c7808aa0630124035502f808235ca816c2e5031540ae2aa868a8ed71dac2365029848e1c1a813cee508153bbe777805a8b1f1abc3be858ea04b005427783b0a0470ffc7f3502187aa407e02483b0a03b) (ReplayFast.packedGroup 6 0x9ec1018d83045a00948cc89fa8a8f14042a38f890c762f228c8d1911295468e20391a184761e5e3cb8076a33f287c1dc8a18a33b12dc20e519b880a1a2a8ccc3fb0ecb01dc351869b0dc62f843b24e4b9c96103a8cbc3df08391d963b2808aa327151427b8f68a0630f5c818519199d646448c95195a31e171c2a4519399d627ec1078ccd0d3a1cc47ca8b08a3230f1c58445478a02308c2a38f8900a6177c152863b848a18ec2cd518f8a92151c26384f28f27055c0d2423d81b60cc411e8792a2db00948b6518d87fa314a6efc2d1025e414c6ef504d80721a543548cc11a920734826518b841e01da8b9c11f034d348e3068d22936b010c4da40c5818a2b62805cf1f15bd40261fc8ed49e0314f41f54e739ce61a6a22ac0f108aa16942108f012012051c1464f9f825239cc6ef40c5818a2c22662c4a308d9031606280251f3e33148058b19042a45cc58d518985a2414a8c3c2071da9402e1dc83b720162bf2662c0c51632009410a8ed5198a1a1c7f2869d0e62118c2094f9f818a009458c8fe50d3e1c447cf8b16a30b153460f50d3804a13648695183886e3d3a8c0c0a302e545fe09f860d1ea945f61de8d46815b02b402d517b92de45e68bb8788a27f44fc351517789b22c328bac1c90a2545ce03b8f7b0d35309e6138fe4a2d70fe48b5510387f2440a8b8c0251e6945b61fa8c52a2c70d9c33f51319f4635ea5e1c3f7178535de64990ee9747013c1d888c18e0e07244e640c5818a2c223b2c0091d39031606289b10eca0f1c46089778052252a460c3c7077244c48b183b7070623045d1897112ee260c02787070762153411684f71aed2e8e0218c091d362e345c98a65093e3dec3a1915491830edc5d18e9b11813d268aa8f491b6945ae2a6858ca2c70ee41e283c7076e458c0149160a2c725fc8058970a263389472689708ecb03148988b1922c62c648b5876522da45be7b28f14a2db2ec47268b928ecb2c643ba8f650ec945ae58c91630b0e1d9458a8e4d15f945a60a2807ca2cf3d742074749908a1d248aa51658aaa3b926a8c5511aa11d9601f802107ea1dd4398872f0e661c3c38c86971fda1d941c5515d812a004c06782b90341455621b812d08d544c606289b122aa45744a58e2522622cfc789872f1ef62d12898ce2522c62ec41fc8231226145768aa89811c4a2ebc24f83f708161cbc87d8bbaa2ab455456e895722c6389456d5155963245544a55131841215446cd868b1b1a1cc43b4870d000a102c8ae9130a2ab45548b1c3f71eba3c4a8aacccf02c2339411680430052351479291551c4a33b458f5161808635147928bdf00d145565ef9154a2bf045442a497787f20fdc4bb8e4d130d457623183888ae7084c3098572a2b71cc4789515987621e64282816502c2442e62f910aa1331c8c3bb47658042017479883a3213203743b251578666093a062c0c51611450e2a68e729a0710845e580ce89af049426b8d032289344607b8a6c8f1715341ff868a8e8315341ff872281bf1d0406f46b9908a1ae46f84467866e1922062c0c50f16119c68850f38e62327a7aecd9b0e61119e2338ad89a2b04cc68a4ca18aa241e23d2c845086e04dc7ae87128db7180c16c460b875e0ed428083ea8bd7142c1da459f824a135e16890f288cf2a344a58b19193e0084398870f1fda0e2c2dc84d70d761b6c2558cdb0ec610c46468551041244c47b68d9f0c16119c58d8a4515ca2c5458e814b0b3e18e43d285eb11451d965eb8765194144ee8078b5c8db70fe436d51318aa208242b74ea1939213dc1d8468386921a0a747c1cf09f53486092818c99a315342b747638c263342303c63f0c0d1a0e118820504cd02b6056868289f7130c3b184fa9a2326ec4ec86dd844a082440046db8a9a1c8a062c0c516110abe5cf8e9714d903163c5914313622c640628a8c84ff0a8474741d98dba3a820d9c4d9152106b636f8e9c818b2b6406284bb227503161c18d11018a0fd457e40c5808600a47538eb722aa3394116851700ae103c39887370e1e1bb469081ad108a44c4062822d049e06cc104851704ca0abc0ec86db0de209fc40d5131a262292a0d6c40f0e621c3c39787190e6e1bb436f8c8d045a015c2c38d45108a453c0d68a40818b0314679515598be019a688c3e11a21454e0138f34a2a30fe41fa8b9ca29f0424152514d8aaa16328a5c40f198e09928a4c14b00f93c0601581010146034236cc2051fe106b62a88209226a3a8413282af001206b40ec83a30db21d84780514781c20a92690c2131a4103c608080a301e145160ad9138a2871e2c4d88ce500523a6c1eb8b1915b208b458b8ced89b215441048ced000a35428a0c737227f1df44e4513d8a9a354237bc1330ded33b673a8ced1d4144ee4268ec7894e32c235ac6b51ce91c2e1eb870b1d8e0ec24e4c555139144e60928b8a9be3049c01080f7013e37c289bc2131a5544d61048bf6990b04846424745831a1d14238459d8a9a1672899c12708d51e2e3c58b089b27128c09b84371b2544c681c8f659ef61cba3c5c3b90f162bf25c4cc8d0dd1274e09286f68f171e2c1db804f0762141480589cd8f323d9438349c9846216324bac3b9171d1e2e3c5897492f70cd41bb4975876e25d44e48d1112df25ec1dd83c912dd25ee5c483bd12f527264e983bb139125d61db83c7078a)) (q (ReplayFast.packedGroup 6 0x2c6c280860b0b36124458a48d9848e2c6a439c08f151905e61fd87310e5e1ccc34e8be10d2e35bc6a781791c7d1cae8c889fa86ab18bc32a86570cb2213a047c08f10e6339404788730e0e0d541db872b11b246748e248d9811e21cc3838f2b06a921ce1aa83b70e5621cc46c919d17d6083c63a8a7691b3023c4398355076e236488791d31a2523664398355076e1cac46c919d238d2366439808f06aa474c87e4873811e091c1aa88732392083c7cf4873811e0d5446c8873076e46740f1823f19461e6479548d9811e090c11f8355076e159c1c18873233a3cac72687991f92058422b85a5231e177c6b1487386aa1cac43990b3238921ce4aa83c716250d56047835519ca023c11f913d06aa010c8888d3b041e23a443988d891d32c7c59548d9841e44f404791a706a921ce047820f06aa34ec89e8025081239cc6a84355811e0e0c4b982470e0e44f47aa913d011e25cc6b68037048e0d546be820f039a15440128c911902253a1aac08f0e5625cc107913d048e1c1c1c183e51a8a352c0bb82590ace009408a8beb0716236438b86a500f6443413c88f103de0b1c15d82c906560a9c43988e9120a0d542d980af05ea322a89ec08f1bfe25ca595c08f0e5600948e0838b0e2e1a9403d811f16560dd425b81a70356059c6ee82cb1ac525ce4b98b1aa21b0dbc6514c359bba3c6c61a85a10c95440e23083f29ce71e24012900922ed25ce3958973165333ac58e4a79a20e358a4b9c20f22062c224b7c37504ed1cae047910d12de1cac1238d3b1ce51cae047896f076e44344b980431812443c107872b23822ca41dd8c7514d51cae047897312de0edc7128ce5045a083c88780431812153453c84d9077646143b4872b1aca31d45334a79811e25cc4b783b71c4a3394116820f0086443460480250c1a29e24b9c08f12de44344b98e738e0e470a4b9c3b7238608fc7268799009e3f241d881611c1925be047896f1a7638948868025041e25cc6a8496f811e25bc88683831ce6091c3838f5587ce106253cc54d19a23d543b4872b1aca04a453c4e73841e44340128d51163f009438a913c92e700942a6913d09b22c7c739807692df4434047897322f60edc4b791d1a21e344a4b7d17b076e25cc886808f12de1c1c02783b1048e30c48bb8854a2f7083c4b9910d011e45ec8d3cd3b234d45ee1078973221a023c8e882470e0e45ea8e8d10d12e6083c8d3c02522ee44f45884973a21a023c8e991d1041e25cc0478d3b221a00946a8d1c11aa125ce047910d23a6083c8d391d1004a260c123870721b625cc76a51a78706469a8e9c3b7078a0f1c4ba897f221f443c0859116a3a300941079008a34f015c8d351cfa2d61df439b8f14a21b023c107910d239737fc58d510d8c1a00942a68cb89f3f023c712910d03ca44148e58f9f174a47361dc8b929f3f00942a691cd1f3e29b28e6c02507723e7c53251cb973e0ee45c64f2b9e560e0c7d7cfaf12e1064e6c18193013547261ef8ccf00e2065420e50a9894a102a53bd1c7076e2ee41dd8a7721522e528e3cbb9079226128e2cbf3130931d66bd8c750719470e8e191c5077625c28e2c97f23870f241de8b8ea38313645944c2b8a02369c7c4859518ca30aa83dc6311229023e83d808f076e1074259820f0aa2009403b869b13f6466c58a51bd97c2375c58d51bb8c1a33428cccbb9130a3c7c5ca507b9612023c1e28b17011e0f1c1dc907b15fa3c7c4a5507b96122c6c1078025233227ea826c3ef1e77305c2374eef8b5218922c7c6310b1d36966d288449c6b08f403a456b8a9a15aa6c2c0391ddd023e0478d57841e1e2438ac4d9162d183e34a86a91e75023e107808e82070fec7ca8ee70119023e4fd808f236e2c7412c8e350206183c1b48b1b080e252c666869d2099183e28b8567004a18a430791bb1b0a250a081ce3503ca0f7c82e841d00de066c08181050216067c6c1822d20f61c5464e877d237a15342038d5711e6194c2b751bda122292a83dc567004a01cc1c584d50a8a15240e48e0517fe0a9419c8323045138d671a824104b241ec0a391bd0e2e1a948dfcccd129546f62c38517004a0e2c1c484d5085e252c666917918a603cc57e80d307a614047028540a0f7161c28b82590ace01cc4a58ccd18a62bf41e9907a9c6b4244522424183ca0f7c20e806f0206042c0cf82411b0520f61e98e348c1f2d7c28b860f1306333441e8c5307a62e4a8ddc60f10b946e6281859a98a7009462951b7841e27ec5849191804a46d2629c40118a545e66668d391c7d361611e8ccc981f1354607463b878a2c22047c08f0c762c5c1e283b7233a2c224bac9751a272e84580c3bb1709023e8c8863b22f2344c1078375096e46741ea8025160213641c5870d0e2e2f84352807b023e06ac0d3810500ca055c13c822d011e42445204b01a33a0f5425b8375004a36140328279045a01dc34d8be117d22c026c2c375004a06ac6c2811f02ae01ec34d8be118262c028dac3fb1da945e631d8d13041e45e48d9c02507f63cd458b51b180920f828d7c7170d4a083c666423d880e00e434d869f17c21a5c044808b047a016a120cd5d0481344e107863b1a26288a8d6c2d1023146ae397873317c21a5c79d5199847646628d3c3eb107518ee8c8863b234d46a621b8a6ca34f2c248d2c3df233918ee1ba919103ca) (ReplayFast.packedGroup 6 0x9403b869b17c21c648c88b8517d23da411684f704e619c42a143a183ca00ac81841b58b0a15fc605827b04ea15743388d3e81bf32444fd8055036a037c859802500ee1a6c4b88be10e322fa47b4822d09ee0a5c198c55b0b2d0a5e748898281bf06d44fd8055015642cc01291790d0e333434d8be10e321a7c34b8afd019300947c582b3007210041d08fe718262fa406e81b70662032414b8e4701bd095e14c8256836b32444fd80550e56258c4bc40c9856600e46a48089036a03224b1c02522f21a1c666869b0d3e1a5c388838b09aa3e2c15981cd0e32182c4b1838307c6464c5c249638b72333434d8be104b2375c5d2855b1aaa08b477f8dd88e570154395493f87da347a474c02b0b0a19c42a181c91c9d1b0e0f285c9843642e22c4c21b0b0a188c70e4339804a050c89281dc864b051c1b481aa85431b0c07d41dd8c2233ba0edc21b0c6505f626a8d5a82f315545f540cb999a00944748fd28193036c1988c5680ab082c02a40bb880a361202ac17900aa433c58b4055a0a227ec4a580550406009409d8e3b00ea135434d8c0b237901560bc820300aa02ec0648aa103ca0f7c13a827b06663202064c20320ba2b9a05dc05501762a140bc8b5b039a080c0128ae921c233e48598a0d0192444c4a1803900ba1a4c5a88be10e323da45f48589004a00e402e87230d2902ee02a80bb00aa2a1205dc1790406182c01280bb12c6283c5b28cf904ea2d8c11684051a92365c354838b0e4613542a5857e8177080c13d837506ba09d41169107004a2ba48598cf913e602ec26a838b0e1a2f840648d4912c10326200840516a502ee605858521be095a02ac17900aa02ec06581db0192051c101810506d206840d58b2704ee0cfc12b84190ab6302c78b83d518ba030c2ca40cb840642e4064ca91017700ac10181e5218a09ec1ab83631ab101560bc80550176051c54840bb82f2015405d89ff00aa080c01280c9039a032c49f8f8b0d2a1a4c3878be1071613546058dd71599032e1c1836904ee06f449181ef058e0a1c069911f0b9211042d5825709e2302a064c20321722a4205dc179164e015605d80c900aa047c0a380ca80ab032405d8203026205f402a80ca82fb080c85c80cb9c76080c12c84d51816009449d8e35152901560ee8054819302ec30581311a2607347328950817702ec0a389ea817705f43058a01040607744f5805586d242cc870827704ae0a8419f833900aa06840d38325063e03242598623019602ec22d89ed09be40ca4f6cefd1e0d05f6101817c82f327b473981789aa705647f74d5182b20232586c3d7075d05e64f681791aa22b9c6a98b0c9aaf0414015806f2362019a6a9cabb07f6080c0a3810506d206840d58157093a3eec3978be1011a08b413b4d51840607946a88b5707f62a7c0158025020a09d4033822d006e022c354869d0e1e01d41c4811f085e354a6a8c1e50406354485c8a8a9aa3079410180251aa242e40988e3b00ea135434e85850e6218846ab4d5183ca344e101860b21722af24f6c9ed1aa228324f6c17913da27fa64ccc99071527b6015820303ca344c4f6810500ce358413d4d13840607940bed0b913d505e66898ebd16ae00944f98e5512860fec012817902fa3f0a75ecd511ce729dc5844e5580ea1a74398906c82fb05f40c28d849aa3182c0918d511c75365e386871717c21a6472a4d139a262d5c4f98ae912860fec0558025007239cc1c58d970e1a1c5c5f086991a9202247e88f8a8c1f01d434e860e9ce7135410183fb1816444c8d58f1495d3182c57447939c7e0fec7dd808901e612743c94b278c162c9a689cd131af939567c58ebd1a91390601c8f8b07f63af40454d7d826238ea689c20309aa39040988d7d0b0a1824310802500ea1a743988d131516355e6ab8a969a27051c1b48d129afb182c0128b0f07f601d434e8d7c9c83182c0988d509afb183c4a84d13804a01d434e87311a2625544a48d5789523eea689c02500ea1a8460b869f0d2e1a6c5f08e3f1a2603cc0ab81a5093a11b26a8c02500ea1a8460b84d5040628042c286090c4227e450284a908d9344e01c8f9900ba08b40e682729923182c58c4c81805601ac72a806e98a70cdc2cc460b841e1e2438a8d1318a6182c107802519020e2c38b86a500f604d46a890cf1485320630581e51902023c26a8d511aae333c1ef8c909aaf344c5844d519a26182c6408043005643145844d138c16320410780252012324e69d8b1a9923152403782cb200d314e3058c811a76083c0478025152a40246298a8a9903355c30591b718a70f7c41d4beb804a468a595c36b04f52c7e0ab8c1294ef41b44b9cc931ec1253e78f89f6920b2f2413a460b9296390430548f186c609e202dc0dd00b523666eb8a748c172c5c107860b11e2106401280770d3e1a5c34d82590ace01cc1e98afd1a8e073440082290f162c6c46c82471a8a2c5404c827906c639aa478c60b004a083c03b878909aa1a7c34b869b0e322f8412c89fb007233040e688f10a8a13dc7b48afd1bae140458d48f1804a0f4c57e823d18a5182e3058d5691d301dc34e87310d362f841fd91791a9e06047dd460b8c162c2246cc0252319182e4a5820f004a402412c851700ee45b43058afc90e7023c557460b804a083c03b869d0e6221cc83791b7009e40241c188d919f6)))) (q (q (ReplayFast.packedGroup 6 0xeec4eb407180e226c2088cf5b136101c608881b9199e01c40b080430836065c157820304f607846b442af99ca08b41928ccf00e2339411f821b21720784651407180e2182c58c82cb19ca090c56681b908360b2c0158383219e33941218ccf00e634ec157918102e6054c14e80e11c350b2e667815700e21b1452242af897a0dac54881db0c4214ec6e98d8681f304fc07c41b982220abc165838303723e6c4ba91048ab343ec39741b9855e0e0c16581b907c2445c1b780630ab2080c13d468f84162b922accb09055e0e0c16581b907c234ec0218e250f32445c1b791110e0e08fc5ef815700c600942ac8a910f0e43c425c81ab023e29d403d85551c2115662ac870683730abc71282cb00e2009469d81e507ae1b0c381868f040606e413d872b036a13541c587110e6642a458a472b84164422347cce5055e1b0c2acc22d064b009415ecddf15c90abe1578110856b109c22b42af856a080c6728243059601c41c182af1f360f840f28d2704f604242ac88e8855f0abc15a8a8d00e204c415e8b09040601c40128d3b00ea1a7c34e87110e620c9458b90ad0c772114525432583ca09ec1b190f4857b06e431d8324855f0ad41018a8d19ca090c1658071004a0e0c69d82af1f360f8438181e51a4e09ec08488e909aa0e2c388873316123b1c20642af951a01c415784bb0d1e2a346728243059601c41c18d3b1d8e1cac1f080631522192415e8853149629343188a468e570f5c381897308191a3e15a8a8d19ca090c11f82cb00e20e0c02181b90c760c947cd802b07c2079403390cd229d18ee09a8e3b09aa1caa15ac2b5151a0b2c1c183e11f361a3c10d863a8d1f01cc091814d829a1f4215acce5048601c401281e5056a086c13d83630c76303c474463b80e604c40a787be856b18ec75b82cb07ae07945468ce5048608fc0388d3b1cfa0b4c03982591612048c0a687c31c761efc13687c5054a0ad426084ab0f950ad626a87bd0c9a177c2a187d30a2a0ad42d1879505221a3c1a887c095cf433473e463b9a7601c454682cb07ae1c0c31d8b08959b3adc73d4a9184362caa52ec4371461283e4b98f3893ff1df42c5497583ca0f82483c0e102e518ee7638c96859701c441d42bd994e1a743988f15163504466488071876e106431d8b1700e20edc0218bfd03ca01bc4838111043609ec1b18a0e8223241c1db81e500de03cc5fe8071004a0e0c69d8ce5048625d43cc8fc902ae0384088836305960af48c78549232a09ec2d285a109aa080c22b848709220b6c33d8323023e01ec35186a1193a1b5458489ff031212bc58e49ff957e39dc55e4907876e07940378bfd00e201cc4ff89070f3208a40708111058609ea51cc5a30ac9241e1db81e500de2ff40388907076e01c411f804303ca01bc5fe8d3b1a7a0b2c507c11101c202524ffc3b703ca01bc5fe807112ea1e647e480e102220b0c165827b0a9215dc1f98427091a115a483c043120d25d6584893387722bf2483c09b04f203841618110832710dc5324071876e236449988d9076e010c483807103260edc02188d9120e01c48888f3e920f0edc483496392ea0f1458049338a2e0f148e84907a21e25d246cc3b7083120f648489070a3e22aa3c9c2bb0f21183e0ac8c7f1fdd02d64228713182e18b421b86c5013e45540ab90190169015602a8b16815b01241ea83ae80ab02b4867805513f6183c6fb8a6d14ee28c2395c2031816444c3958ca70d3a1cc478a472b84162a7a307c9fb015a324402a8df70d860c948c88a4284fb0fd478e40c99e4e071c15240ad9bee27ec05680550192015449a89fb015a09f42acc4d51af909f61018c9100aa0c94605802504b209f45158a4b047a3bd213ed0b919f207345238f8b149643ec34940df99f22a32064c939004a01dc34f87110716135434b869b0e322f8434391791f1603240e680df107a299206fcbe111b102b613e89790ab209f401280df00ee1a7c388838b0d0e01543058259015a29b22acca1f04fb037c305825913f6252c01280770d3e1c441c58687019602b62dc80770d3e1a5c056869a81bf37dc06f427384e6095e14d825681bf09f4648805501be29b4307872b07f629dc51685588c1f183c395ca771265183e10183fb004a365c1c584d503b646ac7dd8a77095228e22acc0250c1d0e862ac872681bf05dc06f8a6d004a296449c81431fa635ba06fca6d06d205dc01283fb12723f4c8d580751f76047c23280df07110c961058a5884fb01544f441b984162d5a056d179007202b47c540f982862972056c0ad01f23bfa06fc0390e1a1c5c3888be10d321ccc3c9405580aa27ec06f83a104fa182c8558687004a01dc34f8711071616e434d871917c22e3c7b48be9037205e427d430b80920f54604427d84fa2e8453b8aba84fb0c945d08687085e009403b869b17ba041401583fb192e118c5ad872b04fa0c2a395d00f16b50c960828325174212741fd8c96874301540128c0f01be27ec64880550742009403b869b12fe2aec5f08bdd0276375c5db8c0b04362d6c338c15923590e8605583a119f2009403b869b17c225fc01c8df517590e865d080cb12fd037e06f90cf01be32444fd8055004a303c01283a10e5646445ab814300f61a6c0f28b850e323da427b854317c22fa411682790ce23a443aa8ba48e570e840f2821b0b0a) (q (ReplayFast.packedGroup 6 0x31fa7f9c00f00a630bc1cb423d8d362f846c5823c9fa7052c3b34fd18a9a44da7cfc36b0cf93e6e34e8c7e9d6b117422f83f10c723c5c2bf85950c3a3ad27c6c4ab20723e1e3988cdb0ec53d4e10f8f3f8c423c5a796c209045e367c5c490b09e3b42746d09070898b13142b485ed0e4d3c3675883f29d1704c46b7489385a2414c37d8306910b018c02a45c38b863a2a174c88505d2224c44682e1111d224e17982e711253c1e2528bb281c7038407180949dff04b44c94ba78942127c5d34ee98c9e20c276ec35510a52ece5d984a9173d134e2ae84d29b7b039c05f8dbc835b06b43544ecf807e0fd41e38ed121dd3b1625484129467083c0bc49a5812e0cfc04a4999933228cc4d24999826e04ec4cc4ebd89020fca73ec3c107ea3bda2f2c5c30bc9347e10390448dcb1b3c3728d1e9cf73c3484a4e73809e0ec24e4c4f71391395678a87311daa1b7c600c005180135261fd8d489c9f0f1c78a8ee71b1538d610381789c3b05247f94e1180c60312707c4e7079e0e5a705c21b1ea5149e29391b49bfb18841104dfb8796103a6f6c225100137ae398872f0d3a2f8466e4dd9845e203a663ccc708253716273857c9b2f3b3c1314d8580724012065c3c7019535f60148ce89ad30fd46cd4d61803e356e0e99014902f205c41082eb106135661db8c3a91c70bdc17288e29a9f0fec81c4d3f87f605646a78be10e5e40e269ec72f1fed34ee10581789a473b1434d48e9879e23a2689c02f1d190cc6123833099170b7c6458350912f225c17588929a031f0c3e082df0f8933fe10f807c9947027c72b4201804a082c03d82010d36002c5ee900e9927013c7e483b1085214148194c0f8796275a5f5cb091eca0fe481c4bab878e182a593c69b1ec12c3e30c8a0f8d0219f42ef863d0549274e22b85a91dd125d6266850e8f4b128c5d54325864a2a322c5c01d20110c962c58063161e1e94017832512ea0ffc4e9896092eb00bc7468c0e8f4b2c3c2c58063141e2c9c1db87a51f0e0ffc031897517d6324c2738980992700cc1cb4beb841e4232593cb2717d531fe098807498af083c8224a0f961e018c4a28b0f0f4a283c5878974981f018c4a84beb8f4a2c3e5f5858b005e3a341928b0f07822c9a5fecf150e623234668861315c92c3e5ab83ff13a62c3a5f5c3ff16120f0477b89b093ff27fc38f4b53805e0c922c5c58b15192b367b6915a8b172c2456680630b162d4c5f589451bc625425f5cbeb147e378c5244beb878200fc1ff8e390d2e1ccc7704bd587722e86255874896a72c241dc8b2787fe1dd68b28ee08b172c24566806316a6162c1e08ba08b17018c5668b09164e24d42c58774964f018c5a98b271743018c4a28b65988a30e45b1c21902a12d4e5a989350a9a0ffc772877496a70ee41ff9096964f00fc3ba8edd1c712c0e21790be960318242384acd9612018c4a589b107822a346fd8a44949b00fc796497580c624aa474c4e7072522e63be88b88f4b018c4bc479d80c6252a3c3c1271a451de601f83ff20e91d463098b6088ab1dec6e290f6873f18342b542cb8282184c23841f38c261e920f0c5cb0521024e67f818880e31d446fe40639926018c1658063012601c47cd8afc812707cc0158f9b0086444488280930f3a07846f6845480e3018c0f9807113aa018c0f980711572018c0f9804311d2422c0388bad073e0efc78a87310e5e1a7438c8d7300023bca1cfc8e9159a01c40318b0b03e73adc87a82991cf501c64748acd073e01c455983bf04dd01c6474839f159a010c845847300c63e6c69d84bb0ef207cc038477980c63e6c0218d3b219a1de423984bb02e601c414f85128ef32f5404d439f8086422c55d8473159a010c84580631f3634ec5d084a7073e0edc837858b9c1e1cc21cfc02b00d601a425d81f312ea0e7a137c5591e2501c627c8b09094e212a031c06304de01c48338af088eb11d42c5426f84de01c45b28af084df2c24580807100862bc40168097077e13e41ff804300c64444116823f17be37ac033816104de06a424e91010e6e1df48a6406380c63d6c3c3807116021de457a8f51160613e4526477991d23d4457e806311d230e41018b010a9a00a41ff84f919ca3fac11683b70b1a1ddc3bc86df0e3a2c9a580c787162d2bee27781b11c160ed2264c4c90aca16842764a4d8052010c69d8a4d01362d4c42c4a4d9a7608fc289885880c701c40318acd15e1018e4d88b01149a01c45b18afb07f2018c5b2cf5115f9018e0388a87147e2bd45768ca700c61a744b98a910e622be4257c4af08212bee5778f5115f52d8e3c38b09162e2a343c087310d3a329c5224b0193622c244748f510f0e2c5c5808afc96a707cc2898b2b80ce0a6c8034a4d91d22b34526820f13612b3601683db136929364748f510f0e010c58b8a4d159a26c2593c1fd001235ca566cf5100862b3404b4b01877e0fe476a80011f1a3b6c6b94acd845a2b34574c3bf15f92b361fc8acd22622902566c4f9239d29364d78a8b14862bec011813500f61a8c3be854d07fe13e4733858c92eb039422d497384162b82474c07115e11e1e038804321162bc2395c21b21a114ee0118a3e864b08648a442af828a33ca038c071055e0b2e6728dc1047e090c1358ae6855f0b2c03883b7055e3402165ca45199e055c36242af9b8209ac67241b99396) (ReplayFast.packedGroup 6 0x1ac0ef8bde931f0fec1fc898ea3e303dc3d851ef877a3f9a8f6c55507fe1cb272dc09f1cb547ae2a684070e5947a62a884f707f216323ddc12302b21eea581ce8116060a128f3c537083147961ef9036a2fb00841e48dd70d521aac387869722fa0e2a86ec04f21b9478e11d8f189a73093c04c4077803a34e403b517d8a363e2a81ec235080e40f269ccd3922f947861e390169ef73dec3b44c8fa26a323c8024cd98c2633628efc3cd187547765ec8fa8971308bc89a8b8904c9476e0a48c44a3b30fec764840e904f311461c81490445207e40f82df104d32be657800f079e369c2b18395072e10846b34e5d89d639728ebc48b1a59473e42788510c9e214a28fc51f10b526861ef83db0229201e3278806932b473c4d081371329474e09891d2a3ab04b44ca4f2d8aa23cb2517c127025a28ba8e9c127025a26428e8c02900f9473e09d813f145d472619a83331bbd182e1de860aa38f0fec8a951c3a0a226c2877c5cb162d3c260af8f48933704c4096899a9dff04b44cb4a47964a2c8c5798a471e122c2a6efc04301352f3e3ea87d70c9e1f4a5d9c22300f92d3e3e687d30a4a1ef254ec133024e2a72550c13316b1247e1058dde923b0cd40b948b5974e2eca2f5c0530bd522ce09881331dfd2286203854d21dd227e09f8a54907b18445a78b5c8a5304cc0938aa08a43148441e851d0a5222ca43fc8a1113e21fa28fc51f10b1148641e891f0a4222d22e5c5cb179e24728a4c04d01290ea6026823f013506fe1d48458837706fc0dd4b03876e2c0a6a0cf290769244e03789131a82452287cc5790c5141be2b183f28e9b41bc3a64e85826e3a12686c4b11a1933be3068ceea0c7122c2ca40bb82ba02ea5edc041077e2f6c8314fbf97c6391a710d0f91c7536de2008fbf229a11241f88db6866300847108ccc8187156c6a2824706623e0c04c8599018615f206cc041080203628e0c5e1185a16fc2be4d099dea04ec68451bd87f63b242084d4f87f605640448be10e5e353a8dbc3cf1ce511de1fd870d0e222f8438c873318263efc23b840c837706ec00c45fd8bfa190a8d8c4371ee946ae1e68970a34f0f243054ed98772182a645c3d9083102d609680b498a312ac76c8ee088b71e6404a804b08b50ac662882b10c2600bc7468b1898a32d4c5724aa985a22b822d9c5b31551311e21f8fce9237168462344cb899606c2458c5ab0b4e118242bccdb08d920961688b5c83670e0c0d985b3159513ce2d085a709e5207633a84bc89a306c42d585a709a2440a384c5ab0b4611022e5c5cb1162146445945cb8a4a147c48d45b39526136454342b1805e2d4c74680ab10ba31448d382b104b21c242d985bf0b962072384c6290c9a0aa42fb862b0b8e16fc412885706a20b7c62d87088563469c5a9802f1d1a314412c80ab0c52193441182b11036172c2d9c5f70c550ac615885b31915469e4168b53005e3a3431486730835044e02b8112a0c3052c83051a3853e0a640f44ebb80423aea72eceb11cb94656372874ca3273ac477e506d87f6183c836519189561dac8364f699d6215dc1f94d4d803a35347b4518f80660f6c84d83950b9a3ac421e8e5ca31b16642ca81c90a2146160198e89072d3ee60198e0e9c2f048c70b4edb80023cd2483cfc5120d34f67bd8d3c9c2f326c5934bdb9db63e52342ce1717b63ee20fbc68503ee0fba778c03f1de141ae1f886fea0c3087c8354fd798fe04c47eb48e585764182182c2bb05490c062978c2e85ff18443068b5c85df0bbc173830105fe2252177c2ef111a0c1447242ef85de0bb44484e9386020bbc4704c6d8b6631b4749518385c20bec17988e4a2f7391c7738ffca24f00b41e8804900d93b7e4a18ec783a62c5a090c15b0241398e0bb8ec6959312ac56443538392449a194c32906a536a622e8e628a77009429d40f1808a03c26afc0ed1b51153e2008d5e89b7136c2a74de7803e379a768c3c91da122e61ff8ede8e3f293427c88b90e3d45e62fe83f29f6b3ed482d8098a2ef0eec648516d886a13ea8adc43d1acd453e2e68444a29b010431c80d98b32165411684f701b145264898e1a9cb335147928d6282431804253812101ee396289ec4b116b11c2e024870a97cb00040028be493932724739460f8e62183c39751378062383a898c3cf0a8d24166b6804b048e44a4482435f9ada35141af5125995e003c7074ef187ea0f0477844ed8b5613b288fcc650499444e2ca8c651a59443e0189072a21b0ef437f51058b56168c22250fd985a41fc6bc50f780663f7a87ac3d308293a8e2038ea2a1df083c8d050e19f1231326d4c487189924561fd8f3500023c623a8c60d0ea102d601380b4922700446d448f5922623d43298914a1bf067c03750d1886e04fc7b98d7aa0cb333c0219064983704fc60d8d7aa19b13e42a683ff0b194316008801300d542f621b8a44a17726941274ee98e2a2c620d4c333067e06a247dd0bd11f63ba432b90baa1632cc421b8a4e9b2f08bc6cb90049ca704dc729509782be36d45ed8c12a11b12747ba508b8b2207244ba50759cd204ec742874d000241be3528ef29d9b42741e880491d9a3c72631c13518c6329a833c14123051d9610a822f0ec9417621083aea0a70edc7ed460f8d8e2f84307503380920ec4852806aa00f0094803501987b640da803c68b0d36))) (q (q (ReplayFast.packedGroup 6 0x12a43b54dad9b5a04622dbcc6d1f9d079e6728ea90052333c6a28cf302a22b9c0f38e6b09a216da90ac60505b147b624f846c91e3078c47850ed826634543868743202b0e2c2368e7b89aa3782372c55505a21b948f64e3f843a3bb2664c0210782015c20487310e5e1c3c38c838b212a0f8c0be41d787ea0f0485a8e4b21da3b3c73d9015098616e439981b70d2e075c1598fcc85430084150475f9f9e10bc8508583023e2c02150c3f521da3b441fa83c121da405485a8e4b1cf61cbc39985b9086e130c38c869709ba3cc47e6875f01ba0acc1504bf582ae36d211cc5a508c108de762834b1991036e30b8de8811300e41fd872f0e662f8434b808b01123e2c71f8239046e036c5fa52138aaa08c484cd0991ac948462e882bb051d368e0e0853118b930866d18c20a41f057c2028e438262390a72bc55d07e5346e88a8421072e00cc22245cd8b9a346a649ce7309fe324a1ccc42f073130fe1e28ec4986301042008e570006391212acc3f04a9072e1e38054838b07140e580188a43148461889029a5b34b48bc8646a3d32154292885a9f233e4426c89449a87426c6a1866c97db013c383822d23d20ed20d3c167034e047c5f64ff3879a0ebc7f983aca41b0f2c64f4783803a1e0a905cad304262b82904cfbf22d53c860208f20a40f10dc5394d0b853a342a549cabd01ee29ca524ca49152548160998b2c9493254435d8a48a3570ee459c517f9c2227ea738c0251ce13fae569874914752826118823b1411105e20b8fea822f048c08b4fcd80423f3246ac06311a9366610d8d9898e70aac639506580920eba783c3db2355105e83284169d270bec74945238c9a3c1a077c52301dd231e012838a8cdb0f6c46343378cda0cda38bc4270e2d153e00e854e847b007411e46f587963e9a0e8c1d10de94536200914ca2bb041c8ae4d1597ba345226dc54d09b544b6011917e9e0f10247834201825e080284fc01f213d1cee09e912c8de71cec3795203890e05ca629c33318a5475609891d4856f31bc2bf40ef856e03ba7dfcfbf047608c45034c3f853630fa900c5c10af947fe24e8c94a3fb081c03b4ed1807e3b426f9c2071be5392620087648303455472481811b6937ce6f98be6a3bb1c345f08e908c1f12ac30751a9839a03cc033517d886e3dfa8a7c1d30d4d04ae0a4807e816f04ac01380b6822f002c5ee8116a0df117c8374b0d80922c327cbc23b1f2d225e016845d1842453c1ca4895912e0b7c17b8894a1cb110c2164b8b87fa01040ae80891ca22e2a854c3c7218d045e0ac8116a12700e46e54469894211a2346c3f721510cd6346813d066940fe7a78c5d0b2940f609f8dc69fc312846e34b71a3522dc27dfcb37045e285a7bdc1d31fa93d1663683968c8319042cc4d71863a370a072c0e5037d33462028d9c984f085481e82350002309a516cfbf194d267e00f843707923d124c9c3cf1b4d1c161ff8d7088770b1c21d46f19ef63342346ca2d066a05044c84335866a04ec4c94335945a267a17ac52f20390a4e1c785cd0507108c22040af815e0bd4149828285530cd4199809885271bcc378868d0e0a0a4c07d428185520a026d0d0bf1a8744146d04cf18af6350a489c02b122506660cc8cf086ef0b0413883769f473e8c03c4eff80720fec81f48bf83a622fa4bdc1311dfd0cde240833686f32a345848d4f13f50c3e15c830f06f105be0b7897a9e9f16540e48598932704dc09e899297b308646e047578eae11f2307c3fb0c1e10424ffc55b0b291d9610a822f0eca1544002800103fa2f6480248d599ca06f4849488185d62202463c02d0729230e46188c6887706f421d48d3804a3f92468d0e508212316318840309f227fc52648c391a2231432788c291a3195c32988d0918f2354463865b11a531b67588c10855b0ab4636462d8e26305c0a08f4e816f027c21b88450e1a1c4c5ee862d182e02da720c3f507823b820f8c29f053207c238bc48d1fc1176619585d88d331c5c34c870d17c239023a3c43708d61d0c3a3868b0e22152c6e6838c9e07336c3918f0308d941ae30687b89f8f127c7e34e9d8e6a3c4a24ac70d20d612523b9c1e51aba0112357c54d07f6083c11d8797000a00048ee8e9c8d4b085473b87690ee62f843528c0700023f922c6cdd70d5e1df42aa823b080e45f42c64179840605e2879c69d21e5347e34e8d1ea3f711f4116862f0b3147e60169032a3ef1cbc5f090049f270fec1e38f928917109c2458460a28f304c7738780a02f074c1e59016a27f343c208449587721c3438884950e66127413e45f188ba0fca2dac4e50be21602262c5b509893c760128f1ca077074c81d5083934a05ca75dc0391d7533b61178cec80a7014c28583b0a0fb0f148414f7da27e3fd278ec6ff1ef91a9e01c8f8b0d4e301a695c551041a34aa6d9d09b098e3c72600c1730686166c3d0c599099a1442061c41b0832091c38380c28f0700fc83e805c8d230f641cb4665840e30047fa463580660e6c6d48e5c8beb0fac7e445f18c3616b22a9c7a10be21a442a986348bb719942fa4337866e34b22dbc33f1b6510ee19f9146850316dc17b82808163107c058843a86370c6c3c145c58b8a0afc14740ef8b62176a074c0ef01d147d62fe878d0b0147ce1e58f14a2170fe485141df83ca40c2022c1df008e011488541df80d2) (ReplayFast.packedGroup 6 0x24c471286e49263293c912849f167d0fa61f4893107ea45f44a84959886e392a4a8ce25014227a40508a730052028470e80810406254452c49318812125491280b7016a127c45a836d16b112560508a4487d30fa424a89308dcb1b9491280b7016a12a4596836d168d1b960508a5113ce38740408b2d240a080c372921d14a6487c5a346fd8142256c70e86fc892b10240628e1d014212524a8c2d124350fa605083e88fd73dc4789430798a21aa208cc15905a2049408c42a180e60e740be80a107ea0c1c15087eb126f15547728f148fd7387457b8aa91e4a0b4c41142a180e60e740be856702ee028415087ea915702dc51d4839816e2baa3f5ce1d09291bf649b80b71659125649a80b7128511de2ad8c1120de11746378dd10af90c1e18389fa886b21144f44307860e38a47208af6860f0c1c5228f9310890c1e1f48937060e477442243e99bb61aa47b78934860f24dc4ae8845092a11dc4ac41e78e1a2112050c073073a02841df83068143028469581e7164210d46208a8d0db20fa461c820315ca0fd47708d150e5d0fa636c8d1307ea31045468ee10e62336c50083e915c91b6610c814b214110d66898b5315ca0fd44a843e989561d8a0f3cb21014234c40f3843507d23f4c1118dc087d30fd4204839d07d2135436c8c41151a12ac770873119b61bf410190a102962cb43b18adc8dfb1cc46468bf715b91b663c08731191a44d458c4435886a0fd41578a8d19e6052c57a8f8d15c110d65698409073a0f940f6811510721fac0e98f9083cf2c8469580a11a620fd483081e70db231045468ee1086a1cba36cd06107ea10241ce83e918822a3477087310d8e1d9c08f86d9165a25047878adf18da167c56d46d987ea3b8439c86d70e6e1bb439886c709561bf40e98f0f1ab6000c36c8aeb18da397c5ac46fd92864514391894d0a963c320f3d06107ea1d9c0a28a8d1dc21cbc45586fd140e079c59646fd89561bf44fa48ab88120e740f683e515a625140e988aa9a572c848a38c4102b22a324a8cd2b15e902860508d3112a23ce42048e1107060e7408a8fb307c220e279cc0a1055e41b45464b219a622c5a4a8c0a1055e3d6c54683f51dc21cbc8369061086b254421a8b2c92a30abc54683f51dc241b425589fb0dfb33cc6e0811f0406062221acf5b13e2079e6e082031a2902866208a8d01420fd477087311b3601cc1ce817d151a0fd47708ed112a103f67898b20814300bc7468073073a31040be8a8d07ea3b8439887390dae1bf43638cdb1da212ac3b3811f20c202ac4a189410692079c89980a1086a081416880fc9c8339047898fbb09522bcc748d21f15f139063978be11bb62b4a704d06f202a189c27ec4fd1d5535fe8648f129a9f117c1f946e582661b92698c073073a145c183cc4102f9062639c86d70e6e1bb40c440fd81fa0c1a690c0f713d128563ce89fa92d728544b54c518d8e0462581cb0314e1298e25384d6869b34c45a3834d16590e8e329885e86ef47241bb417d82fa26c453183a3151a0fd458b83dd217e10bc2558127227d298e54683a318a2298a678c4f319e131460208d4e988f12ac8de4a638812298a0c4c02900863394667822d02ae09948d48188966b317c5734a63a2fe2bc250aca1500c62cd2249c3830e2a04541f2883887472a344a58b191c8235a43984325892e436424942979f9e311c6bf41e7869234820bec1e702fa3d6c4eb8a8d052e38b47ad89c4852f018c7ad83b91e721cbc14b855b0dfe263214bc0631eb63ce43978be1052e26da0bec1e702fa26c214bce91131105f614b8b1701d62a342048e3f07c605f4917896882fb0fd41dc8f3902fa0e8a14bcb17043a0fd45468297064a00c427390a1073630ec2c2811f085e0edc6284325864a298c4b44325843a30e4192429787ea2a34204838307723ce41f1872f17c248c40be8297126105f63998697007e0084704817ca4630e0c192522f81d6298e1e0906d13e90e8e836892e864b08742558409064a3a34041801b005e047c1d1896d1de2298a1d1c4ab07ea3ce4781873082fb1cc4397870f0e320e2c0be83a2a02b17dc60640eb843a03aa0f3c1e7136240545788e2d162d405658b9015076e0f0471b8968a02b2a341fa8ee10e62336c2558af10062139c1cd8683885e44ca0f3c68313622a345ea81e71993418452241e7962e2a3466481e71e721cbc2ad83b90dfe27ea664ca8d1e721cc43878cdb0ab60ee42558ae5199204f480a4cc98042252a341cb1719921a0c6be89b08d072a3479c872f07ea1a0c8158b448d073ce439b86ed16361a0c5724cc9951a3ce44a587330d2e0ee41c1803f004238246644d31869234c2728ce510e75303660683f298a318246284ef181ee3bc2916c68313e548ae10d8584a45300941e28ed48e0b010438252278436186c78b43578faa07843e04245848a09d413c8357045148662fb84609f0b1cbc7ff4705847615543824f4d8132012c1a181729a2f175c68b43879e9a0e1a78ccf851be90476117811c9a570efc6954ed78dee2b92695ced71a5538a67488ee71e29057e11a8f18823b0b440af8e290d521b1c36f9219023948961dc8748a4470504235c43708d5488664d872ea43f156c8a6521d8c2212a43b58fba80171b340058d8ca43708bc6ed86a90d8e1b7c8079219801607ea90bd10b0c22)) (q (ReplayFast.packedGroup 6 0x2aa6251847c94c302845844a5383da1f8a528cdd3140d28f62518b8a88571184268842b0031281e45884610b4a13c24f3c63f0c6e12f24f2c0a508c126a645883f292d7447c2cb42398bee08e4313495d93ea279435c892e92b7128c26b4959a40e2de24a8cedf165924c60218ce5199e00a4679824902a238940b080a989a2006421580a88f0b1e144a44899938a1ffe21b89968f3b00bc04047859d8e2b5a3c0cec713510e1e21b838683f30a7c62e8c6482371b1c34e81310e4631fc03c81f90006046a3b9c4bb0f9514560e285148b1708547d143b98772162a3acc2071ca9162e1df8b76895f42ec04b4435840e48a20ebcbe10e5e428a0dac55f1a9d028621a80a102621e12050c58b03ae12bc2ad81b501420efc58a8f130dfe1cba2c5c1d7095e156c0da80a1077e487c37f872f1d8a2c72257c0a1036a2f6c58d449b84063c0a0ebc0a107ea2c647ae8780836b285456c80a1077e0fd410381311f4505f626a88c6814302840be89b0834f12e4426417d82fa09640d38ed9004a075c0be81a707721e7402a41a7834e39f40be8b17034e2bc40da858b142a252c2558c5700820fd434d869d17c21c643988be9182612bc7fb822d02ae2c7424d8b1a8b17162c58a804122f5162e1e083e58aa2083c83c83dd8d3641121e0c9fd00c625320d3caf1034e05f412c8a8d162e0f741e083e51d150f764a581b507ba1d641d4c6af163506d64a58e2d1631069e578817d151a2c5c3b983f5073a28541e0801d0b1627ec58a8b191bfe059c86d8eb709ce2c6c1d4824317920a940da855506de080c8ff81a68ee728541e0877304061ffc58c8d7f0a9636fa3ffc20f0ee7285400e83c107ea127c64a458b841e1dcc50a858b239627ea3b9c3c114291d8603189fa8eb300b43b9473585a22b920becad9014226c40be83f5077200948c346cb9eda438a0bec17d15b1199630b86788a9f2c042be417d82fa2bc2226c69d0dbe19920becb17086a05f458d844d07ea2c64716894b078200748c3444d8ace0fd43ac86cb089a153c7128b14889b2c5c2a783dd21d21134522454f8a9e252a365c9fb19521d04354417d95b210d40be8af1162e0fd439a86cb1c5a1d66546908f16311cd61fa894b078200742a78b191dda080c76a417d82fa27ea365c02d07ba45822a7c3f507820074150449b8c721d642cd854f09ee360424d417d82fa2b6235ec14303b9113624f83f52005068e2ad8cf482fb2c5c0be81a315e238b42268b1882fb02844dd81a3014205f435e89d68d930db411046bd8142271471689d8873313541cc454f88ba359c5e241a3929610d40d1811f0f09068e21a801d07820fd473e8a8d03460f041fa87310e5e1ccc34e8be10d2e3d9a0d1c40d093a3e6c0d1444d87ea1d9221ac0a113610f9634e854e8543085476a417d80820fd46ce40a180e60e7405083bf02fa0fd415083e51bc62c648ed8ed68543028415083e587722bc2159c49f0ed63ffa150c0a1076e30ec039839d077e05f48ed8c390446139c58b41f7886a27d205dc0f7003e02ea0fac6931f9903760f681d30fe9028605082a101ba2d9406e82a107ca07d4018901107ea3b5a0fac03120220fd40fa809f03ed07d60508a7281bb0f9415080dd03ea2a3412c906d07ea3b8439880a1056612546cd896a83eb037415083e503ea00a480883f5089907d64a283f50ec200fc39a801f025a027c0fb814903ea1efa0fbc6bd1f4107d60fa8d070d921b2c0fb473587ea0864226ced715e90f96150821d18720a8406e873508123d6c1ce851707ca087474687ff00361d8404f83f5128a00fc22681f51a0d1d860508a3e8e6b0a8406e80a100e60e740be8a3f013e38cc08f83f50ec22fbc39a8af701d627d23b0ce1d15c91cd684b809f07ea2fbc90e8af31d222bda35ec6c71b3644ea150c2a115b1125600f84ab1de111361fa86cb0e6a103a150c2a1089911de2558a8c889b0fd48b38b1885430a8424a80dd08ee1e0439886c7013e36d40ab844d151a41b466789fa889b00a41f4844c88ef11dc0188d610f021cc43638cdb07ea027c391854b0d7a2a3425591330c0210bc4a68f0d1f9d1af61f4900f128511de6b0894485430a8456c43e9829233fa150c073073a05f406e82a1104e0fd48b38b78854312541f48073073a05f406e82a1006204b458b84e713f60e6c8ed842f01021af47e382030e623c5458a8ae5163611dc68a87428d7b027c363844da01e2b92150c09f00e60e740be82a1005233a457089f5201e38943658e9d15e50fa61fa8fa71bb50ace6cd8a6084fb488478942538052094a06ec073073a03740be8a8d01420fd42048ee117aa3b4449a906d00522794708825399d203ee0a8807e81bb09f41fa83e9004225641f483f500423cd401f817722de35a434a871b0e623eac02e8f31212a3c4c15981b701ba03ec35e876104a611321f4c3f522fa0fa405083f5126a00a437b901114791b96756870c87d302841f48567081203144f243e981420fd40208d9d147509f61f48495108a1c44399827d09521b921f4c3e900ae0e0c0508409073a110c1f18931086e04b405b889902922b92498c057070602845398ecf05410fa6050839d07d20e0c2218409126200a47ad901116ba02dc539493187060f8c41a843712711bf60208f188dcb02dc88480b487d30fa437e80a10052) (ReplayFast.packedGroup 6 0x1f7401089eb093e3c4c3b38731202e1c3c0fb49eb95b6405c4fe47dd947e2b4c4fa801f202d1d9e5968cc7147509f65a480cb0406257458b83cb0fba31043b389eb151e047c13e47dd962e12ac5158aa70fb9331e0a0899e94572c5c1e58ad315c23b1c663495d982208745288c0a870f25745438387145525768c8895c9997156c1f9821f1e2e188c80a850720c63e72606c55b07e611746064cb19962032a661c55b07e6117472e8c0a996300c46744c9581ee00e472945eb8ab6140488943ab98223d4c10f855b244e302c78b91130c46140428384f10b5a00c421185eb075642fa59ac55b07e641bc10e8b3497b70b443f445579822156c5ed84e70aad30a61e58cca97f32d1c099921c95eb30442ad8af51c0d02a60278c11188239646a2829d01512d26608804f0916038c1f58fc90e2e1e6259acc570b81068e2ad8c1108ba41bc0d186390b2a3d3c283824d0b5a0ccc30e92010cf12bd6280848b038e25aa2fac49f1961122e28089ff076a17fc24545c18afe1e3c88e447f9822038c2ad863913fe141c5fb861d0afa170433b847f0be92b9e0a08f42926314f4334827a8197032c58447f98ff21fec16f87fc8aaf155c2be46f58c12135491541d79d8e2b62072c3cb003a46d2065c0e3129626c45308afd01c6032c07281d70a1707b456c8ec70fe9039606590290a16039458b83cb1e26123e247873081cb127c1fb8e07224a140411689f513fe03946a4450b962a142c814801d13f60fec58e84a90a6304c479e450b834608b481489fb1a921aa4247c69d1d15075e8928af08197123c1e3801d01960fdc24f85311929032e28580cb03ae2c5c4fd901315b1075e7038501045a27fc31c89fb163a0fec0eb8d4881970f1c6fb8adb13fa081c065450b8a162c5c2988707045a30a456c450b8a0227fc58a86390a1614c61038ad88a170f1c666869d163a1cc4762448f878e14c428b855b01c640a44fd83fb0dea352411685970a16123c01c83c7003a0cc42938e028a632c5c86b8054891f080c86a44798bee15f221ac1311985039631786ad17c21d4c39784791e2611241db8da681c72c24072804300c610d40148cf3199e33947548531182224c40a2824901c62b9c5e58e6d0582120c2478f1b15b22a3457a8b1c886b34ac78f8b1701ca2cd45a483c513622fe478f8b171c4a2c541fb843497f32fe45464b499ac235a47148d0f026212ac5a4903515e5343e4d690711c36049c2178d0f136535a6543899d20e2386c098842f1a1e2a3a6b0ce25199e3d445798157135a0fdc24f820702623cf40018ff897f343cc7b04b3580c62b62298cce5049224c4754802900862b9c59a8eb70a612d2670d8b489797420c04a4b499ad22f2a54ecf1f17f103960728b0894ef049c0ac840509461b448a247dd878a27c44fe89f307ee129c3ee40e581ca27ea3eec15b0fb91b4636986d10d8e2f847bc47dd9f9644e2072ca9d14ee34ac02480e51b7635fc5a4855b07e612ac0ac906d076e0ebc23f848d0fb92d2678f83830ab60fcc014804914a235842558f5b0a52376c5ac8b49069208bc8064ddb8956326c3a18de108d935fe6dd8aa71539358610f8d60954f0f148364a9d9a5629dc54e8aa7142535862ad83f3189f29442c185f70bd52a760728d2b14ee183c54e4aad88fa08b43178ec2954f00a46ed8c4e953b00a46b08029153a33fc08f8f531ad22a9c6bf8aac953b00a454e8d619bb62a9254ecc4f153a2a9c64d8f84989f156c1f98f5b1e3e012483883d1084635841d74a7793f6313c6dd8d2b1e3e26c453b8e55878a2c5a720c4cf0769313e6958c4f1c532bc470dc02d1bb70f447a24c4f9a56313c5784dbb81ca2a326b4cf1f009241c484e83d109c60ebc02984210b9a489c6ad4bcb8092156c0169071213a0f441f984eb075e108c22284291796115c0a9829d1c35313e024907107a20ebc6278dba9a9f12b40ac8f48998f331c7f84b6b95aa081457140f180563d8c07846fb9f02258c5b540e59ad200a4679811f07d23d6c6958f1f1a9e03945848b1715e20f1457289fb243a2c72072c55b07e63c7c0248ddb08ba12d40d186390df63d7c4ff818f01ca12626edc55b07e629442be86170bd710ac23084270bd535a65848d6913f535de09f8c7c9ad326c46958d691e3e2c5c1fd8d770d7d371645a81a69b7f050c79e4d91804a0f148da4d699ad22bc26c0c717076935fe1fd84a519363e926bac2210b0935a66a78d2a9ac3014c6adcc4f224e07ac14e84569a1f127c6878ffe9a9f427483883d100920ebc27185cd18120e02698ca61170934ae5308afc97f30f446dd8d7500a62fe2628c55b07e631b462840e38086269414e80e303d6364268ac22f1a270b441844c7d89423d0a37dc4b50ab633d431c89ff039206a41264309840a04cc18491890df5315e2ad8eb507e5191e6e981f90c8e40fa628c45d07363f642be41bb837607aa5c5c40100822e2a380c033160117e60ee8701061114c62ad83f3085617e42ff857d0a621652606d06f18de302a2cfcc7d0b3d155e2ab8d7882d305a467b45578bee3be21d0c55707412fde8378c0c97df0d3c256818a926324c41294bdb89ce3f3c2118bda926300a41f4893118212f6e2738dc51fb23f3a5eacf4103412f160a48e32971705646d64b21877637da580cef907352bd61a784ad11ed))))) (q (q (q (ReplayFast.packedGroup 6 0x290a139c55704e60da4054878d0fb91ff657b89f51bae2512139c3690436155c05482728aaf02a43fe8467187a155a3fec47f0152178c45a852b897214aa11cc23907e51f063c6848a85cf1f043e182e70f7d1fee00e802512cd1fe63fc801d004a257c90b896c8ff312a46e347f18416277a139cc6b04e631523eec8b509723b7212fc7f5105a097c40742f785ee2172320c235101d178e3248643053216842f142f7905a0bdc40d424b849619021c3c6db070d16f60938b8a8a43145c29040af830602ba159c563056516d62de8c72814f117405345b189be16d20c0c02703010aae1048b8883a316c40e840af855602ba3d2c3c512291e76326883c816316f40584785871e47e22d9cdb3204106ce0d985b28ebf1c5457844518266054c68040a7814e114237dc20b067119960de859a8cbf050c6e346558b46169c31340bd817a0552327c55b17ed187640188071009181e37d896316cd07ee62981fa8b83170456484a1095a2ad2300ca5d154917ae635848a8b832b243d28ab686ab19541aa8edd0cbe21822ccc4a116e5096e40087f504b6203a2abc85b10be193c42e452b9232245c32988f68a170a642f343a385d22cb2177c2ef16ad0be6416882305ca2172176c82d07462172170c2e10a160be417688208a171fec17187fc85c31f0c3df82e10f89122e416885b0cae217a028c051003111fe42e885b0cb620b2207c2670ff10eae1038d90870f2f4c82a82d2869b2254446889105ca223a1a1c3431a590bbe1778b5a8613009463b42ef878a2d32159c45f0c0d09f63328de90cf1099e13382e71f81099e40a82f3104108de8f487f483f73d3c126859883ef205c0d1c8e3103d04860998b56823b0d0c19f859881d70bbc44588811105038e36b8cac8197032c45e8e9311ce0b9c47640cb868a460c45e40a9815234c40658c1101d6038c10f8f530241038e075850b01963044075850113fe17fc2ad912501c608746058f170b8219a42a38f0104f503ae07180a912f203ac58b80a901963d4c5899061148638745458137095a267c6588aee81d702a407580e30f0a07b46088b57242a2f6a075c0a9019603ac4fc811d20c23d4c5e28a4316262a2c07b84ad1cb50476065821d1e2e17dc6058c11166a378c50340dd840a0472054c0cb01c629840549061043e03744a38a41003e068c58b8c0b181a3bb426a8aff21522bb20d1cf53160e12a48308a41043e156c1e58ec50e62336c363870f108a2bb4018875f07d231b4546860115fd037606580a91ea6087c60880dd024330342f540dd819602a483080e3162e0374090892f126a0fec6748031128a0f148be412181ba2c5c06580a91ea6418407183cb024233a400d80310796068c3ee87110e6630fc20783fb1409068e3ee83cb03ee211480b8a3a8243087c8308bc518163c5c1d58cc319961354304800f19fe047c1c340dd81c6252c06580eb0152387458b83cb1ea6304410f906101c6156c13e841301ba1cdc8378cb108ba1a2486e8feb09ee141c763852b0b5a1354311858281bb032c0548f531c3a12fc07580e303da418406e8ec71ea609f43f840dd95b628ec0908a828153032c0718a610ab602a44a38ae301ba07ec4fb81a315aa08dc57f906f07e61174637822f05a215f41848e090c3a2c1a11bc03907f647dc24f8f131f860edc71b8aec834738fc7d881a283f72b8c2ad8c1101d62dac11b906f08ba31bc2be8e090b4618742ab8b0715da12a40fd423781d62dac6088ae30ab62bfc24f88b10aae2bb40fdc3c7004243b206eca610152038c4a380cb162e0f2c06e89f707f600e40d1904115a9068e10e8b351e2e2bfc304849f1e261cc466d8efb1c6503764a38b1701d6037456a40a9819602a459a850b019602a459a80e303f608dc4a1892f1282068c68a8954846f2c5c1e581fb019602a459a823704ce3b1c6088b350796099c22e906f03460acc23f82050699099e62b8266846f2c5c1e582030346099c763848b046e2c72245ceff13e50d361e5847f046e28141a68af888ff27cc570834d8042405a133cb2d17f227c20fdc0cb01522cd460880e31c9a4854133837d03f625544a18941069620ba159ce89181507ee05480cb1c9a099c2ad906f18222cd490a81fb0b8109f625484ab152d099e0658c1108ba41bc2ad863908fe16540188e890a0e0a5c62841fb84062c5c1e581fb1d8e099c5428237152d099e255834d185107ee1be8b2d15060d3441740a98196038c13e894d0152122c2858931125d02a6071827d015224bc4a6849f1286032c49889411ffe1cc466d81fb0f3a30e449a9223128907ee7ff872f17c21cdc37687310dbe0fdc101822f200a099c00481fb05c60b941594931843a38cc78b811f0c1247b464d87428153038c13e894301c6032c0758941129a24ec01880a9126124ee0718b17019603ac4a08fff0e621c3c4a283c5108a24d4620893194c624ea13ec0cb182209f428085eb13fe142c10e8c0b1e2e24c42a3450b95ea122e608804f091509f613e80cb1872032c10e80e30a151d9e11789fc84fb09f4065895d162e0f2c3b3879d13d51d9e13e80e3019625740f68b1714561d9c7638a8f15c208143f14a8f87960084547849f16292a3e2ad8dcd19311d9e5698adb093e1d9a515c04f019630442ad802f189d09f65a480cb12ba2c5c1e5827d13d7) (q (ReplayFast.packedGroup 6 0x2f341d988bb0546356a06bc0d713aa035c36585310152178c4ed453193a2035e584853101ae028457e804307ae456206bc5311612035c3654463968a127c88040d78152371406b844311ce3fec420853b23aa1f4479e81550c42118c42e48e78e8e239a476c88116f514c656c86cb015214c447648e7975a239c53748ed944222045d8453195e214c4584474787ee127c8018a448a6300941fb849f0a611c26101874681af010c015810521d2349c1f087070f3226940de8161060a0dcc61a900101a6035c3848bcd0769220611a84070aaa081c22687970d522202475cf6b2159227e0a1889e91cf0f146fb40799a4601e2472c785118d238e4638b3c91bf0514082891291af46ac59848d1a0162d02467c1470355233654c895701ee293a463c0a116710efe1df8b38905f0fdc41748bd81ee297a45bc3b709ee39ca44ac53503d922468de8a128bd73efc2f545279426297c5bd86a5184e197c011852716ed223e01091e0911b03144fd488b814227da441c65f177d08ae1158f8f1001076620281250da244e2004cc8f0ed200240ec48818002301a430c04907ae30242219207108121368de8a10907b192478f8a16905f3b6c8bd481f908234f46944817880a1544104822f1b1a002466845c18b82362a40ac0a11381201e34d86a12336305c2b4846e900b02845c84803976a0f2c4c046cb8d962c623fec0a115f91b2e5848b150aa21b2a3fdc0a113951fe66578c2a88b739e422d47f18842419206bc4291a06035a3eec85510b6146442c47c1805a42fc8828c2089db16942764785a0e2427454e8784833347240cc477f803a3f723a7c4050ec918b621b862d10891c3e1fd91708df70efc5c646bd8e2a457a346c3fb0ec9198e1e7850121c2264a330c3810b99197e61381cd046a085435284d50a8a13dc8b587770efe1a743588cdc8cb7028459d464980520f5c74d464381422e32308c2151bd917f625d85f5109917e607b87b48bd7094445b45c18d6247aa2abc2130c262332292cfb91fb223a225fd09d0f0a41c2252d1491ac511ae275857c87df446c6b141a78c9a12940d343c1880e39fa17dc12708d639bc6f84255811219342e084bf1099077603d90fb0d3504e62fe86430bfe0fca090c1391add02260908b0b024202a40ee808916462d641188d12811302a4044812103ba2d641f785250c9a12a40548b5905f602141e08c4104a90f061fc83c113790bee5a589df00c6310417d45259ff62dfc2548611026611b4815874287df2d6455083ef042201e434e873122162ec21f7cb5907de080403984a90c221fc489143ef95422d6459980630c221fe20eec1211c3a07744ea43c180c624b42aa83c7204d07760ee83f9024215548038af284ab2b6c52383c70781077609080a91645048612a81210806484a0b2c44d0eed04860b28b3d02ca09542928b570242155420183ef182e0772292c4031c1608b42aa90988697086c53c4339a22e086c883416581121934054852506961924233878d20b60ce40b28cfb1e5e0f8c79589091216196c479452581121934054834b0c92416c0b28cfb01422bb21a5d0cb04a90ce6324905b02ca377a12ac47f04aa02a419c8aeb05a204cc10285f8867302a412a84a507ee2bdc70e89db004a234212ac0a904aa2e92179c3c7192d0956044825501522bdc56f82f313b6018c6208e33023e1492179c06307ee1294179896522420ce2179c48f1f85095604480a904aa2d1470e864d0152086c1b48e0b04f6416c1798517078a1a34398870f13b6193446384d50bd61612179c21b162e02848839117160909560548af681130bcc58582f3011219842ab865f0c62282432680a91c3a2d5c1a5866320b6095447e466391be119c46b466185e6155c32f866113f238d44d7466185e62bba32fc08905e62b5a2abc47f05e70bcc4fe8557015202241798bb1046a1666128880e8aaf02241798b3e8a47113439842f38bc609ca044c08918820bcc5858aef0942155a179c0890c9a02a410e91f51c6631047ad8bc505e50bee4c38a7d078e02da179c11f0c9a2b9429182f3129a0f1c52342f3823e129429286311232233c0ce88fd05e60bec493452592a6292c1e38c7c8a47485c57b447f81522e92139c0a91635022604489af01122e7c044847f04e61bec5ab447f95de022604480a90a4611fa179c8cf04f60bcc47e447f88fe275486589da8a470224054827308fe148c5ac8bb107f22bcc01284a91b7d148e8658b1a88ff193423386430f1a416c6c185a108fe322413c427381121934361827285e70bcc47288ea811302a40448b1112922c2c4fc81cb880615547608dd68113149429185170b3209640e58989125226cc01083c701123ffa0e5c1cb129a178e2aa86ca8b3302a44db81cb12a514ae01c823b1f51149605484a91ff610443978be10ff9148e32682730a560d142cc80a90a46178c58b83c508261cc439b87330d3a1c3c3a786970cbe26244d58929136e26cc0108f8b215e18c430885250cc1197e5f386b3118e080c26a85850c12198c0a18b590c622baa295c64d04e614ac2cccb570b32252458589af0042050c3088fe08b33270c2cc86110ff6197a295c64d015214ac3e0847e8bc7148c7fd84110e62336c5708af30d7a26b2295c0a90c9a178c291852b0c9a417a295c64d0a55155e58589f91e12) (ReplayFast.packedGroup 6 0x3c7c4fd865f1635040e584907d1c220efa036cfe30719011609f860d1af63cec350400b80da0114584800b1c4a1e1444540db8dee2832036c04500da2394584406d80162c2403680450f0a389405080db0152094440782351609036e1fd80a123b62d4437b8b90808b002c7128045145201145be800b161201b40228c41168e389406d80a901f309446ec40db888608ac06d8149177a1af43e888411e3e119440f40db8c522ef43a8885c808b01b40058e25008a0abc06d80f9034a05a207cc0db0016084c58440db80da00a402280a90016389412882af07d203e40d2810b076e036c7df880e81b709446ec80da81f301b415780f91611036e4558b2c808b002c25a806d0052389408180db14260114081800b1c4a467c03683610285036e081806d00160d8471280db02d3042c1db8a13028727a405b80b506da283206dc10300da002c1b08b091c4a0f8406d8443142634bc4804103801612d40368029020601140a1806d00160d8485884431081050e005806d0206042c1db83611612110c42091d912b1042e0248029203e3ddc035810b038207aa081cb0900da002c1b080f988860284420819316d1036e1dc814280db002c07c806d13ba02a47128a29168e22045df406d961203e405480db097e01b446340db80da2c2407c800b1c4a231c0d289bb1416413c7ca87310d3a1afc598406d81f202a403684bf161202844e58b0901f202a403680db014209f45c940db9c5a12fc5748b1680db002c58480f90152036c0368e25131e24dc4ed406d81b6002c07c8b0902d20694054806d0205036e00580f9161205a40d280db225e271206dc16901f202a458480db0015069625a83d0820738940818309096a3e54398869d16f608d40af8deb0002080c03a811f113e18841b683271c2a1a02081ce25004a040c51383f9201242d4101821109aa18cc5064103804a12d41fd81a5046a3c5480490b502061cc410184d502ae1a7477e85850d66125c3349172834b0fec01291b5216a080c10884d50b0a18845af40db809212d471283b7203e0ebc229844f01b606945098359878a288a0d2c88116f60f145db406d82d2002c58480f9015201b471281a50613289c13ec3f90eb106960d28f1502be1cc40008f9a834b2bdc0128f951f361cc2036c1050056012400580f9076e407c03683af0382114c2278373034a1c2c27f853504f906960058049076e0ebc22980f9203e00ac082806d03820dcc05490a5096a38945e68f1b0b46124468d81a5028e0bbc1088221119623241c285ea82d32c2405089cb1612028407c80a9001638940b48a1907f61d642f14169814202a471281691102467c5084169a39a2db20a1ca11078a286a07cc0f9168603e40a18b09001626ec5a38e251416231c184816906b10c267128a0b06120d663578b448613231c71285871416293c59891c711a103e658c8b0901f2002c18487fb13ba05a425f43099612002c712868d1452002c584814301f21a34712821302d232ec27b89e9144e0fe40118f7c842702847128a1881f3050c584800b04262ef44ac8b7913b212d407c836d100a01245398df7076e0f141d783b10aae2ed207cc0f916ba08440508e250a760c2428b8b91144a34ec31e42139612002c712835913ba02841098b7d0142015c83e846323320f5c4418a2886b3002c25a8143161238941ac836d0a0e27143fd898d132e0fec21b91531efe275c1db85728a0f0db400584b5161238941cc858b009208541b68e2514be284c01191b5076e407c1d785270a0e113c30c8d1c8b170e6423183d70ae72c3480f855788a6113c28284ff161d118e83e83bf8d1a288a1ccc0a10d1a28621acc14308860d644e2815511661ffc44d4359842a055445985fa8287050c56c42a186ca0d64152422b81422e520a1c00b02862c7425a83be8427273c50e8b6f07f6009465582a08287050c5de86290aae2d820a1cb090456002c0a18105100a32ec8938169214a42720a1cb090456002c0a189bf0426184c3fd81690de2276a0a1cb09001608ac082814308c6449c0e68e25141a309c0b48b5e8287184c8218143196e1a8c35083ed193a305c2c5846f0ae60edc1cc422b95ca002c584822b13b238941088b79014214ec4308b908c7b0edc80f8bbb0a022ed229dcbb51b2228921b0c4b5020a05140d5836d0a7501161eb9031008a407c31e83610a6a19fa29dc029028a2eca1e8c3d7161a407c229844f01b713fc282837301b6283a13ec63d04f905a625a83d10a76014c0828bdf112e05a229dcf1f0c72012425a83d1224e0ebc0298f1b08a60dca1dfc36d01af0414467400b8d9602a406b8cf3005205240408203077e2b6458d83f900162b92298d0f114ea2964005c5550462002a231c0a116a10efe56b86cb0152035c679814916ae0abc5d28a6d013e1b3206bc6cb0152035c25f83bf0ff627441dfcb090d96035c71680a90df614c429d87030cb62d041df8463149e127c09f873100463c0c34e8f048a631b2c06b80a9020a14c458488e30df702843f886fb0a762e3237dc0a11c5a02a408285310e062e5c5cd86fb0eb11fc605083f70fe214ec24f84110e621a747998a648fe30fdc05481050a62127c2088731089a178e0508b048a770f44838909d09d61fc4222450da03a1434882839a8a6338b41e89071213a449c024843d09c6))) (q (q (ReplayFast.packedGroup 6 0x2ebc539849f00e1046e7269117009e1c1c14d829d08120ce47948afb1ce600641db839103b622d4206811b0e610a067268587009e444488b829d08ae16a432585ab0b4a1e6438b84290e0e0a6c1b4840913b20ce41f98c0f1e522bec2a58e7300320e440ed88b509721784425884f10920d5456685191781027614d829d009e0274068cfc9076a0f3c794908b135102f617485790699027601980d080a302742048beb0f32055c02880bc81b73f241da83cf09dd014602785870812393488b911106de0b4c0ea8b59154201440aa80da83ab3ffc39b872f0efa1ca45f68449050101467268b591542014205ecae503aa268a04ec0bd013a1e640ab832d05ce0d5c4ec8abd197e29ca1abc3cf1f9203b4739850511d203ac21081e31cd6115a196c3f922c90b9e8f98a7113ae2aec25580f718c50b8615180ed076a143c0f5c975135103ae1e788e909ce170c2a4409d817a013c01981530bae02741e78e0f1ce62d742828c930f320cec73584cf00320e54060822905d203ac1b88628813b02f42eb81530066013c2c381eb0f32055c19d82e1003202741738b5d10060cb44d3820b1ff10cb61fc877485cf013c01980190bae054c31a80c115ca1c1c228826d05cd0b8619d804f09de0ed438b82df104a1f0a16fc1b50c6a395c77c41eb8bae054c20485f50ee502f6027911105a6445c1b780bd1166055457280db8f8a1f0c16f82e506ad02f62c380bd02662b9205ed11708122b94028c107009e4444169836f05360a7472680330f32013c02880bd0032133c8db8afa817b02f46de840f03ee08a42bd8d7880a31f0c17081ab0f8a08a425c82e50faa15e430b842b07e500f63fe837700a2036c16e91db0db227bc1fc90390e62336c2559133085e42fc1e78a23007a27a206dc37700a20fe46f180db140101461bb87fd0b0e07ac19683cf187642fc27484e100a21b642b3835d870211142b2842307e501460f5805106a300e4204837880a30f3c61d84e109d242fc2b3803118820144572432d86ee0cb48ed86d900720e641a891e2865b1ff41bb81eb065a0fe41b08398865b30e462082030ace2ff41db832c86a30f2c58141eb83d644dc58c41eb86ba0fe46f1880303d60d4477041eb83d62b2a1ccc1eb15750d7601891db1bc631045ae8399079e30ec85f84e909c2014614883810b9a111431582d91c5e10940fb84cb06ba0dbc028414d866a05321dfc43d1b510dde4d8837713f600741fc855504761a3c3cb437786ee26c41d5c3f9003a462c756869a86ef0ddc1d589d703d626321dcc92318cd0eae1bb83f90732288c2478dfa87330fe42958be1162e1cbc6fd43778ffa2c641b6c3cf11d2383c273800f20ba16221b0d03906a31cbc5f0852a865b368461d406180c22c6a085ce73009e00c485f807f099e042c3cc406180c240a43fe42afa0520284204836c85030fdc24f847a842717dc27a8c491f9d018657889fb00c22c6a072c6f716bd018620480a91632018405080e515fa2c5c140821280c301844d84281879e264c2808453089e32bc2ca8c650c7e2f246b3854484270f3c89887f8831b084c3b1406180c2378c58c8031202227ec1fd8ed6816727dc1fa80da80c301841b084ab065a0fec8368e7f076e1aa485f8cdb0d0501860308d3f15190186513806113de028450c830914460abc4f486d9141901860308a8d092a2862030c30913de288c07b84ab013e04b400f920d0e621ce466d80610d8e1b5c3c3846d0166341c0c6828118b60d421b6c0a917210d8655f840901522af2196ca27081202a45124309879e30ec27090bf1326198c83785cc855f12ac7c3920c84fb08747468083005e0542115c3f90aaa3b04295403d826e00f2109c2d1232908461fd86f683ab153465b403d81ee12ac8f983cb0e621ccc39c80610d2e1b5c6f38e3900be2fc40c68439000e00f401d81d5065a1bbc84f40e5841e03920f5cdd71dce47ca0d8c60507e5066602183770332019a0d3c0431d4e33946798253049e341469381c301710696756869b2091042e6de801882071ac458f40f982623dcc35f40d18852115c00c85ab03610226713828301a1002e56c800b0216040c05484be8017002c0d281030112389405481a7005233a41578081040603e4509844301f2289c1288531086e08c446d41a7820602a40058089163626c4712888113f5069600581a50206022471280a9034e0abc1288a0908862dc446d41a78206002c0448e25034a27444408a1e834b11fc081410b82162ce40508b3d0217042c0d28e250016069c7128642834b0694445810a834b040c0548085021602845c982350349042e085800b0c9a287c7128dc4834b02a42cc410b810a040c05482510215064e24d86a88217190458841039632040c413810a82d333543b5840a82171b7456c410395b22c64584800b0206042c0b4810b0c9a284c71288b50972064c0a48cf2832719343ce8629122d05a6042816903263c7c08a875f10a9064e7df859882d3028404284a91099042e01486bd0ffa012478f83d7181220ec2218841070a40cc42a410382062d0c0818b31020626ec7088b090216282a0a1c4d91931042e050870f167228cc468410382062de40818b0913b23844512810b1c2228940508b911e3e22045dd410b87562ed2081c1030c222712081c9b11c222c24081839907ae) (ReplayFast.packedGroup 6 0x1740038fef17ea28da0b5c16b02da06d402782df0c6a3be424683b509ee133c284852d00320a942ea80c10599058689b8ec7081202a40c68e4d05c21ccc34b805f0e62336c10190a1023e0584179c3611529058616f8635077e10fc758842f1ba20582170cc9f157d0ae612180e3007a072438391371d8e08b461c83f904063da46ac914a8393090c10680e3007a1c1c0e48731089a26c20e4c1b5081202a4027825922163c547fb83b7093a39cc7e481c9089e093c72e918521860ccc1c985c31fb219ec58e423f87f208fc3ac401f803e1a9a12ac01d236a095215ac2591d8e0abe0f687f482bf00e4607815f13b5095600e81b12012289a121c0e315e108f62808da71f12115a071c94b04aa038c1e391d9047a02845c8802101c6095480b823d176a08f4121802101c609545dd8f931fda0f1c1c585b9202e140444781cf09f62162137c2f313dd0956071823d081209644464243929610240718259047a031472789fa847f0edc4e4423d929608341e383f9126d08ae1039008841b102413941db828e041c1438f471abe034a0b3c8eb00a9050e11e86b2823b09fc5e540e381c62b6208dc2431e4503f6168820d127d038e11580e3055e038c05080fd045600f41e38409023604740a18a8d0e062e84770872f02ce3a34017833921f6299a0b3c0a102ce2e720a1c11b078e050c746802f03b60fe41fb839083b70874041811f0e0e08fc02789a50f3205cc07683af076a17d418082b48287046c1e381db04aa09bc0a1425582360952137c37117423b842ac8a7a84ab00bc1bc411d881200f407e822b01c6046c08e870304de02842048703173a2e6c10e8e33023e0952137c0a1078e059c10e8e33023e2bfc12ac021078e127c86384d50569059e050826f1731047607e822b0812445c1b7829d009e444401e80e302360e0c08e80e31631047610e908705c1046e05083c70706102408d811d151a059c13e8b9d22a21dd20b3ca8d17422d4c19c90f10ee9050e54086bb15a104760278eb908120e0c1e3811b023a0d8c5a982190e0e08fc0a190dd185e3ca42d585891491050e02789a51d6e421a08ec27d1631046e7268eeb02ce0f8c221800f106a3a344ac40e381fa08ac01e8255078e40a4204811b01c635b402580371a96091c0508021078e05cc48e811d04f2152c0e6805d0d2a3db457f411ba05237fc1cc40e39ada012c00780131a96055c81480a1078e3b4c0b68a8d08ee2e840a180e314d215445a9811b16a9038e6a28247054a2f2413c835f057223c41a28477151a02841bd80e305f2295a071c0cf01aa047c21780e303150e662b3849287232b1c5d08a7c86f3013c3cc8bcb01da39046d8425584aa00f219cc0a1151a2e8453542f98aa2046a0b3ceeb001e436c1218167028a4574252422b845627ea0a1c021078e050a115c22b06720be21b8ca350fd62b1219cc0fd06720dc21bbcd6b15190dc601e83fb078e29141a8c5511b490ce66208350845708ac4fd42b59f860ad439842f3974227a215accdb1d7e1c8a115c03d01fa0ad411583c720da2afa15ac22b04aa00841e38bbb043a310415a425584aa2c6a15ac6990c7509561e3916e81fb102401e80fd13620f1c0548c9081fb0de41bb803d136203f415a825505e50ad612a83c707f23bdc54642558ffa0dc412a82b505e700841e38c7f0d461a6c34f86e317ba1c441c584d5157e04c42558ef71b8e18242c2820304361cd449f42b581420f1c5c98e4d06721e64745813102ae1a6c34e8bdd0e623c4c8d68b5884ab0f1c1fc8ef7151a028457e83f907061024726911704aa441c10182f3093a127c15a8b2486e30e0c204837081fb2eec1e383f91dee2af40508b91078e393424780fc86f32c6c1fc803d078e26c402a916521590dde01e8bab078e45bc4ed43719c9a0b820d6c2910b9e150a045c1ad01150db6546836181ee29121abc02f22d10cb600f8a4a852b1544107829485f31024173c0a916310b861f591171ce63f2414e829b1c190ad61ba804f1c9a445c88885df1bb90a064b985552341076e1fc8bc283ab1a8c34e877d0e6245ac45b8f1483630f2c511418d87962eda0b0ce1f0b05046e093820d0319042e61c8fd30445036e38b88c107690346027827f01a20fcc4588f29056a0ed2068c0330aba422c1da84291d5e0062064c04f0e0e1e644d28161139a230414d83b50852032201ec03d15b101c63b4873c807b00f44a5406184ae0322028c159197d00f657880610ffa00f40288c390216378c10c87070f320f3c136833b04260be4572405195e2018401e87fd00e2014204ec603036101c620487fd007a01c406d811b007a1ff40ea84ab08121ff401e809d023601c4087858701a107560388abd06da1e640ab82e70e621a743638e8b17ea2642068c04f0e0e1e6411f91d3029e1f2c3d484c1090e2a4c0ed80d11f91046e20487fd007a01c406d87fd013a2c6410d919305bd036e5f583ab134502763fe803d00e202742048beb0f32055c0ea8ab881a30c041da409d88121ff401e8071097617d402785870f32027408787b315260db41708bca813b013c4d287990066460400c8bcb01da036a038ce4d222e0a742c38707013a115c2d585a90f321c5c03885670aca0fca04ec04f01a101c62c38e4d222e1c1c04e879902ae0a741fc84490852115c2d582810236)) (q (ReplayFast.packedGroup 6 0x34602e8409007a002c0508055076e181c5d68049093e30248d88a70818b024c1198025081200f400583fb010a2c5c3fe83c50092392c0b3811f217a102401e800b005604140b14093951a00f403e84090222002a03ecb19007a10241198e1113f600f43fe807d046646cc78f83a880fb0314204803d001626c404980d1151a02840798e1100fa3ff439790fb028903ce05080f2828b253c50140f380ba00f44fa864915d9034603e83fb018a00f404980a101a23ff43978be101e63b248058ad481e705747cb40d1807a0314204816080fb01f458a40c59362024c01e802903be1ff2049c07d046626c458b80c507ee1c54049803d081238440a584a7105e15b44f840c5962e024c204803d1c2227f43d2876715b5024e1218093162d02ce372838c8127136401e80292022017408a80c5028a0d5c0498ae5020a02ca062c03d005240445228ae5078a18b2059c271034223e419d889d05c623ba049c05d007a10246ab407d8166102403e8093018a00f4079815f095605a40248f1f07ae0ec427b8c4701a2289a0b4c0a1188e28620afc0f30166102403e8093018a12ac4638a0b007a0f5c02483b109ee145c4688ff70e6e1df411d916a81e702cc0a54093881200f4005823f02be010c0b48a8d031200a47548ccf1d6e26d40ab812718be0edc0338c9f01e6024a0c4c05d014200f44e08f1f07ae271c73983f91fee13dc8a0416982be102401e800b047e01744dc8649165e235c1fa8551204d057e204803d001608fc02e81690312057c02483d7076213dc8de883d01a30fe40684189807a01744c5818d07f63c7c2088f65138d05a6204803d001608fc02e80a1165e012478f83d707622cdc27b8ff70e6e1df4904415f81420174426407d816601f472a8b17029612ac56c86b50825052e2048161007901f6059816b007a00a4204805d00fa0edc0508607009201ac1d881c117f501f603e8409007a002c11f815f02d200f40a591d1040606c420991bd00ba00f44fa8127031105a602e920b081200f4005823f02d22d3203ec409007a002c11f802900ba075403e83b7209e3e0474d889083ab01745bb407d82be102401e800b047e00a402e81d500fa047c83681b1082627d4104818883ab102401e800b047e017410181d50362104c4fa8409007a002c11f805d145e06220eac05d07f607540d841698c2604f40b4415f80ba102401e800b150d02ce01e89b1005208340ef823301662a34499815e816726c4106803d0052404457281df00c60844059420d84660834121415fa0da057a121c03d00ae2c5c1e28a8d20da2852106c233007a26c4014901115ca090c01e80292022017420488df041a0f82121ce550c5a2912106c0490052083211fc05d197908ce02e8af0841b04140a2816382c62f520eac75f0011072602e8a1283630174569418d80ba20520b5c05d138905963b28a9882c3002c546405d82c200f402e87fd1e3e2c5a0b0c7fd007a017420480a90a2e3b320afc761007903be339827a81c7010c04a816d012e3414595824e80bb028402e8afc81a345047fb405d897e00f2004c22f001244d201ec94b00ba038c15a803c80bb017406889b080bb1ff402e83090485017612187fd01c600f402e856700620f3c1cb84e909c20e5412c810b06b903463fe805d01c600f412180d101de339c34d8be1163632bc0af822d1aa903be06880ee82bf35244fd40ef81c600f402e8ce70d362f846c589fa81d701643d440d181a2090c5c38b1a81a3017402780e3007a339c73381d480bb01743fe40c9a1160fca02ec05d129502be0b2823e803f074c00f405d963210240548243015e44dc0188ce900ba2c5c071803d15ca2c6c4fd8205207502be02e84090152038c01e825904a202bc76381ed0fca057c077820704a902be068840901c600f412c805d015209441218fb9015e12ec2fa810f101a05843d940af848623a47dc83811c1e003c27383cf01a21024071803d04b20174054825101d6468c325880f2422206c05785410b860eca057c0e3007a21542dd82590a0a22540f4829d05820b1c064882d09161ed412e80af10021f4418e822081d7096420480a904a209642a4825b04be0b1436485e481a3017412180d101d503be0c68235036103ae07580e3007a10240548ec704b209440f687e5045e27ea075c40901c600f412c80a904a20f3c7078fb909ce23a4007810f07620ebc282844f1a36170c29285d101d620ec0b581e9054e0b0440788550f6a216c42e882d05ee0bcc077832b0bb208cc3ca80f50df105ae3f287ab02c30bcc11a8d2113dd03ae7dc81cd01d50346071803d00ba090c06882b482bf057c4c640d184b210240548251079e383c7dc84e711d2003c1d883af0a0a114c22785c30a4a03260bb880f10b635d442e82dd05421764416405d80ba2c6202fc259238608947638a5280bb090c02e805f226e038c01e825903da1024054913704b203242fa84bb1d8e22ba064c0310191017e106805f00ba090c071803d01a205841e58c0f0e8e2eb20b0c3f91e2a1cbc3ac90fb1365034620480e3007a096405480d10e0d017e12183cf0812038c01e825901522e8a02ec243039244dc071803d04b207b47638e4d0062102405482b9031a0b8439887370e661b1c37686890d2e017c079816104d209941a2822d19f6055c5db816b065a) (ReplayFast.packedGroup 6 0x8543a78b8d23ca2e3c26c8c7488270b2c20982cb0842100421288d3042a1a7c38890d302ca479466f8bb9086e0112212ca99164247945a04421859637cc8588b3f027e38c44038f328823103457e81f302c60b2c20884139be62d0a208c1351c7a10442098df31681104e65386a1182e04d41ef84371d2a3f6c58e4411808228b46f98b3e8597236464841f3881a058c0f982cb14e6433c5278a7114ca0eec67642cb82c6090620c841b076e12743a441f383e609048678bd90832106c1db849d15ca29147748b19004e0e2c3898c17086e0b2a120c44313b2268c3ff82410372275c26c890f134224020f9c41117b2106420d83b7093a2b9452281f3163110464cb89d90ffe04dc86781b9108a3a5c38989d5182e337c74a89dc881f10dc742440d9296102e8558162881306fc65243fb92ae39d4859897e87f30cec796897d130a12c47ed90f5076e33b44bf43f79d4a364a1fac55b09ce07e681f81f91a590fae0548e1d19d633e42ad823887d302a42ad83f319f233ac12a82110afa14bc528430d861a316476143e399f202a21f0ca5118210f5e2ad85330a7227fc63285db0af90f4669688fa879f41fc6168fce84cb074c13241bf805233cc0df819b1e950f2e36d921507e5006e221801b121909961048264878f1004345854b0dfd09762d28eee815b055c12e40a1801600b418580a101590f162a8820f0c1a32e21dfc9231ab9099611782648773051c79b43b39df243da1d8c55b07e600c41e68fdf082a3d14029835c875b182410d8f168753081c6fc41038c7212c408142ab83a60aaa1c8c50107a60eb42ca8f891bc9099613286e90dce1bac36f8be10d2e2f947c542978ab60fcc20c841b043a09346058f1709ca137c29e852f0c9e09ec3398254849b156c1f984190836087474683e718163c5c0078391076a1654632866723ad071e5658a9b038e081c87387650aa20f543518405193a2b0c6cf8fdb159d07ee1ac869a838f2b2c5588e49153507161d4815280a702a42ad83f31162443c158802f00a646344f389e51df20a5c85f81c7038a3e0a029c55b015212f40e4910f07e60ac41e690f700a610f423089e70c2e3b0c126850b03f619e20e3c5950b2e25ac4f381c70386279400c43af8ab60fcc4588a51097a4634333857c8757156c24183f28753156c605831d0af90e862ad86468733156c1f985b706bb108c1ae43918b8e131c278437b869a2d821bcccdf01510dc690c83f286bb3f64235844486b310145f08729155a02321abc609183506fe1ea8db882df0df4685816f0c7212c47ed8499092e109c0df8d88867708bc0ae8405011a0ce66cd86a8866710bc87b432d8c26215a195d0cf1a850c261a7860d0e890be63b78c170f0d0bde16885bc85e7158c2b08b00820745346db83f10e42040c24b42ef80660f64348915b07290b8e1588b6485c301fc5b1808085bf18e42588f9e85733c7c2d942b58c7212c433e424587be07941228c80817307bc2e5404999e600bc86783d5009202e2074cfdb168d022e0189073015d0016018907323be0f347ef8ff3204a10f40748e5d08ad0006203823b1142083c0028001011509d611d88a1041e00142f7904481430f347ef80a1072d018613a827b06660182148ce19052217447e742a798de1622150d13d16c10a0639186a91dc509ce7ad80c484e305247ac426f80ae0ad20d3cf5b034d09a602b88cc84bb04bc8d6425587e2444a121cdcf015108fe14d911a8187030c0544233882a02a2115c41b0151084620c80a8841b15441d041df8b6215fa0c0c437030107562fb8624839313ac21f8d788383094416e817702b21f640b7880a836300841e4914e8343252c5788ebb15b1066647d80cb16c1063611a8ca91d0643320c4caaf077a2a9200dc01b16e105ae00d8d1082d3006c5ab416780362e120b1c01b1611058600d8b0a82bf006c589414b8036290a0a2c01b162102e603490250171044649e83c9154903ce4e283c91255034600d8948818b38cc20d821d033a09ec1dc8276815f477c7f980311fbe028688286608127006c59e407d80362aca02ec01b13a100f61ed87c08037024c01e80f3003602bc3fe401b803627ea01ec40900fa02a401e805d00c6002c4d881a70bf9017600d80d109560fe402e803d018a282c0508ff714321cdc02483d70efa3a82068c01b007a1024062800b13dd031603e801b007a3d6c4c6405d812603cc06880a108120174062814507f203cc3ac80d0818b0314068802501e6006c1ac822a81a303cc0888409007a0964005807d0152017406889b10052069c6e08cf30976398c674819910560d24177883706f20f82068c0f3022203141fc801b00fa12ac1ac80d108161cdc376814b20c248b20a5c0c500360d640798409007a0964005826e822303cc204803d04b20582062c0f30222148c06280f30222028402e84091e2a05160578606822303cc12c814b0956102401e800b00fa02a402e816b005203140d38dc119e612ec674819910560d2457040f395b200f400d876081a3006c4c640c58392006e307801a81271024139807c80372a3404980c50036102401e800b00fa1b0c57280a91a762c6a00dc07d00ba102401e800b0d8602841fd80a915ee2bb40ef801b05010316204807d01522c6c204803d0016024c04280c5046603441e2813102cd)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc5bc807916e9023601381630ace03a45528ab9155e01040468a9921ce2f8c6fa40e9810a412c01380e9016b02d45b440e988020ce460940dd82ca02365528073003645dc6488abb077a091449e407d841e3ab41ee4027951a037408c8027011a006c0b1816b01d22d440ac812700f903a620080e902b2305409385bd0da22fbc355871d05a211cc1508b6104660edc6db40e985ee2d72046c16300360ac45a18b3920c2049c0ac8ae5011a03f41db80e88233009c06e89a313962764200837902b230544ee86a90d5a1b5409380fd095a2fbc4df8f03043626ea013c01b02c626c41588027155e059c54c402781ba26c408c8163004e3cb466f8b94804f10040ac80268233058c00d82b1167203e6200804101f103f67288c1281bb26c40b0801b01fa046455e8ab920c2037454f4119803604645bc8b7520c2057425181d91699046600d816b02322d4453b8b8c82330214825801b02d6304c35486c702fa04645ac417d810a412c00d816302d606040be80dd18261aac34b86a919b61ac4200896109463c8439681270042320c68c846d089613120bed0cf02f906064ad8b5c82fb0ebc115416ba0c22c6207ec0fd02c226c400d8b4315322ce483082f715c9058607e8161171a2abc19d8b3882c303f40b08167808210046ce41618082100454c8b3f0672391a0a5c44b039e136a07ec16300360ac44ea89a3139603f44ec88d90ab601040ae84051c8e0364356862f0ea62aa207ec16300360ac44d189d502ba272c60986a9080a366a07cc5510501000e0988041241e000c37e4079894601e205bc55b02d501e609d804108020574723819300f102a6593872917c2466c2a58420811b056420081030da21cec5a3407d845e081416886e1060e0232022c0fd0ded009e2a88209045e366c6c686a90f4d006e00d807d004e297c02280a919f22a9445e8e8102ce396a03ec045004e297c5ba8685004e2dd452f80450036271407c8c951549011600d80a9008a33e40138a5f154a056465f802712d2006c12989c4808b009c00d80a90ab625a452f807d138a011485590cf19d608ac1d0849d181615f41018356808b009c03e89c516ea297c00d8aa502ba011203ec02716ea006c0548f5b1afa33cc20480f916622d3408f8b69147a2a92022c0451e6501762518756804f291400d80b7003601740548cf90036009c02e803900ae02a42ad807d20de0fcc2f8816102fa06040a581b907223a0452e8dcb157506e66b58aae830302a42ad83b707920ef4119849d03020e4417d8aba83030bec557417d953242c414241618ab602a4126821d056d01760138021007201740b0920f14dd058602e80270042015c00d80a90ab629bc4cb840501f20fcc518908502ba1aac356871d0ea6128c23e862f0b2a13dc8f78a65072229c412683c91ef6293a0afc4c51989017600d80b70036017422180f90ffe210202ec0270072006c054855b00ba0fcc0be816114ba2a64849815f15750586054855b01ee05840c08391192a079c5d64181992a2e320bec057052e02a202ec05d134505862ad816082d73c7437f82030e1a05f46054045894607ea013ca45003602a40228cf90036009c05bc4371bee059c7ba4027808a009c00d80b701f30fac1f440b78152156c49589d50ffe42ac8678ceb0372277423483a11bc1011600d8045025202dc52e80f918f6059e24e83b7046502de65386a1182e1a7c35b869b17ba0602022c01b008a02a403e8253127a353c0ac86c520a6261203ec37913ba353c4d14045803602a403e8045016e059c52e8aaf211a3d2a0b3c0a9016e156c65381350d361a8460b8167171a10dc7188f4b09aa12742a741678e522f842ad8420808b156c49e897d02ba128c09b8359008902de0b389d5016e268a0b3c40915f902de4e583d507ed02d670b8b8c80fb006c020807d082202a405a8b2123622aec24e9196816b0104054855b145a329c34d8b211c622f845d684d517d2465c2be822d097a199c761407d808201f449e840f12f901f654680410152017467984190456047c1db849d1e8501764ea87ff1d09011621b870d0e860e3473d847080372bc458c8a450036058c67c804503e6015c0878437088601741e4837680bb47c455d4045803607cc02e816300fa3ccc6fb86a1076e305c7ed90b3027e10dc5ca80451d2a21cc59c407d877a37da02ec01b02c633e40b1805d003607cc21b814b00fa14041e990f5090a3f6c24e85950a9602d417d915515821d2c30682090ee102d61428a9880fb10dc02b8aaf167203dc6b58137076e07d47ed91c480bb006c0f9805d19f210641db837680bb07cc03e805d016e059c0b583b7016905ae6118547001e40440b48629070e336205bc3bd016b02dc05a836902d101f621b805700fa110c087816b0f6108f68d7877a8037006c5224045842a01120fac4ad0611079e1e486b88037006c58a4161a21a07d2059ca991d762aea00dc405003602cc20c415f87222abc0a5c3bd078e079a059c3b706a1006e0a58161102e006c20287150165006e20281f301260d4402b83b7077a3ebc11e854704ba12e45d3815f0c1a006a208c97d145a24f20f9c94b03e62bc2206c551041e44b20f9c40d03e6058c20882cb08262992210c40502ba128c8fd8eca882737cc527441182c607cc20682cb0822104c5c88b39155e) (ReplayFast.packedGroup 6 0x7c1e683d900ca2c5c6eb86ab0e3a293457e401f876e007c28b806515e204a40a1401f80ca05940b58b77003e2cc20b5c58d1c6a2d020b2c0650072021467c8ceb02ca163402a416596ea2df411d85550b1d01960328163129605941ed8af082cb10640b1415da33a40dc085856702ee08d40ae846720b63cbc3c6833d1016204c408832910110576855919d206e042c0ae8e2d16ea432c5be415d846a1074042901b02ca2df45dc909b203a05720b2c48b101e31c486f415d9076216c28e88588217373c00d40d19662406459f406580ca0574047898100ca042c20380d102ca0edc0be416580ca034467c897d19d635dc4c2415d82ba01944ab415d9c6a042a032c10b00ca38d456c40658216058c0ae81e502ca0edc1ea8065110a324467c8383000642440b58203096e0dd44b781a9186905ae1c1800321222114101870d23ea1c64817816a82cb101c0b2817d883a127409f870921a105ae1c180ab08862e545c6843720f505960478b1882bb058c0ae806f233a0e0c001841d219e067c61982790a422c5a0aec3b7192205742e48ae482bb082c848410b8706000c58d40f385ba0b441e5886881d3013c72687070f3222c438b8d408177100c70940b5869e0d2430a40a9807a2c6202ec40502ba0174842408d816a2a6201ec03d00e6159c04691c3044a006c0b180a9191607b43f180b782322b62054c03d011a159c0b1801b05722bf47248ad8811b006c0b180bb007a02348408ceb016e00741e28b1c811b00f42b3905102c602ec8df86a30d3632745f0808d01d200742a8873d196e0f143048ae505be2c72046c551127a023405440e980722a347238b148177006c6e78162816f25c44c28401004d02d683a8b3e816710f41ca408d8aa2083c04690450c1a32ca054c97d208a466c34d403d8ace006c01e8163136200c40958c8b15ca084c1e58cd8807b058c4d8801b0062159c059803d016a00e400d8a8d15b233447968b15163a343405440b5927a255c19d8f2d011a25f201ed0cf021600f2059c01b1b9e0ac420c83b71872311420d8219023e1274572894b00722a34522832d0d2a38e2054c01b1e5a023405483971fb613541558bb881530edc132801b079a0edc5c781031771023600d89851fb60edc0818f06810f293c59f8a990176255a038c15110f5006e578800380e2000c1f180f28007006c001808d05ce03cc859855b083612741f08c0b0afa080c304912280f342cc58b401b803601e4038c08d05ce000c03880730152021c05a855b06f204c405991c101d224f405b8aba81d304c4039821104560eac1db8e3b09aa07143dd40b7879238ec73284d5039a07145a740b38a0202ca05ac071010e009404682e700062af44c08ef30d3e1a5c8598bb5079200944c08bb519223e2c0e98b4281532a340388087010a02a482581311b5e101458a40a9815225f2043c08d016901c604682e70036021405b8071016a021c12c80e920de03cc830816f151a05940b3802103a60f247c5869317c205641178f9882cf0b6412c896106920b440f68119114905964bf852916b600e40ac8349045e081476381618dc2365a079c08d163103a64ec89a304560eac0ac87de810f023404382e680e302dc046801b010a01c405a80e901e641848258161127a2ae455d8021080a044445f416181f200840b081d307923f5458a4161975a29dc5ad40f992fa29dc4b040f3957a26045d78bb50042074c1e48fd481d3268c49589d513ae00840798f7a816b02d41734071811a000c00d80e900e226ec5a18a9912ae2cfc830815d007242142028ae50d521ab40938dad0946336c36a902d08d901c6046807105cd03a685582e6816f023407482e6816712144ff408d8166000c0b1808d216600947f286a3193a39d458b40b38006058c00d80b3061602340478957216608f45a040b381f2000c0468163016e096485980251fca1a6c35186e3193a08541fd8e9f022e02ca07cc00302c6023405b90b3004a3f9435186e30d3603e40128fe50d46327412c85671cea071a07cc215022e3a7a05bc08d004a02dc07c816116821544107918b0d46327460f416182c6000c8558163011a159c64883b7004a1544107918b0d461a8464e8c171296469c7ed8bb90c1a15c455d813b070a3a5207cc08d01f22a6470b8b3e81f3058c04680dd8ace0b2a05bc0e902c50236001801b011a02dc0b18c410616037205bc08d02c602dc07c41199d8e252a07cc25901d203e407ec0b3127903e6104822f0aa2056407c8f990d52049c75940f987f2000a074d0b3000503764958ebb2166275a05bc163016b42ac001408d82c6021e56c807180360ac44d840279d5a18340384003810e009c0b1808d16d233e40018b74811b2bf405b80871be602d4043808d168502de57e80871be6021c013808f15b1021e013801b00f331044d84027804e01e404380b716d22e44557802506f205640918f61172a1a8436a84ad17de1cec6e38b39075a2d4205bcc31157a2a9405ac0b7076e0842043c079004e058c2b380b516d22abc0ac8f610d361a845f08bdd182e1e1c6a98b95000e3f6c04383b7192208bc59c40b58ace100407c80dc811b2e445bc807302c6006c8bb8c91176a09147d64079804e021403c8aa515722abc01284050082412c7214079811a009c042904b016a304c354869d0262)) (q (ReplayFast.packedGroup 6 0x1458c800102c631048598e1d19f208ec0208b5114b22d640968c86808308ec0998a45162a321c57e400380062c5a004c00102c600140018009176a2edc062801a8013058c58d8c8b003500160328001151a00142e0800912ee04aa004ca8d000a00242e08407000600040b1896116b637048d282030ea21672004c005151a3f443b48be11b16058c000878b022d00162a684070002058c5468c41000600245728613162e29140a08061209a2bc42178004801309c456c400587b242fa001c1630002000c2b380050802010402480d100122a94171818d1531012602084010002058c024806d00a20edc1e1903700de25a45ba8cf3023e05240598b4c80df0004200804900da01441db803118720e5c10184d51cee1e2c3b4406d800200f406b91db01c901460288001008235cc38d8c8d00da184c572827123b60682036c54d0a2e15ac2b7820318721d7a028c001008210046798149117200f40724049800231040208401073a00f42b383bb001206e40248cf3029220e2024c567000231040dc84370706110c26c851707ce045447f40098e4a42da002c003007a00040028009188201245c98a6516d2153426c806d1b1e184c101805116a101260008163037e01240d040518292020a024c163000231042b3827115ca33ac31481170886159c28b81150ebe184c4888af10ace01bc21b81b88013001400185670002058c0688aaf154a101c2a68009146232940888da48013000c01e85170002058c158804901f90016001803d0ace145c0008163000a0344557840723be02bc26a8009021500160008031007a145c0b18c41025602bc5c98b51080e1bda001c163000a037c0018b9100a22eea001c0df000a145c0008163010a000c0458abf07622aba045c00102c6310404580c5a1020362045c08b1725000e06f80050a2e00040b180850036035c5c98abf037e03144c180031689037e0028b1902860e7428b8a8d0002058c58d80d998820fac2ad839919d607e42be4005800a2c6406c84f90e0a0eec57840d989f20e7454680011bc600c42c38517010a3104286825115b208d446e40058b0e145c000816301b2037c0028c4101162bf2002caaf000a02ba06fc5870002058c06f8af1036204fc557893d0092102209fc1b10002058c08bc94b037e2bf2085cc4105622a6206fca8d0b0e145c0008163010a09cc56c40d98b0e145c000816317222af40df8c41130202bc221895916f206c45a1827119d604547748629177a0bfc48840038002424c21b8002816713e42a686130f161d043a1871b0eee11b423a83a680df01bc3b6877a800300044d840a18a9a3592046ccb5237501862a6806080df13642b540078a9a101c14091eb000e1b3c6a940619d0e419a02ac3bd0715000e6208a4a8003058c00180d919f201540008dd70d521a7477a8a8c80ab000c4a540018006036409f8b1b007a006c67c800113022af400e90811c8a2e42000c00312962c6c00d813f00aa0f34119849d0006036467c8001003a31fc3508c17151a2914199913280ab2bf4618800301b2037c09f4047879a002e01980b32309000e001813f02162c6a001c1631b9e2bc40008a450006002c0f280850a2e01541db90c500de161c015810102f20182005c40b15fa010411d8be90d561c7485b8b168007002c1c18003008e051471a8092808f2b640468047001600941c18003040e3fd46f9822f0d461a6c5c986e317c20c2c55f811703fa0fb46a8408d9c6a002a023c00b0706000c0008a751c6a293a005c0470016035c09f83db011a40645d8803d04222eba046c001008e002c04680d70142090c58d40f18c6e4632050c0d70142034206bc01b16f5034655e803d157d028603283db040e2ebc09d90451fb61a845de81590daa2fba046cb3f01262cc45278b45007a463c5a1400b808e00040058881167e024c5988a4f1532463c13a8b428017011c000800b01a2023406b8c270d4a073426a909b14be0c2c08280a100dd035e5bc9019175d02861ed83df16f22da40c68b76811b00040ae8b7514be12cc81b830b232e0edc5b4879f16ed011e000847302c606a45988a4f07b6426c33684d5085e0234050810518122ce483480f100de011c6d1810b168a035c5a18e2d21122d0206bc10b168a0004527878b0ed20e7c0b58b4715ca12dc1b980d68353058c6e781a8837329d401e8a728353006c476415d87b6057206cc94b162a072c4a58b1b003a02a40d48c7f0d36084406c801b076e0f341e38b8c835300747eb419fa166058a0c9cc8b162d060628b816503da1eaa028d081003500060288001151905ae2a68217180904fe0a280d9807a0b9a000c00102c5019601e8b1a8047127420e401f811e2dd2000c419004601941ec801f176a00f40008bb680cb05ac00f801b16f200045bd4023883605ac00f83b700ca127425b84b300460f3406c8b91027e3ccc6a6869b09f20f1c5dd40d9827e03620bec54d1189036601e8517076e399406c85e91e5e0a6c58d8afd162a2c7428989208047008c5be8b790c1a40f20b5c3b71bed03668f482f50a3d007e00f80d90287006c58d40d9803e0edc1e683d902862bf467c806500ae2c6c2ad8ceb077e34b406c414380ca050c57e840102ca351c3498be102d636145a2416b8ab61e0a0b2c1d315b1050e5c78b41176e156c7638782803f) (ReplayFast.packedGroup 6 0x40e4d28f27012d03f672c8f251a8a02a2078c8b101e22ea207cc5a1147103be66f823f048e106c04c907709121e8204ec09d05b50236107808d0f0d039610381dc81bf08fc310821b1b320dac54891290abe07bc1648d86815b009403d891f0d3608b45ee80ad0131036e67c816281b300841de90ff074a351c68c8389071606dc8b640d78836058a068c015104d032e16083050195031660e8ac08167013c3cc8fc9134a03b490140af8eaa37f460540a986ca051c07f80a9096e06aa054c365028e03fc14380d3003630dc04b8fb720b10246104855105f2367a045c2a3009612ba043ce331d1a064466b406f82da4462017cfd3005e0ac469240098c8a05b40044061a08a306466240539e7e0e84605403980ae043a018c29b095d00560b1803100fe30e40308fcf002a00e403682dd05220f2c045841a807315e41ae83f2802b01847e7806d05ba10f400a855b0afa17dc6e18cdf06e10056018800100fe01847e780cd087a0724620806d05ba0f2c83990811bc600e40378015009a144c02984d3055216b42fb81f6807301847e7803100fe02fc0e49073210230e401c8de3083606d40f684b10bc235c42be855d0a2a43ba030c001187200c403f811f20e6378c01c81ed00da0b742bb857b07e6106c0488c4107962b640308cdf09060df404c822d0151018605780010122310461c857707e6106420d8293006213ac01c8de300da0b7425e806f010e004c026809900a6241c14c8060815f01b416e803100020f2c61c857707e6106c03f857b023e41cc8408de3007207b46a2903f18ba0cdc2cb822d15b202a608c820301521fa417287f68153229445382eb1125024603682dd052230e420d803100fe15ec1e5808b82a206740fb406d800e00c46748169000e00e403640878002337c6758039006230e403f90731bc602148a48095049e455c00982991f8a0d040a881c9051a179c06a8679087a15e41b8408584fe02445e54039806200046678ce504860f6c01c4071868234b2036c03120e6378c0364007800e157c2fb857d000e157c000807102d20fcc2ff85f7036a374c20c841b0b0214e4297821d0b2a021403784bd009a19e41548052810b0004003807102d2374c20c85390836157c1f985ff0bee33ac5b088fb033a065c67140718abe16a410f861b0b06077c6e9406f823a025a036c951055d019667c827c800f001c57240119e16192c004c3410131001e0008163000e15742ad83f11c3a41846748011001e025c04a8009179603b413f841906a60ed403290e5054d01966be83e68013001c000816319d2003c04a80970aba156c00490b31e520ed4243841a8013058c0008ce9001e025c003809520ae00446be906107e2002420d8419090e110c1f3842d054d0026004800119d2003c04a801120c2087c20d8585090e188c22189ec801300042ad8ce9001e12bc14d809520c2387410f85750d82337c6348320800f058c00385f100122b92030c28d01a9014e257804b02e634e2004ce1d043e106c2c086210979001e1f9805300c200240328c6f0afa001c66f8460800f000420d90b3000e01b425e86270caa120c2df809922922f4412791a30a85019620d8419043a15fc2c0853d01de1e3a004c00107e6014c0038065001208747468419047e3d54007857f060236043cc400980020184571804f01b61e62003c0011eb6010c6728009000d01b667c846080cb0e747aa4061800233a40078461012a0176241841a80a700041f9822b00a633a4007846107560252029c001042208ac06183f308c211cc67c8cdf07563af4150837d012a16548958533091501462ad821f03c238642be40498bee3eda01ec74d1cd1000600089fa8073010c031833f1a0a01aa00dc013001e033a005cd45048e3c44814835f013233d426682791cd6078c2884009999e010c6798029031e2354033400784fe069c5e5400583c20ba2001c1d50bee28e2000c0071636000400281630562000c0bb8085003602a4121855b221e418401e906f02de012401c8009001631b41db8fcf0afa040c6e1404982ce255a004c00102c602a40018177003602141d8800102c602a4002906100060ac400d8243221e2ce45a88119024e05641a48008807b00f400080050152418400d82430006058c15880f912ad00f605481630ab6000c0bb8001000a006c042805304660fcc458910f079a4634317805d16290016028803d16320004028801b0062058c024800302ee02142ad83991bc6443c1f981ed06ba42fc7ef8fcf076e0fd40438f53209605c408c800500e101460038b1a8093001c58d81630036090c1954007800605dc000816300920ac40038cf317b20542003c003000e0144000800302ee01240b182b116ca29cc4ac828513010146000800302ee01240b182b116ca05642038587010a09f41298e33043a01442a5841b093a018476083c080c325a47a4893880a336642bf8581062a09dc13d8257037a07bc0ef853d0be212f420e40498006049c2038001000e01240288b4312ae00e41e08ca30d52293c36390610ce22b92028c00300a20d2411a8587010a0702028c0010006056475186a90d8e32140288cc915c90146001800716310126001815915b23a8c35486df0002370410181270d8e3382020c45f22f10026117820502c1001609e813714b1000e54680030012))) (q (q (ReplayFast.packedGroup 6 0x9c5ca408d80021534031894b20f21de43a18cef1771021e000806312962e343bc8bac80eb00040058ceb2102322c07b80db000601cc031894b176e2ec40138bbe8017000458c80631296002c645908100ea021c55d8779155d021e03a800b011a2afa03ac00b011a42040438b930002000c58c80631296023400e812300ea1a6c2a890791762337c1e28bbe811b420464580ef013d021e0058b1921022bf400080631296000c00e812301c500463c5869a8017000c58c80dd0002000c0988b1900c6252c00e808d0172002c04c824701c62aaa005c001011a00440768aab010e002c09640ed80020234031894b1632000c09880b9003a038e1ff81a48173000455180e30e0e1e642a680b3845a055c03f408d8002000c0988b19011a2da481487070f3208b40ab8b7b0a9a01fa046c00100c6252c0018ef50d36004458c878b16f6091c0438cdf017100460018b19002204c45be80010006018c4a5801d20921a8460b878715490046000800300c6252c8d38011205202cc5dc8abb011a2eda008c0010006018c4a5812b155e00445ca40e380022a8c8148aaa813f03dc0714087800208fc12380f72052026473580e301da03cc8f3859a80ff0004031894b0006007410790490d461a6c3718bdd1d310036000809f000604a4031894b007e007483c872d0d361b3c0068dc91af501be000800300c6252c2cf812080231834256877e800f000411f8eb700de0a9404e81b504360a1c1b1919306420fcc700855d0e01000e000816313620ac4001841b002a001c719808705ba0542001cb190002058c031894b0022036c07b8003210203e4675810d00fe058c008800301f2322c4eb407f93aa01fc4ed410d82c6004400189dd01f3000464580a9047e0ac41388ceb188a30e41e78291021a09ac136841b033603e2086c0010132064420d40f9859a358a001c0110152000a062c36f1ac502a608d80008007058c008856701ee036c20c810d053a0dbc0548bc9000609e41588271024a031415f81ac818b058c008841b096e159c20c810d053a02a40018271018a2d84314836f013a07da062c5670022058c20d84b70832043414e80a9000609c431480db06de02741e88e0503ee2b92054c00101ee036c031912b07ce025c0748125018a0fca001c00102c60044086836f083612dc2b380f701b63ed411f910713ba03e400185a50b5609742b283f3050602a207cc001186e17dc05440038002106c25b80db08c20fcc07c8003088202a647a8899015208a2086c00107de004207bc0011e4a37fc06d841b19d60432059c00107a602cc87a40ef800240a407740f3826e0002008c011136103b60008f4d012d038e000823f048e35b404c804b180102e609680988023058c00082b10ace08fc0318419083600a40718ae505c6086409e800f012e35b404a8bcb024a04b40768bc701e6004458b811501710046000841908360ac401480e315ca0b8c10c813d001e2f2c04a80ed012e35b40928bc701e604b4031810f1296145c25e864d06d600441b6887902ea21ba008c001051e1e442d0801081e70004031881d07ce14fc13d40e380020b741e580630562106420d810f0ace252c079838301ee04f40a8800f0106025c6b6809504d609b4096828b07ce2a3425e8361024a050433780e3034621c20a0c0010a8613cc6788011802219e2092c353099a26a207bc001083208fc02790b320521e643838bcb01da2f1c0f5835281e7000403182b1021e050400082b100c6252c6228a87147e049407b80f282830b741588150827f29546458a5a827b0ac41704137812e09e404c804b123904b614e8e60807b007401e412b8002018c305894a81d71f1c07587bc824f0004031894b024e469c4e7845513c5049e5b7877917050436000823f2052091c04c90770a22169c2b090a681f721dc436851b10e9038e1a682fd06060bc44704027804e2eec38f8b90804f038c1fe817d004e276a071c9cb081a2992062c001009e274c1da40918002018c4a58bb713b6469c5bd407f82fa272a032c26b0331017625e841a80a32c5458b8afd0e3e2c72018c20b149a37bc38d402d89ce07b2014ccdf0062036c014802d188a30e45b28c8b1296043c0a8831d03da019476387ab0fee03143068a928053036c546802919be00c402e807f00a2024458e407f848229ca02ec02919be00c45bc8b7d0122014607d8ad88053000406d802900c60b8c4a5810f08320edc028805d117a1ed202ec6b91489014606d8a3104822a92014c0010062036c02e81510052252c66f810f00fe020400789a5095e0a6c028407f81b600a4087894b063a0c440718b1d021a01fc546410d8f721ebc1a7860d1579038e08788cd168e41ac5a1407f818a34d454940298002036c01480e280cb015c0878b41119a060202ec0011d6e036c03f8cf3001e252c4d284af0536043466f805181b62c741bf8a8d15b20d3c1b087ae8063000406d8cdf00da017416e815100ca0df41e5807f010607dc007805100620a2a002c27b000a1e4c18f4005800a2b9202ec00101b601b416e815100fe020c0078579012a01741f9402d80020f6c0168416823f3adc22c411d81b62a32056c001041602b207dc00101b640a46b682b101de2414007821901f504661ea894a822f0edc011411180e6015c02f410b87920074779813b1c41) (ReplayFast.packedGroup 6 0xf3434882f301e20fca002c0010006002c0198691000a35e4066843f004e051c0ce8f2519d60b4c69690fd006207541138198801700040018005004e426c005819d1e4a33ac0c88c8b1a5a0254007839b20fe00c402488fb168e017c4a5400b829e00160018035096e00146bc804f044a470c8e987be800b0144002803305e5001600180510ab600d425b80272136252c087800d07b21a4411291c3001e00142a4800b103a17143378327066900160018047000a0b24335866503d1011e00080030a821644281809b025a07a2006c001006a12dc84d80510ab615840138063079a351428880470b5e00343ee8998801b003458b4047896e043c4a58003044a470c3df899901f6011c5494063800612dc84d810f129608948e181ed00160cd44cc8903103a1714337832680a30fcc01a802719164204078404f800602ba025c00303d9011e0018567238637b201ac027006a0e4c3ad8d7907360f640078001000626946968047231a156c11291c312f61efa023c561135100d601380350b4e158c1f9838104aa17fc0198f4f0d2242042884035804e12f40008035006201240138f25191641fc6968003044a470c3df861d133500d6013843d087e118467e4031804e30442ad842306e215f2013c0db20de106c2588031004e0f643488c3b006625ec0a780350eaa000c11291c3111100d67db8fd908ba3042013c027002a00bc01440278006106c258803120fe41bc06d909b129600d4019843d087e0e5c1e68047018e03340e28fb703da000400180db038a054c75b8d450962012c1888027168e334c75e91c30c39012e00082cd19a6092c152402781b607140a984b10622334c75e91c3022218740134047896241fc0238237162d011e00180011d6e35140f88c43060a334c00d83f30906025201ac003096200c483f80db213625ec0a78b1703da2d3a018c00301b6426c4a583931f9e35e41ec814f23a607b40eb87bc804f27840018b95168e37e44ee400d8f9e1f4c28c87cc801721f4443805910cd001e0018224800b2254001c00701b6009c00080350062001c06d800b02c6030c675813900060014094800d171a2e5431888a2801b00d41ff8555000e036c002800d162900d6000800b01862c6a018c0010016030c58d8001000a058c005841b000e40040018191012a012c055807302aa086c85c8ceb0152036c031894b17920142003c001000a02ac031894b021e17e45464005800e04740038a8d000208fc00580a9000a0d2c002803106de078c13c822d220e080c000800300c6252c00e82bc806337540004005800202a411f80c5000202a411f8d630002009c0b1823f0016018c20c83e70152027467580311eae111c15d800504360c7c0a38a44800b002c01a855d0abe001477c8046800b058c054809d19d6000c0398155009e43e4002403582c633ac1f988b1006a011c11c804f82c6000c03988b302aa02a404e8ceb07a20dea023c00102c6106c01980d301aa0644875403582c6002c1f98419009e0d72018c001004e018c005816308320f9c1c1823f0186144c67582790e5608b401883f3238222c40238035009f0a4c23c8ef8808f00040b180631296000c00e807302aa22cc43f891f027d00d6000800b02c609e4116872b04f6018c20c83e719d602a46bc857b07a22d8400080631296000c00e891e806300040b1800b04f6009c031841907ce15742af85770e02002c0b180a9013a33ac001807302aa22cc0188e05017a2b92018c163001609ec2bc857719d602a45a783d114fd009e0008163047e002c2688ceb0832106c061800300e6018c02790812166445c80087070f3203a414e8125032a0fcc1da855d0852313422b80190b4a00d427885e103b6034c71190ee800f0004005816300de06d403280c30006018c4a58a4516362bc4013800705de011c5728b1700622bf2037c00100ca002c0b180c300c6252c58a8b1b15e201bc645908115ca037c02840658002018c4a580030016058c20c83b7083612740618b1b0262080471d8ae50dea1dfa013c1310005007e0008fc91ce61c1c3cc87170191002e0b180011632002c0138065047e02a4001808f1ac6041c52f80011632000c094801f0e0e1e6411681570aa201fa00fc0011632002c01380f70006023c00f812900c6252c00e904900ea1a6c6508b6c80eb2c6400580270006023c00f8075080615340068b6880eb00042a6800302521c1c059879880cb009c58c80030016023c06d806516e9007e06d801f00050196000800b047e02a458c8003011e009c6b180631296007403a81e3220e080c098807b0d3632845b4800100c6252c1e9806501d501d620d80011632000c005808f004e04c407b80631296007403984b700ea40040c88099045a412404381271701021e00180730d461df4050809080eb2c640018027026204543af87cc80cb000480090f4804f000400580a901b6009c11f80ff013a358c1b78ceb191643f407b813900ea004c0528097010e35e421f80c1017e0754166832300c9021e48d84c9220501d6000800b01b608fc01380a901fe02746b1836f053a33ac64590fd006603dc09c8b19000601cc1dc8629041e08a44618b61019609ea013c00b19d6420464580db1632000c039897b00ea021c04680011632002c06d8c8b2102021c001807319d603dc031894b171e)) (q (ReplayFast.packedGroup 6 0x6143d7409d82c6000c22188431052196441f40318c9a00c425e808f811e20cc41886511055023e04788630cba214a047c6530cb22142018c07f23a61f5c3e286530fa9009640081630c9a02440128313058a01d4047864d097a00c2049c21f005d023e3268163100201d401282c501220c4c04f8bcf011e00a48e9408f8c9a200404f816301220c4c01282c5058601d45e780b9017600cc7e9801b011e473c09884ad1339023e0388483001a001a03ac0270013002403a841a80ff036c0a7407b862a0242034c2070161019e0168af080b703840894041803e058a01dc02b00cd009605c808e804302e4020401f804a2ca40018443003e05dc06d8b19162a291485e84a10076010c02d802111b22b9c036405b8086145c05283c900ca012c454403b80e2055c7a44025804a33ac58e8c4102ee00ec0108517019500ee01d811919d6036c0138043010e00ac068803b01a602cc0338c79006a030405e80df13fd009662089b1004a007c06d8003175e01fc098809301ca2d740638bba803f159c00f8051042a016c0ab8071013a010c67386a3193a01a41988dab076e46745f9406980b6055c03880510086339c34d8719013a085406d8b1515fa0ef403b83fd1e6241e40a58fe680b7014410a802500b604c403d869b17ba36d4522405b8262014410a802500f61a8c34f8c9d0e22016c3bd8069066236ac1db841d096e2c5c8598bf280d30094028821500f61a6c38a856701b6000c58a9143163642cc0638afd15ca0ff437b405b800600ec1db80d30ebe39c200fc01f136100ee01580d100d10086028811d136233ac01388d901d62c5c8598419018a008442f884701de0f5c4ff885b0a6e14bc3fa8c0b0eaa2154101830d17ce208c34f832f03a21a5c01d805a81df00841038ff50d0e0cc434d85b9083e2ec45c9820d20f103ae46c8ceb004e159c0108b172166031442f8847040e3fd42aa82310d0e0cc435185b9083e1b8c0ff81fd0be606bc393402f82c6007e073801f01d610641db80a30d7200bc522401f803e2a32076d0b3151103ae00f8003005e045401480eb00a23b1c02580ed01de22f477487f281df110c08a8601036622b2076c0390f5503ae02180e992ee01c405980c302e5007e00f80e780062bc200fcb190aa2035407390b3003e312c58b40e781ce036c58a40e79632154457e83fd20f21d0c6208551148a369408b915481ab01441048b188093010c06a804881c7081c4d840c3853a039c07080c300cd037e8ba908b231a23ec2d58370810f010c037406b808600ac038806f00d610ec034401f8232007a02bc057010d012e02b804a80d301a44a5406b80d6252a033c06712950376080894a81ab04244a540d387be252a068c105129500ae015894a8087010c4a540638276018a063c0c702c5018609d8060808b04cc02240cd87520142065c26f00a102c661280508013002409c402f805e058a056cd3300a1017e02f8cf680d3010c034406b808601aa033c04300cd028e867894a813305140018b7a80830b0404740098082002203ac4810912164c03a4093825e02b2031cef50d42305c34d810b02be41e200ac015013100b60018162802b000c049400d98220322005c56109f900160578498800701440028003136100166458dcf12963b1c025800d02ee00141c180151872311484084ed08320e3c03187ed0fde002c16e8fd3062e043c3f387ab0b6a1bcc058400b9872005404540039916000c6e7800a8007000c02840138026028c05f40039b9e252c006813b01960014016800300e605dc0668361021e053c43240cd800a138c0068dcf129643dc1d9842f036a00f458a40cb99162c5c0068dcf1296007457e8d19010b1a5434e8ef2805b2c646e7894b000a135467386a3193a44d2001c0030059000600180850001002600480008193000c2578000818f03f400040c588b60002061c003037503060018e2a817f2f2c00040bd8006341205dc003061d02e61548000816f000c85840b3934a0002057ce6b000102a67368000814b44ac00040a199f6000204fc003208d02763cc80008137026c00040938006024a04cc0031661025e001824e812b0924000409180060df2047c00306fd023600182208117000c1114087800607a2021c043000101fe0018adc80eb02640004071812a0002037c0970001017e0b68000801b2a34006805e80cb000c0b2405f8832000c1ec8dcf1296017c3c08dcf07b2012c3fa40638002047c22d405f8326017c1d4800300be0e7400e8a9900c62d140b28c0280c7000c06d800509aa33ac1fa82951685017e8408afc809b000c4d18abf157202ec54c400599162c5c00080030836018c25b84b1213607b40029081009a172c02f80651af2249414c829b025a34e2032c0031296043c13480fa80c70004001805f213607b40029081009a106c4a58b170b960f3c70a907f186643f461e85e120be0e6c07d85a1001e09a404a80970322416416b82210745017e84d826f1295013600091750a26013404b405180062b62024c1030001011e0008003011500d6000804d037a025a019c00305360a7c1bf4031a39e12b4546402780020d0c0388098800b001420d400d80060342002c003000a005441380032136001400a8c390446252c7e9810f06da1ed2005c003016d0016013800b000a12f401983971af2) (ReplayFast.packedGroup 6 0x140198003003e005c00c80e91362001c0048015007a035c24e813b1ec231840004009800e00f406b849d0276000468f86d2800f055c03880058086000e01980cb0006159c01789b10026001400380510006339c34f8711003a002402a8b1500a2000c673869b042a00e2004c02515f9001e0018567005e26c4009817700a20854003808b1a2d001e0088639004e001c005800500a2000c2b3802f1362339c34f8711042a006c0578009092e0edc1f88fe90f123aac5fb842f217a1354299828900b900160018567002200bc4d880130276014467386a1182e1a6c5ee86a30dc60854007800d0c7201f4022893f00420b3c0118005004f140c04a859a8047001c31c801b0016182430c846f08ba10bc02f80a7064a02a48dc401b8bbe458a002c639000e002c011867705660d6c1b385dd000a0a9400d80a70b59003e012800f0006159c01783e51361004e01280510006159c01789b119ce1a6c08e8013001e32840064013804a01440018ce70d36010455c8ca1155d004600b8013004a014400180111362339c34d8029077a009a008c9b1004a01440018ce70d360044014c0990f16003a008c05100060854343833108620044013c02500a2000c673869b1726450c5c640118082004455f80631761004602880030022339a012c051033e09ba009c0030ace00ba001cb19000600f44d8806d02ee014400980d7093a135c58a401380da0b741e5801701220b440094023856a058a010c02d1699007e0518162803700b488a401999d6058a00bccdf02c50006000818a80270004410400f805a2da2006c02d16e9002620e8162800f12c40b1400380122c740b1800700060094018800d00ca2c5c0768163000e000c02890e70d3e1c44018800d00ca2c5c0e6801d001e0e2c00983d315f9004e0b1800109aa10542a486751059003e0b18001076e01640118d08801b00040b1802500a2439c34f800d155e1a8c3768263045a1a8436a8697001e055c04d803719820edc7ed815b1719003e0008163004a2abc09d818b00460edc21a400d82c601e4000805121ce1a8c3768263045a02840ab83c90869001e0168001000601445b4819f00d22c5a001c009005a058c0018ceb003d000e0048051007e00740398b1900063bd434d869f0e321a5c38880ad00ce0ef47e680d900aa365407a84d50b72006c5eb873f0eba137426190231636013c58e4003805a0e740668aa5005a058c0288207031201cc08e83310d0e2ae458b85b900420132000c163007a05dc00780330002001c0138003005e00f40bb800f0066001c0158043001a006466f8012801b005c007800700560004006803b006a00a40674035807a05dc00081528053389c711400d805600a2001c0430056021c0018cdf002603a400c81c3001a054c044802981ba0122003c001007a01441a48029000e012c0e68003216600d401780d513622d3403b8b50806b00d40e6806d083226c41db853d003a302c0648037010a3302003c03d000201441a48006805300f40008051069201844008007811601b4046400180a6032c004805305ba003c05585170052001c023881b055a000442d404780a600a40308801001e00f40bb8287062e1f440bd81830fbe016c3da40018066337c1a28419007a014412f81770bbe0f5c02381130f6a05fc00087de8053002428b803d00a60b74019800f015605dc01a80570bbe0a1c163806f055a1eb40c3817f005201ac3ed406f80a600d402b82c7001e0a1c01e82dd006602ac0bb87b7030e05fc01487e100d712c40964007801e3f4c003406180a209843fa400781aa001c4004053801e009c0078033008601c4015803d02ee030c66f80be807301842b490788067002458e4029909e206400482ad0a2e012a007c00f0052000c01e8177088600e45228361136204d4019814f10d500ce85e80e6801f00f40288349001d00a601e8177008600a40198029008601c40ab800300d6159c20c841b02321274029806f113242f4004803d016e0d1c822869b0e522dd452f8b6900c241e4219843907fa17b423e80b50aa61e6a037c9b1007a10641db80530006110c0bb8687132a053c3e440538006110c420820300d6106408c80a30052010c001803d02ee02dc13087f5029a00d402980c880d7035401e8177029e474c00387be80bb187c2e94029807a05dc014814f23a61f4200fc01f16f900f60128a8c8043439c34d87190b0e145c8598aaf004247f2019c0a301d100861fe8e8f23dd006e77a869f0e2200f400e843100c60152007c06d005d002632681630012035400782031e2e006c028802102c6003c326807505d9008605c80330042025c12d4031840e0142007c00f0012038c028400f801203542fb802504061934040808300da003c03d831b05ba01bc16a826680130024012c1630037007c07340099002058c32680250036024c018800900ba17dc31385bf091501760b180310c9a0024176403182c6193402e401b900202340128801003604740128d3700a1009e069806a803700c4013864d097a0d5404787a31c0a2ffc18e829d003602fa013c64d004d00c6018864d013a01fc013409da3a6058c00184430f8a1f2405b834f0c0100c60b18003088600c418e8319013a29148e98fbd0f8a1f5c86086570fa502760b180030c9a027405b8601069e0d543e2882b0f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27785 : (runProg 6 (evenMask 217) (s27785,get4 s27785 0) p27785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h82 h85 h102 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have u46 := (R (R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108) u110 110)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have good : Claims4 f s27785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7092 u18 18) u82 82),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u37 Z1971 37),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5089,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1329 u18 18) u25 25),Z7290,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2411,(R Z3316 u120 120)⟩,⟨⟨Z593,(R (R Z5757 u56 56) u120 120),Z593,Z593⟩,⟨Z1518,(R (R Z7535 u18 18) u82 82),Z1518,Z1518⟩,Z2626,Z3604⟩,⟨⟨Z784,(R (R Z6866 u44 44) u108 108),Z784,Z784⟩,⟨Z1658,Z7765,Z1658,Z1658⟩,(R (R Z2803 u102 102) u120 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4838 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z7153 u44 44) u108 108),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u121 Z2093 121),Z3199⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z5187 u56 56) u120 120),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u91 Z1388 91),Z7440,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u46 Z2438 46),Z3376⟩,⟨⟨(R u13 Z672 13),(R (R Z5865 u56 56) u120 120),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1548,(R (R Z7558 u18 18) u82 82),Z1548,Z1548⟩,Z2657,Z3651⟩,⟨⟨(R Z824 u72 72),Z6936,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1787 u33 33),(R (R Z7799 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u121 Z2931 121),Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z7206 u18 18) u82 82),Z1181,Z1181⟩,(R (R Z2164 u108 108) u110 110),Z3257⟩,⟨⟨Z495,Z5452,Z495,Z495⟩,⟨(R u91 Z1425 91),(R (R Z7473 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2487 u108 108) u110 110),Z3437⟩,⟨⟨(R u46 Z690 46),(R (R Z6794 u18 18) u82 82),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1597 91),(R (R Z7669 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2694 u120 120),Z3722⟩,⟨⟨(R u91 Z971 91),Z6992,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,Z7845,Z1825,Z1825⟩,(R u121 Z2974 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4902 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1212,Z7254,Z1212,Z1212⟩,(R (R Z2325 u77 77) u110 110),(R Z3285 u56 56)⟩,⟨⟨(R u91 Z544 91),Z5587,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1502,(R (R Z7512 u18 18) u82 82),Z1502,Z1502⟩,Z2570,Z3522⟩,⟨⟨Z755,(R (R Z6832 u44 44) u108 108),Z755,Z755⟩,⟨Z1642,(R (R Z7717 u44 44) u108 108),Z1642,Z1642⟩,(R u101 Z2738 101),Z3784⟩,⟨⟨Z1032,Z7033,Z1032,Z1032⟩,(R Z1865 u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4814 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1099 21),Z7110,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2011,Z3158⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z5098 u56 56) u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1352,(R (R Z7402 u18 18) u82 82),Z1352,Z1352⟩,Z2418,Z3326⟩,⟨⟨Z605,(R (R Z5783 u56 56) u120 120),Z605,Z605⟩,⟨Z1524,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z1524,Z1524⟩,Z2636,Z3619⟩,⟨⟨(R Z799 u8 8),(R (R Z6887 u18 18) u82 82),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1734 u33 33) u38 38),Z7772,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,Z2819,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4850 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z7157 u44 44) u108 108),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u121 Z2106 121),(R Z3208 u110 110)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5373,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u27 Z1395 27),Z7449,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u46 Z2449 46),Z3384⟩,⟨⟨(R u13 Z676 13),(R (R Z6717 u18 18) u82 82),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u27 Z1554 27),(R (R Z7562 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2667,Z3666⟩,⟨⟨(R Z828 u72 72),(R (R Z6947 u18 18) u82 82),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1799,Z7810,Z1799,Z1799⟩,(R u121 Z2940 121),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4883 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z7212 u18 18) u82 82),Z1193,Z1193⟩,Z2170,(R Z3262 u123 123)⟩,⟨⟨Z499,(R (R Z5477 u56 56) u120 120),Z499,Z499⟩,⟨(R u91 Z1429 91),Z7482,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2519 121),Z3445⟩,⟨⟨Z711,(R (R Z6798 u18 18) u82 82),Z711,Z711⟩,⟨Z1620,Z7678,Z1620,Z1620⟩,(R Z2699 u120 120),Z3746⟩,⟨⟨(R u91 Z980 91),Z7001,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1834,(R u121 Z2978 121),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4909,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7261,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3294⟩,⟨⟨(R u91 Z554 91),Z5611,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R (R Z7519 u18 18) u82 82),Z1506,Z1506⟩,Z2581,Z3546⟩,⟨⟨Z760,(R (R Z6841 u44 44) u108 108),Z760,Z760⟩,⟨Z1646,(R (R Z7734 u44 44) u108 108),Z1646,Z1646⟩,Z2758,Z3810⟩,⟨⟨(R Z1036 u82 82),(R (R Z7046 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R Z1869 u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4823 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z7128,Z1109,Z1109⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u46 Z3174 46)⟩,⟨⟨Z343,Z5125,Z343,Z343⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7407 u18 18) u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2427,Z3341⟩,⟨⟨(R Z614 u108 108),Z5805,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1540,(R (R Z7544 u18 18) u82 82),Z1540,Z1540⟩,(R Z2644 u123 123),Z3635⟩,⟨⟨Z807,Z6902,Z807,Z807⟩,⟨Z1754,(R (R Z7779 u44 44) u108 108),Z1754,Z1754⟩,Z2845,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4857 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1152 21),(R (R Z7195 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u46 Z2122 46),Z3219⟩,⟨⟨Z475,(R (R Z5404 u56 56) u120 120),Z475,Z475⟩,⟨(R u27 Z1401 27),Z7457,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2469,Z3390⟩,⟨⟨(R u46 (R u13 Z680 13) 46),(R (R Z6741 u44 44) u108 108),(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨(R u27 Z1570 27),(R (R Z7645 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2677,Z3690⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7825 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z2948 57),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4887 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u85 85),Z7235,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2209,Z3267⟩,⟨⟨Z507,Z5506,Z507,Z507⟩,⟨(R u21 (R u13 Z1455 13) 21),Z7486,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,(R u121 Z2532 121),Z3469⟩,⟨⟨(R (R Z720 u77 77) u110 110),(R (R Z6803 u18 18) u82 82),(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1628,(R (R Z7698 u44 44) u108 108),Z1628,Z1628⟩,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨⟨Z1006,(R (R Z7009 u44 44) u108 108),Z1006,Z1006⟩,Z1848,(R u121 Z2982 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5010,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1238,(R (R Z7274 u44 44) u108 108),Z1238,Z1238⟩,(R u46 (R Z2355 u38 38) 46),Z3303⟩,⟨⟨Z560,Z5711,Z560,Z560⟩,⟨Z1510,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z1510,Z1510⟩,(R Z2591 u82 82),Z3564⟩,⟨⟨(R Z772 u77 77),(R (R Z6849 u44 44) u108 108),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1650,(R (R Z7741 u44 44) u108 108),Z1650,Z1650⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨Z1040,(R (R Z7083 u18 18) u82 82),Z1040,Z1040⟩,(R u101 Z1901 101),(R u57 Z3116 57),(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4831 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1135,(R (R Z7138 u44 44) u108 108),Z1135,Z1135⟩,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z3188⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5148,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1379 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2433 u103 103),Z3359⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R Z5849 u56 56) u120 120),(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨Z1544,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z1544,Z1544⟩,Z2649,Z3642⟩,⟨⟨Z815,Z6913,Z815,Z815⟩,⟨(R Z1762 u97 97),Z7788,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2856 u103 103) u120 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4862 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1162 21),Z7201,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u46 Z2136 46),Z3245⟩,⟨⟨Z486,Z5431,Z486,Z486⟩,⟨(R u91 Z1421 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2482 u108 108) u110 110),Z3417⟩,⟨⟨Z685,(R (R Z6757 u44 44) u108 108),Z685,Z685⟩,⟨(R u91 Z1590 91),(R (R Z7653 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2687,Z3696⟩,⟨⟨(R u27 Z954 27),Z6972,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1819,(R (R Z7829 u44 44) u108 108),Z1819,Z1819⟩,(R u57 Z2954 57),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),Z161,Z161⟩,⟨Z1201,(R (R Z7241 u44 44) u108 108),Z1201,Z1201⟩,(R (R Z2220 u108 108) u123 123),Z3274⟩,⟨⟨Z511,Z5545,Z511,Z511⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,Z2553,Z3508⟩,⟨⟨(R u13 Z726 13),Z6824,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1635,(R (R Z7713 u44 44) u108 108),Z1635,Z1635⟩,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨⟨(R Z1013 u18 18),(R (R Z7019 u44 44) u108 108),(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z1856,(R (R Z3075 u44 44) u59 59),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5051 u56 56) u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7283,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2403 u45 45),(R Z3312 u120 120)⟩,⟨⟨Z579,(R (R Z5739 u56 56) u120 120),Z579,Z579⟩,⟨Z1514,(R (R Z7530 u18 18) u82 82),Z1514,Z1514⟩,Z2600,Z3579⟩,⟨⟨Z778,(R (R Z6856 u44 44) u108 108),Z778,Z778⟩,⟨Z1654,(R (R Z7751 u44 44) u108 108),Z1654,Z1654⟩,Z2788,Z3821⟩,⟨⟨(R u21 Z1051 21),(R (R Z7087 u18 18) u82 82),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u37 Z1961 37),(R u121 Z3137 121),(R (R Z4800 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4810 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z7093 u18 18) u82 82),Z1095,Z1095⟩,(R u37 Z1972 37),(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5090,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1330 u25 25),(R (R Z7399 u18 18) u82 82),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2412,Z3317⟩,⟨⟨Z596,(R (R Z5775 u56 56) u120 120),Z596,Z596⟩,⟨Z1519,(R (R Z7536 u18 18) u82 82),Z1519,Z1519⟩,Z2627,Z3613⟩,⟨⟨Z789,(R (R Z6867 u44 44) u108 108),Z789,Z789⟩,⟨Z1712,Z7768,Z1712,Z1712⟩,(R Z2804 u102 102),Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z7154 u44 44) u108 108),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u121 Z2096 121),Z3202⟩,⟨⟨(R u65 Z434 65),(R (R Z5189 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),Z7444,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u46 Z2439 46),Z3378⟩,⟨⟨(R u13 Z673 13),(R (R Z5869 u56 56) u120 120),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1549,(R (R Z7559 u18 18) u82 82),Z1549,Z1549⟩,Z2661,Z3661⟩,⟨⟨(R Z825 u72 72),(R (R Z6939 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1788 u33 33),(R (R Z7800 u44 44) u108 108),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u121 Z2932 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4875 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,(R (R Z7207 u18 18) u82 82),Z1182,Z1182⟩,(R (R Z2165 u108 108) u110 110),(R Z3258 u123 123)⟩,⟨⟨Z496,Z5461,Z496,Z496⟩,⟨(R u91 Z1426 91),Z7479,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2490 57),Z3439⟩,⟨⟨(R u46 Z691 46),(R (R Z6795 u18 18) u82 82),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1598 91),(R (R Z7670 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2695 u120 120),Z3742⟩,⟨⟨(R u91 Z973 91),Z6993,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1828,Z7846,Z1828,Z1828⟩,(R u121 Z2975 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4903 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1222 u8 8),Z7255,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u46 Z2341 46),(R Z3288 u56 56)⟩,⟨⟨(R u91 Z546 91),(R (R Z5594 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1503,(R (R Z7513 u18 18) u82 82),Z1503,Z1503⟩,Z2573,Z3524⟩,⟨⟨Z757,Z6835,Z757,Z757⟩,⟨Z1643,Z7723,Z1643,Z1643⟩,(R u101 Z2740 101),Z3786⟩,⟨⟨Z1033,Z7036,Z1033,Z1033⟩,(R Z1866 u108 108),(R Z3100 u123 123),(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4815 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1103 21),(R (R Z7111 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R (R Z2032 u38 38) u56 56),(R u46 Z3166 46)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5100,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7403 u18 18) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2420,Z3327⟩,⟨⟨Z608,(R (R Z5784 u56 56) u120 120),Z608,Z608⟩,⟨Z1525,(R (R Z7541 u18 18) u82 82),Z1525,Z1525⟩,Z2639,Z3620⟩,⟨⟨(R Z801 u8 8),Z6891,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1735 u33 33) u38 38),Z7774,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R Z2827 u56 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4852 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u82 82),(R (R Z7188 u18 18) u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u121 Z2109 121),(R Z3209 u110 110)⟩,⟨⟨Z459,(R (R Z5378 u56 56) u120 120),Z459,Z459⟩,⟨(R u27 Z1397 27),Z7451,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u46 Z2450 46),Z3385⟩,⟨⟨(R u13 Z677 13),(R (R Z6724 u44 44) u108 108),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u27 Z1558 27),(R (R Z7566 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2670 u56 56),Z3668⟩,⟨⟨(R Z829 u72 72),(R (R Z6948 u18 18) u82 82),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1801,Z7811,Z1801,Z1801⟩,(R u121 Z2942 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4884 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R (R Z7213 u18 18) u82 82),Z1194,Z1194⟩,Z2181,(R Z3263 u123 123)⟩,⟨⟨Z501,(R (R Z5495 u56 56) u120 120),Z501,Z501⟩,⟨(R u91 Z1430 91),Z7483,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2523 121),Z3446⟩,⟨⟨Z714,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z714,Z714⟩,⟨Z1621,Z7680,Z1621,Z1621⟩,Z2700,Z3747⟩,⟨⟨(R u91 Z982 91),(R (R Z7002 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,Z1837,(R u121 Z2979 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4912,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,Z7263,Z1228,Z1228⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3296⟩,⟨⟨(R u91 Z555 91),(R (R Z5649 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R (R Z7520 u18 18) u82 82),Z1507,Z1507⟩,Z2584,Z3547⟩,⟨⟨Z768,Z6845,Z768,Z768⟩,⟨Z1647,Z7737,Z1647,Z1647⟩,(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨(R Z1037 u82 82),(R (R Z7068 u18 18) u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R Z1870 u108 108),(R u57 Z3106 57),(R (R Z4789 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4824 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R Z7130 u44 44) u108 108),Z1110,Z1110⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u46 Z3178 46)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5127,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1365 27),(R (R Z7408 u18 18) u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2429 u103 103),Z3351⟩,⟨⟨(R Z616 u108 108),(R (R Z5812 u56 56) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1541,(R (R Z7545 u18 18) u82 82),Z1541,Z1541⟩,(R Z2645 u123 123),Z3637⟩,⟨⟨Z809,Z6906,Z809,Z809⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7780 u44 44) u108 108),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2847,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4858 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,Z7198,Z1155,Z1155⟩,(R u46 Z2124 46),(R Z3232 u59 59)⟩,⟨⟨Z480,(R (R Z5408 u56 56) u120 120),Z480,Z480⟩,⟨(R u27 Z1402 27),(R (R Z7461 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2470,Z3412⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z6749,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨(R u91 Z1584 91),Z7647,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2681,Z3691⟩,⟨⟨Z936,(R (R Z6954 u18 18) u82 82),Z936,Z936⟩,⟨(R Z1815 u97 97),(R (R Z7826 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2950 57),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4888 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u85 85),Z7236,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2214,Z3268⟩,⟨⟨Z508,Z5507,Z508,Z508⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z7502 u18 18) u82 82),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,(R Z2537 u97 97),Z3470⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R (R Z6804 u18 18) u82 82),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1629,Z7700,Z1629,Z1629⟩,(R u37 Z2712 37),Z3754⟩,⟨⟨Z1008,Z7012,Z1008,Z1008⟩,Z1850,Z2998,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5015,Z247,Z247⟩,⟨(R Z1249 u120 120),(R (R Z7275 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2382,Z3306⟩,⟨⟨Z565,(R (R Z5713 u56 56) u120 120),Z565,Z565⟩,⟨Z1511,(R (R Z7526 u18 18) u82 82),Z1511,Z1511⟩,(R Z2592 u82 82),Z3569⟩,⟨⟨(R Z773 u77 77),Z6851,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1651,Z7743,Z1651,Z1651⟩,(R (R Z2779 u38 38) u56 56),Z3817⟩,⟨⟨(R Z1041 u82 82),(R (R Z7084 u18 18) u82 82),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u57 Z3118 57),(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z35,Z35⟩,⟨Z1136,Z7141,Z1136,Z1136⟩,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z3193⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5161 u56 56) u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1380 91),Z7430,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2434 u103 103),Z3372⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R Z5853 u56 56) u120 120),(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨Z1545,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z1545,Z1545⟩,Z2651,Z3644⟩,⟨⟨Z816,Z6916,Z816,Z816⟩,⟨(R (R Z1763 u97 97) u102 102),Z7789,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2857 u103 103) u120 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1164 21),(R (R Z7203 u18 18) u82 82),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2141 u44 44),Z3246⟩,⟨⟨Z488,Z5432,Z488,Z488⟩,⟨(R u91 Z1422 91),(R (R Z7470 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2483 u108 108) u110 110),Z3420⟩,⟨⟨(R u46 Z686 46),(R (R Z6779 u18 18) u82 82),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1591 91),Z7655,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3713⟩,⟨⟨(R u91 Z964 91),(R (R Z6975 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1821,(R (R Z7830 u44 44) u108 108),Z1821,Z1821⟩,(R u57 Z2955 57),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1202,Z7244,Z1202,Z1202⟩,(R (R Z2221 u108 108) u123 123),Z3277⟩,⟨⟨(R u27 Z518 27),(R (R Z5555 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z7507 u18 18) u82 82),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,Z2558,Z3509⟩,⟨⟨(R u13 Z728 13),Z6826,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1636,(R (R Z7714 u44 44) u108 108),Z1636,Z1636⟩,(R u101 Z2729 101),Z3776⟩,⟨⟨Z1021,(R (R Z7020 u44 44) u108 108),Z1021,Z1021⟩,Z1857,(R (R Z3076 u44 44) u59 59),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5057,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7284,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2404 u45 45),Z3313⟩,⟨⟨(R Z588 u44 44),(R (R Z5747 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1515,(R (R Z7531 u18 18) u82 82),Z1515,Z1515⟩,(R Z2616 u59 59),Z3598⟩,⟨⟨Z780,Z6859,Z780,Z780⟩,⟨Z1655,(R (R Z7752 u44 44) u108 108),Z1655,Z1655⟩,Z2797,Z3823⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u37 Z1962 37),(R u121 Z3138 121),(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4811 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1097 21),(R (R Z7094 u18 18) u82 82),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u37 Z1973 37),(R u121 Z3150 121)⟩,⟨⟨Z300,Z5091,Z300,Z300⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z7400 u18 18) u82 82),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,Z2414,Z3321⟩,⟨⟨Z602,Z5776,Z602,Z602⟩,⟨Z1520,(R (R Z7537 u18 18) u82 82),Z1520,Z1520⟩,Z2630,Z3615⟩,⟨⟨Z790,(R (R Z6868 u44 44) u108 108),Z790,Z790⟩,⟨Z1726,(R (R Z7769 u44 44) u108 108),Z1726,Z1726⟩,(R (R Z2805 u102 102) u120 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z7155 u44 44) u108 108),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u121 Z2100 121),(R Z3205 u110 110)⟩,⟨⟨(R u65 Z441 65),Z5352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7446 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2443,Z3380⟩,⟨⟨(R u13 Z674 13),(R (R Z5870 u56 56) u120 120),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1550,(R (R Z7560 u18 18) u82 82),Z1550,Z1550⟩,Z2662,Z3663⟩,⟨⟨Z826,Z6942,Z826,Z826⟩,⟨(R Z1789 u33 33),(R (R Z7801 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u121 Z2933 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4876 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z1183,Z1183⟩,(R (R Z2166 u108 108) u110 110),(R Z3259 u123 123)⟩,⟨⟨Z497,Z5462,Z497,Z497⟩,⟨(R u91 Z1427 91),Z7480,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2493 57),Z3441⟩,⟨⟨Z708,(R (R Z6796 u18 18) u82 82),Z708,Z708⟩,⟨Z1606,(R (R Z7671 u44 44) u108 108),Z1606,Z1606⟩,(R Z2696 u120 120),Z3743⟩,⟨⟨(R u91 Z977 91),(R (R Z6994 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z1830,(R u121 Z2976 121),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4905,Z187,Z187⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7258 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u46 Z2342 46),Z3291⟩,⟨⟨(R u91 Z548 91),Z5596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z1504,Z1504⟩,Z2578,Z3525⟩,⟨⟨Z758,Z6837,Z758,Z758⟩,⟨Z1644,Z7727,Z1644,Z1644⟩,(R Z2748 u85 85),Z3789⟩,⟨⟨Z1034,(R (R Z7039 u18 18) u82 82),Z1034,Z1034⟩,Z1867,(R (R Z3101 u108 108) u123 123),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4819 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 Z1104 21),(R (R Z7121 u44 44) u108 108),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2033 u8 8) u38 38),(R u46 Z3172 46)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5115,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2421,Z3337⟩,⟨⟨Z612,Z5800,Z612,Z612⟩,⟨Z1535,(R (R Z7542 u18 18) u82 82),Z1535,Z1535⟩,(R Z2641 u123 123),Z3632⟩,⟨⟨(R Z803 u8 8),(R (R Z6894 u44 44) u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7777 u44 44) u108 108),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R Z2829 u56 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z7191,Z1148,Z1148⟩,(R Z2112 u97 97),(R Z3210 u110 110)⟩,⟨⟨Z463,Z5384,Z463,Z463⟩,⟨(R u27 Z1398 27),Z7452,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u46 Z2451 46),Z3386⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z6726,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨(R u27 Z1559 27),(R (R Z7636 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2672 u56 56),Z3670⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6949 u18 18) u82 82),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7823 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u85 85),(R (R Z7214 u18 18) u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R Z2193 u44 44) u59 59),Z3264⟩,⟨⟨Z504,(R (R Z5504 u56 56) u120 120),Z504,Z504⟩,⟨Z1446,Z7484,Z1446,Z1446⟩,(R u121 Z2525 121),Z3447⟩,⟨⟨(R Z718 u77 77),(R (R Z6801 u18 18) u82 82),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1622,(R (R Z7690 u44 44) u108 108),Z1622,Z1622⟩,(R u37 Z2703 37),Z3749⟩,⟨⟨Z989,Z7005,Z989,Z989⟩,Z1845,(R u121 Z2980 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z4948 u56 56) u120 120),Z191,Z191⟩,⟨Z1229,(R (R Z7265 u44 44) u108 108),Z1229,Z1229⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3300⟩,⟨⟨(R u91 Z557 91),Z5661,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,(R (R Z7522 u18 18) u82 82),Z1508,Z1508⟩,(R Z2589 u82 82),Z3550⟩,⟨⟨Z770,Z6846,Z770,Z770⟩,⟨Z1648,Z7739,Z1648,Z1648⟩,(R (R Z2776 u38 38) u56 56),Z3813⟩,⟨⟨(R Z1038 u82 82),Z7071,(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u37 Z1880 37),(R u57 Z3110 57),(R (R Z4790 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4826 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,Z7134,Z1111,Z1111⟩,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3180⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5136,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1372 27),(R (R Z7409 u18 18) u82 82),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2430 u103 103),Z3352⟩,⟨⟨(R Z617 u108 108),(R (R Z5813 u56 56) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1542,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z1542,Z1542⟩,(R Z2646 u123 123),Z3639⟩,⟨⟨Z810,Z6907,Z810,Z810⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7781 u44 44) u108 108),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R (R Z2853 u103 103) u120 120),Z3864⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4859 u8 8) u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1158,Z7199,Z1158,Z1158⟩,(R u46 Z2134 46),(R Z3233 u59 59)⟩,⟨⟨Z481,(R (R Z5412 u56 56) u120 120),Z481,Z481⟩,⟨(R u27 Z1403 27),Z7463,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2471,Z3413⟩,⟨⟨Z682,(R (R Z6750 u18 18) u82 82),Z682,Z682⟩,⟨(R u91 Z1585 91),Z7649,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2682,Z3692⟩,⟨⟨(R u27 Z941 27),(R (R Z6955 u18 18) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7827 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2951 57),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),Z139,Z139⟩,⟨Z1199,Z7238,Z1199,Z1199⟩,(R (R Z2217 u108 108) u123 123),Z3270⟩,⟨⟨Z509,Z5508,Z509,Z509⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7503 u18 18) u82 82),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2541,Z3472⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R Z6805 u18 18) u82 82),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1631,Z7701,Z1631,Z1631⟩,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨⟨Z1009,(R (R Z7017 u44 44) u108 108),Z1009,Z1009⟩,Z1851,Z3052,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5043 u56 56) u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7276 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2388,Z3309⟩,⟨⟨Z570,(R (R Z5721 u56 56) u120 120),Z570,Z570⟩,⟨Z1512,(R (R Z7528 u18 18) u82 82),Z1512,Z1512⟩,(R Z2593 u82 82),Z3572⟩,⟨⟨(R Z774 u77 77),Z6852,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1652,(R (R Z7749 u44 44) u108 108),Z1652,Z1652⟩,Z2784,Z3818⟩,⟨⟨(R u21 Z1047 21),(R (R Z7085 u18 18) u82 82),(R u21 Z1047 21),(R u21 Z1047 21)⟩,(R u37 Z1959 37),(R u121 Z3132 121),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4835 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z7144,Z1137,Z1137⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),Z3195⟩,⟨⟨Z406,(R (R Z5179 u56 56) u120 120),Z406,Z406⟩,⟨(R u91 Z1381 91),Z7434,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2435,Z3373⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R Z5857 u56 56) u120 120),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨Z1546,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),Z1546,Z1546⟩,Z2655,Z3645⟩,⟨⟨Z819,(R (R Z6932 u18 18) u82 82),Z819,Z819⟩,⟨Z1765,Z7794,Z1765,Z1765⟩,(R u57 Z2926 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4866 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z7204 u18 18) u82 82),Z1167,Z1167⟩,Z2152,Z3247⟩,⟨⟨Z491,Z5441,Z491,Z491⟩,⟨(R u91 Z1423 91),(R (R Z7471 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2484 u108 108) u110 110),Z3432⟩,⟨⟨(R u46 Z687 46),(R (R Z6786 u44 44) u108 108),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1592 91),(R (R Z7660 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2689,Z3716⟩,⟨⟨(R u91 Z967 91),Z6977,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,(R (R Z7831 u44 44) u108 108),Z1822,Z1822⟩,(R u57 Z2956 57),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1203,Z7245,Z1203,Z1203⟩,(R u101 Z2313 101),Z3280⟩,⟨⟨(R u27 Z522 27),(R (R Z5577 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R (R Z7509 u18 18) u82 82),Z1500,Z1500⟩,(R Z2563 u18 18),Z3517⟩,⟨⟨Z733,Z6827,Z733,Z733⟩,⟨Z1640,(R (R Z7715 u44 44) u108 108),Z1640,Z1640⟩,(R u101 Z2732 101),Z3780⟩,⟨⟨Z1022,(R (R Z7021 u44 44) u108 108),Z1022,Z1022⟩,Z1860,Z3089,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5073,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1307,Z7285,Z1307,Z1307⟩,(R Z2406 u45 45),(R Z3314 u120 120)⟩,⟨⟨(R Z589 u44 44),(R (R Z5749 u56 56) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1516,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z1516,Z1516⟩,Z2621,Z3599⟩,⟨⟨Z781,(R (R Z6864 u44 44) u108 108),Z781,Z781⟩,⟨Z1656,(R (R Z7753 u44 44) u108 108),Z1656,Z1656⟩,(R (R Z2800 u102 102) u120 120),Z3824⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7090 u18 18) u82 82),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u37 Z1969 37),(R u121 Z3142 121),(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4812 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1098 21),Z7108,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u37 Z1974 37),Z3155⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5092,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1345,(R (R Z7401 u18 18) u82 82),Z1345,Z1345⟩,Z2415,Z3322⟩,⟨⟨Z603,(R (R Z5779 u56 56) u120 120),Z603,Z603⟩,⟨Z1521,(R (R Z7538 u18 18) u82 82),Z1521,Z1521⟩,Z2632,Z3616⟩,⟨⟨Z796,Z6876,Z796,Z796⟩,⟨(R (R Z1733 u33 33) u38 38),Z7771,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,Z2806,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4847 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u85 85),(R (R Z7156 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u121 Z2102 121),(R Z3207 u110 110)⟩,⟨⟨(R u65 Z447 65),Z5371,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z7448,Z1394,Z1394⟩,Z2444,Z3382⟩,⟨⟨(R u46 (R u13 Z675 13) 46),(R (R Z5871 u56 56) u120 120),(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨Z1552,(R (R Z7561 u18 18) u82 82),Z1552,Z1552⟩,Z2663,Z3665⟩,⟨⟨(R Z827 u72 72),Z6943,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1791 u33 33),(R (R Z7802 u44 44) u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u121 Z2939 121),Z3891⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,(R (R Z7210 u18 18) u82 82),Z1184,Z1184⟩,(R (R Z2169 u108 108) u110 110),(R Z3260 u123 123)⟩,⟨⟨Z498,Z5463,Z498,Z498⟩,⟨(R u91 Z1428 91),Z7481,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3443⟩,⟨⟨Z709,(R (R Z6797 u18 18) u82 82),Z709,Z709⟩,⟨Z1614,(R (R Z7672 u44 44) u108 108),Z1614,Z1614⟩,(R Z2698 u120 120),Z3745⟩,⟨⟨(R u91 Z979 91),Z6999,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1831,(R u121 Z2977 121),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4906,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7260,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u46 Z2348 46),Z3293⟩,⟨⟨(R u91 Z550 91),Z5606,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,(R (R Z7518 u18 18) u82 82),Z1505,Z1505⟩,Z2579,Z3545⟩,⟨⟨Z759,Z6840,Z759,Z759⟩,⟨Z1645,Z7733,Z1645,Z1645⟩,Z2753,Z3799⟩,⟨⟨Z1035,Z7041,Z1035,Z1035⟩,(R Z1868 u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1105 21),Z7124,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3173⟩,⟨⟨(R Z326 u5 5),Z5116,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7406 u18 18) u82 82),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2424,Z3339⟩,⟨⟨(R Z613 u108 108),(R (R Z5803 u56 56) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1537,(R (R Z7543 u18 18) u82 82),Z1537,Z1537⟩,(R Z2642 u123 123),Z3633⟩,⟨⟨Z804,Z6899,Z804,Z804⟩,⟨Z1752,(R (R Z7778 u44 44) u108 108),Z1752,Z1752⟩,(R Z2830 u56 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4856 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1151 21),Z7192,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2117,Z3211⟩,⟨⟨Z471,(R (R Z5399 u56 56) u120 120),Z471,Z471⟩,⟨(R u27 Z1399 27),(R (R Z7454 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2455,Z3388⟩,⟨⟨(R u13 Z679 13),(R (R Z6734 u18 18) u82 82),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u27 Z1566 27),Z7643,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2676,Z3689⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6951 u18 18) u82 82),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7824 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z2947 57),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4886 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u85 85),(R (R Z7231 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2207,Z3265⟩,⟨⟨Z506,(R (R Z5505 u56 56) u120 120),Z506,Z506⟩,⟨Z1447,Z7485,Z1447,Z1447⟩,(R u121 Z2529 121),Z3449⟩,⟨⟨(R (R Z719 u77 77) u110 110),(R (R Z6802 u18 18) u82 82),(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1626,Z7696,Z1626,Z1626⟩,(R u37 Z2708 37),Z3750⟩,⟨⟨Z995,Z7008,Z995,Z995⟩,Z1847,(R u121 Z2981 121),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4987 u56 56) u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1232,(R (R Z7273 u44 44) u108 108),Z1232,Z1232⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3302⟩,⟨⟨(R u91 Z558 91),(R (R Z5694 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R (R Z7523 u18 18) u82 82),Z1509,Z1509⟩,(R Z2590 u82 82),Z3563⟩,⟨⟨(R Z771 u77 77),Z6848,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1649,Z7740,Z1649,Z1649⟩,(R (R Z2777 u38 38) u56 56),Z3814⟩,⟨⟨(R Z1039 u82 82),(R (R Z7075 u44 44) u108 108),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45),(R u57 Z3112 57),(R (R Z4791 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z7135,Z1115,Z1115⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),Z3186⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5146,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7410 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2432 u103 103),Z3353⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R Z5848 u56 56) u120 120),(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨Z1543,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),Z1543,Z1543⟩,Z2647,Z3641⟩,⟨⟨Z813,(R (R Z6910 u44 44) u108 108),Z813,Z813⟩,⟨(R (R Z1761 u97 97) u102 102),Z7787,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R (R Z2855 u103 103) u120 120),Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4861 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1160 21),Z7200,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u46 Z2135 46),Z3239⟩,⟨⟨Z484,(R (R Z5427 u56 56) u120 120),Z484,Z484⟩,⟨(R u27 Z1404 27),Z7467,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2481,Z3415⟩,⟨⟨(R u46 Z684 46),Z6752,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1586 91),Z7650,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2683,Z3694⟩,⟨⟨(R u27 Z945 27),(R (R Z6957 u18 18) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,(R (R Z7828 u44 44) u108 108),Z1818,Z1818⟩,(R u57 Z2953 57),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4891 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1200 u85 85),Z7239,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R (R Z2219 u108 108) u123 123),Z3271⟩,⟨⟨Z510,(R (R Z5538 u56 56) u120 120),Z510,Z510⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z7504 u18 18) u82 82),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,Z2547,Z3475⟩,⟨⟨Z724,(R (R Z6822 u44 44) u108 108),Z724,Z724⟩,⟨Z1634,(R (R Z7705 u44 44) u108 108),Z1634,Z1634⟩,(R u37 (R u21 Z2719 21) 37),Z3757⟩,⟨⟨(R Z1011 u18 18),(R (R Z7018 u44 44) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z1854,(R Z3074 u59 59),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5047 u56 56) u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7277 u44 44) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2389,(R Z3311 u120 120)⟩,⟨⟨Z576,(R (R Z5734 u56 56) u120 120),Z576,Z576⟩,⟨Z1513,(R (R Z7529 u18 18) u82 82),Z1513,Z1513⟩,Z2594,Z3578⟩,⟨⟨Z777,Z6854,Z777,Z777⟩,⟨Z1653,(R (R Z7750 u44 44) u108 108),Z1653,Z1653⟩,Z2786,Z3820⟩,⟨⟨(R u21 Z1049 21),(R (R Z7086 u18 18) u82 82),(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u37 Z1960 37),(R u121 Z3136 121),(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4836 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R (R Z7145 u44 44) u108 108),Z1141,Z1141⟩,(R u57 Z2067 57),Z3197⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z5183 u56 56) u120 120),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u91 Z1387 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u46 Z2437 46),Z3375⟩,⟨⟨Z671,(R (R Z5863 u56 56) u120 120),Z671,Z671⟩,⟨Z1547,(R (R Z7557 u18 18) u82 82),Z1547,Z1547⟩,Z2656,Z3649⟩,⟨⟨Z822,Z6935,Z822,Z822⟩,⟨Z1773,(R (R Z7798 u44 44) u108 108),Z1773,Z1773⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4869 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z7205 u18 18) u82 82),Z1180,Z1180⟩,Z2163,Z3251⟩,⟨⟨Z492,Z5443,Z492,Z492⟩,⟨(R u91 Z1424 91),(R (R Z7472 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2485 u110 110),Z3433⟩,⟨⟨(R u46 Z689 46),Z6789,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1596 91),(R (R Z7668 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2693,Z3721⟩,⟨⟨(R u91 Z970 91),(R (R Z6985 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1824,(R (R Z7832 u44 44) u108 108),Z1824,Z1824⟩,(R u121 Z2973 121),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1206,(R (R Z7250 u44 44) u108 108),Z1206,Z1206⟩,(R u101 Z2316 101),Z3283⟩,⟨⟨(R u27 Z531 27),(R (R Z5583 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1501,(R (R Z7510 u18 18) u82 82),Z1501,Z1501⟩,Z2568,Z3519⟩,⟨⟨(R u13 Z739 13),Z6829,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1641,(R (R Z7716 u44 44) u108 108),Z1641,Z1641⟩,(R u101 Z2734 101),Z3783⟩,⟨⟨Z1025,Z7029,Z1025,Z1025⟩,Z1863,Z3096,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5084 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1328 u18 18) u25 25),Z7289,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,Z2409,(R Z3315 u120 120)⟩,⟨⟨Z592,Z5755,Z592,Z592⟩,⟨Z1517,(R (R Z7534 u18 18) u82 82),Z1517,Z1517⟩,Z2623,Z3602⟩,⟨⟨Z783,(R (R Z6865 u44 44) u108 108),Z783,Z783⟩,⟨Z1657,Z7761,Z1657,Z1657⟩,(R (R Z2802 u102 102) u120 120),Z3825⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7091 u18 18) u82 82),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u37 Z1970 37),(R u121 Z3143 121),(R (R Z4803 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27785 ok27785)
