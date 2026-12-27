import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428505099) (lf 57349) (lf 57349)) (node (lf 106114751783081) (lf 140752387571806) (lf 106114751783081) (lf 106114751783081)) (lf 53332690001951) (lf 2105473)) (node (node (lf 1728659) (lf 131956831551590) (lf 1728659) (lf 1728659)) (lf 8523341883) (lf 9003074085041039229124) (lf 3211569)) (node (node (lf 14832345229) (lf 9298167925027583557696) (lf 14832345229) (lf 14832345229)) (lf 128106595147913) (lf 132507057823949) (lf 3424633)) (node (node (lf 15503532199) (lf 107761535320076) (lf 15503532199) (lf 15503532199)) (lf 1098999269653364932) (lf 16980549845) (lf 954870334661230632))) (node (node (node (lf 4764803079) (lf 1144050657881211000) (lf 4764803079) (lf 4764803079)) (node (lf 8855234388183685070992) (lf 9445723845626832846880) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6510338141) (lf 141304358969537)) (node (node (lf 116560313417874) (lf 1080950782456741916) (lf 116560313417874) (lf 116560313417874)) (lf 70922862469153) (lf 66527500755045) (lf 3522875)) (node (node (lf 999903581619609754) (lf 1117024663345496150) (lf 999903581619609754) (lf 999903581619609754)) (lf 1695939) (lf 140203907735759) (lf 107212585435160)) (node (node (lf 15637815465) (lf 130852219371546) (lf 15637815465) (lf 15637815465)) (lf 6510272537) (lf 8389615723) (lf 1116999921649516590))) (node (node (node (lf 110511187435657) (lf 131952670801960) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639465) (lf 9445732885811436437596) (lf 3825639465) (lf 3825639465)) (lf 141302345474209) (lf 9482770506747171569856)) (node (node (lf 10805780631) (lf 8265105201110486532124) (lf 10805780631) (lf 10805780631)) (lf 1153027619828400288) (lf 132506789388489) (lf 3211601)) (node (node (lf 106113677910161) (lf 87970057289736) (lf 106113677910161) (lf 106113677910161)) (lf 909391) (lf 141303419363505) (lf 16107307019)) (node (node (lf 1450157) (lf 129754184122416) (lf 1450157) (lf 1450157)) (lf 14832853147) (lf 68727329366109) (lf 963877535526600768))) (node (node (node (lf 112160656195725) (lf 16107765904) (lf 112160656195725) (lf 112160656195725)) (lf 16711622825) (lf 64328477483077) (lf 3162395)) (node (node (lf 981886983818403986) (lf 7822257249148155150376) (lf 981886983818403986) (lf 981886983818403986)) (lf 1026932878649893058) (lf 16846266603) (lf 3539303)) (node (node (lf 8265006124671490523280) (lf 84671790792716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14698602707) (lf 2007157) (lf 878307490923020316)) (node (node (lf 11879702695) (lf 130855037943876) (lf 11879702695) (lf 11879702695)) (lf 12839492374438441861148) (lf 2089087) (lf 136352865214584)))) (node (node (node (node (lf 155655) (lf 1135030264486920288) (lf 155655) (lf 155655)) (node (lf 132504104607919) (lf 140753461313646) (lf 132504104607919) (lf 132504104607919)) (lf 140202833862871) (lf 70927023808609)) (node (node (lf 12147957907) (lf 1135043455203901560) (lf 12147957907) (lf 12147957907)) (lf 12953575611) (lf 13208337187768711561254) (lf 3424565)) (node (node (lf 52229017165851) (lf 1144046259633373248) (lf 52229017165851) (lf 52229017165851)) (lf 1044945627757707400) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 1035923583082487942) (lf 8117459182130410602508) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 122609976631495) (lf 16443416757) (lf 1116999921246863400))) (node (node (node (lf 13355901063) (lf 1008892088102420508) (lf 13355901063) (lf 13355901063)) (node (lf 169332575764533) (lf 108864805060676) (lf 169332575764533) (lf 169332575764533)) (lf 8657838175) (lf 141304224751857)) (node (node (lf 5838675991) (lf 8486258964412544385052) (lf 5838675991) (lf 5838675991)) (lf 106115691323553) (lf 1621353597059760168) (lf 3522881)) (node (node (lf 18144022470681) (lf 9298276029010826690656) (lf 18144022470681) (lf 18144022470681)) (lf 1925315) (lf 140203773255855) (lf 107213659177000)) (node (node (lf 128105521225897) (lf 108862389141536) (lf 128105521225897) (lf 128105521225897)) (lf 8120868889) (lf 16980599019) (lf 1008913530995081268))) (node (node (node (lf 900803498022609030) (lf 109962840899630) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362543129) (lf 140752589668512) (lf 3252619)) (node (node (lf 12416458905) (lf 8486529180390187106332) (lf 12416458905) (lf 12416458905)) (lf 811075) (lf 136905372803273) (lf 3342673)) (node (node (lf 123705863938201) (lf 120955406614536) (lf 123705863938201) (lf 123705863938201)) (lf 14966972615) (lf 141303419314353) (lf 138551552508028)) (node (node (lf 1941677) (lf 1622086) (lf 1941677) (lf 1941677)) (lf 14698569883) (lf 141304224768237) (lf 131954483134528))) (node (node (node (lf 88520417976457) (lf 1008922874427998292) (lf 88520417976457) (lf 88520417976457)) (lf 1414197357364863002) (lf 130307497681093) (lf 3359007)) (node (node (lf 51129505521691) (lf 1080990365681238056) (lf 51129505521691) (lf 51129505521691)) (lf 12027664488512300269574) (lf 1958123) (lf 3309933)) (node (node (lf 15369412781) (lf 107761535320076) (lf 15369412781) (lf 15369412781)) (lf 1744981) (lf 8121131061) (lf 1008913529384468508)) (node (node (lf 16040452263) (lf 127556637229126) (lf 16040452263) (lf 16040452263)) (lf 139103322218709) (lf 141304358985967) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 1135032463510175844) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 120956614574106) (lf 132504104607917) (lf 132504104607917)) (lf 140202699579551) (lf 70926889590849)) (node (node (lf 14295670931) (lf 8265096191712208519192) (lf 14295670931) (lf 14295670931)) (lf 12819325103) (lf 128108608413863) (lf 3408183)) (node (node (lf 88521357615255) (lf 131956832010342) (lf 88521357615255) (lf 88521357615255)) (lf 745551) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 10920940896786848227366) (lf 8781641047976964751372) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 122060220809366) (lf 141303956283625) (lf 963877534184423468))) (node (node (node (lf 1188963496369373188) (lf 1134992877669023772) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564857) (lf 130855172161606) (lf 1564857) (lf 1564857)) (lf 8657838173) (lf 141304224686273)) (node (node (lf 10671546515) (lf 900815593455075356) (lf 10671546515) (lf 10671546515)) (lf 141300197695665) (lf 128108608659625) (lf 3260741)) (node (node (lf 53330676293657) (lf 1117024664285020260) (lf 53330676293657) (lf 53330676293657)) (lf 15906480325) (lf 9372026984762365821102) (lf 107214867136570)) (node (node (lf 12483674284) (lf 130852622024736) (lf 12483674284) (lf 12483674284)) (lf 6376104027) (lf 17114816731) (lf 1135014320561684532))) (node (node (node (lf 106507) (lf 1008908580776837178) (lf 106507) (lf 106507)) (lf 8120639513) (lf 15504023779) (lf 3211529)) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (lf 1859779) (lf 9150666052579048063144) (lf 3162463)) (node (node (lf 106113677861009) (lf 130851011411976) (lf 106113677861009) (lf 106113677861009)) (lf 22549364814) (lf 1153054011597586608) (lf 109964250251288)) (node (node (lf 130304007577741) (lf 1933420) (lf 130304007577741) (lf 130304007577741)) (lf 68725718605909) (lf 141304224719069) (lf 116561655914580))) (node (node (node (lf 87970662154376) (lf 1008923973939626070) (lf 87970662154376) (lf 87970662154376)) (lf 137451705688218) (lf 15906709733) (lf 3408169)) (node (node (lf 10805813403) (lf 1080987067414741036) (lf 10805813403) (lf 10805813403)) (lf 127008023044231) (lf 68726792478821) (lf 3359091)) (node (node (lf 15302295724) (lf 127552744914956) (lf 15302295724) (lf 15302295724)) (lf 7852499029) (lf 7852564565) (lf 878307491057238046)) (node (node (lf 26941189365801) (lf 122060555403356) (lf 26941189365801) (lf 26941189365801)) (lf 9298167940976811344076) (lf 141304358756543) (lf 1008923977362178134)))) (node (node (node (node (lf 4630618117) (lf 136355549569144) (lf 4630618117) (lf 4630618117)) (node (lf 132503030800529) (lf 120957017227296) (lf 132503030800529) (lf 132503030800529)) (lf 9371954918371161129118) (lf 141304359002353)) (node (node (lf 14295670941) (lf 9150593950447406153752) (lf 14295670941) (lf 14295670941)) (lf 17114325167) (lf 1071984270166999206) (lf 3391803)) (node (node (lf 122608365609119) (lf 8265105231896812109908) (lf 122608365609119) (lf 122608365609119)) (lf 1695949) (lf 13503516619794991923246) (lf 3408255)) (node (node (lf 15637749927) (lf 107762474844186) (lf 15637749927) (lf 15637749927)) (lf 6510272597) (lf 136905574121656) (lf 109964250431534))) (node (node (node (lf 84122371432583) (lf 131951999713310) (lf 84122371432583) (lf 84122371432583)) (node (lf 1564823) (lf 9445777908613570691140) (lf 1564823) (lf 1564823)) (lf 8657838113) (lf 141303956119745)) (node (node (lf 14429642887) (lf 1026930676673052700) (lf 14429642887) (lf 14429642887)) (lf 1153027620231119024) (lf 136904835915977) (lf 3227975)) (node (node (lf 123705863954589) (lf 1144052859924365436) (lf 123705863954589) (lf 123705863954589)) (lf 15906480269) (lf 141303419363565) (lf 117660831580246)) (node (node (lf 15704998062) (lf 108863462883376) (lf 15704998062) (lf 15704998062)) (lf 8255135771) (lf 2072701) (lf 131954483085370))) (node (node (node (lf 1206988890263601156) (lf 131954281414720) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12953526441) (lf 59930430972003) (lf 3195149)) (node (node (lf 85232590957988797898440714) (lf 9298275991627431346204) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1459221259480481796) (lf 7449976939) (lf 3457381)) (node (node (lf 8264866511433774596240) (lf 120955406614536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 2752608) (lf 2007251) (lf 1026927927625547800)) (node (node (lf 1360121175547961382) (lf 120959433146436) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 68725987057693) (lf 1153060609606975708) (lf 126457260564582))) (node (node (node (lf 792721505079361672) (lf 1117015862554853472) (lf 792721505079361672) (lf 792721505079361672)) (lf 4362592287) (lf 134706081079493) (lf 3440941)) (node (node (lf 14832345243) (lf 9150539925943575281722) (lf 14832345243) (lf 14832345243)) (lf 8486466154191170060422) (lf 1639370194860933164) (lf 3539315)) (node (node (lf 6912548903) (lf 84671790792716) (lf 6912548903) (lf 6912548903)) (lf 134705007206597) (lf 16712114405) (lf 1116999920575774750)) (node (node (lf 1369121227842879528) (lf 140752253354076) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298154428528259072156) (lf 1153061709118554302) (lf 1135024766928781398))))) (node (node (node (node (node (lf 90117) (lf 131956428505155) (lf 90117) (lf 90117)) (node (lf 97318524493969) (lf 129757942218856) (lf 97318524493969) (lf 97318524493969)) (lf 69825498701855) (lf 70927023841401)) (node (node (lf 10403111059) (lf 136355549151352) (lf 10403111059) (lf 10403111059)) (lf 4228243487) (lf 1892455) (lf 3309873)) (node (node (lf 990879889489084556) (lf 9371954901322555981888) (lf 990879889489084556) (lf 990879889489084556)) (lf 128106595131529) (lf 132507057823917) (lf 3449251)) (node (node (lf 11745419399) (lf 108861046964236) (lf 11745419399) (lf 11745419399)) (lf 1761367) (lf 16980549813) (lf 1008913530189774888))) (node (node (node (lf 10134560903) (lf 1144052856904466556) (lf 10134560903) (lf 10134560903)) (node (lf 8855301943827497287824) (lf 9445732852826087604256) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 70925010329693) (lf 141304358904033)) (node (node (lf 116560313417880) (lf 9371657643955939688476) (lf 116560313417880) (lf 116560313417880)) (lf 11806492703664705568816) (lf 57731273498665) (lf 3350935)) (node (node (lf 999903581619609750) (lf 1117024664016584800) (lf 999903581619609750) (lf 999903581619609750)) (lf 1794255) (lf 140203907735727) (lf 107212853870620)) (node (node (lf 12416524425) (lf 96767761055776) (lf 12416524425) (lf 12416524425)) (lf 8120885273) (lf 8389615675) (lf 1135014320159031342))) (node (node (node (lf 110512261177481) (lf 109962706681900) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 8781713149551467921500) (lf 3825639449) (lf 3825639449)) (lf 140752589668572) (lf 9482770506746634698944)) (node (node (lf 10268893321) (lf 9371909845535072895004) (lf 10268893321) (lf 10268893321)) (lf 565315) (lf 132506789388457) (lf 3244369)) (node (node (lf 123705863954577) (lf 96766150443016) (lf 123705863954577) (lf 123705863954577)) (lf 6375989319) (lf 141303419347177) (lf 16107307075)) (node (node (lf 11879686285) (lf 130853695766576) (lf 11879686285) (lf 11879686285)) (lf 14967070931) (lf 114852675792889672658419804) (lf 1008913531800387648))) (node (node (node (lf 112161729937549) (lf 136352864796792) (lf 112161729937549) (lf 112161729937549)) (lf 16711622809) (lf 13134604257418583777378) (lf 3195163)) (node (node (lf 981886983952621714) (lf 131954818482216) (lf 981886983952621714) (lf 981886983952621714)) (lf 1026937276696404162) (lf 1941739) (lf 3309929)) (node (node (lf 12148121769) (lf 87970325725196) (lf 12148121769) (lf 12148121769)) (lf 14430134419) (lf 8389599349) (lf 109964250284060)) (node (node (lf 12819243183) (lf 140750642741316) (lf 12819243183) (lf 12819243183)) (lf 12839492374438441811996) (lf 14093889002893577404478) (lf 138551888470140)))) (node (node (node (node (lf 548883) (lf 1144037463741677664) (lf 548883) (lf 548883)) (node (lf 132503030849681) (lf 87971265249306) (lf 132503030849681) (lf 132503030849681)) (lf 123710025162911) (lf 70927023808577)) (node (node (lf 14295441555) (lf 1144050654458658936) (lf 14295441555) (lf 14295441555)) (lf 12953575599) (lf 131407277777123) (lf 3473717)) (node (node (lf 52228882915351) (lf 131955758268502) (lf 52228882915351) (lf 52228882915351)) (lf 1044945627757707400) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 1384489) (lf 8191246158425383026700) (lf 1384489) (lf 1384489)) (lf 118211661586583) (lf 2039929) (lf 1135014319756378152))) (node (node (node (lf 13356032135) (lf 1026906486611935260) (lf 13356032135) (lf 13356032135)) (node (lf 1515701) (lf 120959433146436) (lf 1515701) (lf 1515701)) (lf 6510338081) (lf 141304224751841)) (node (node (lf 5838725143) (lf 1080956280014962716) (lf 5838725143) (lf 5838725143)) (lf 141300197744817) (lf 1621361843598295080) (lf 3547567)) (node (node (lf 35736342749213) (lf 9372063005305799114848) (lf 35736342749213) (lf 35736342749213)) (lf 1925339) (lf 9372026984762366017742) (lf 107213927612460)) (node (node (lf 128104984289417) (lf 120957017227296) (lf 128104984289417) (lf 128104984289417)) (lf 8120967193) (lf 16980599003) (lf 1026927929504596020))) (node (node (node (lf 900812294115631238) (lf 131953073455150) (lf 900812294115631238) (lf 900812294115631238)) (lf 8120705081) (lf 140752589652128) (lf 3318163)) (node (node (lf 12416393353) (lf 9150611967044938924060) (lf 12416393353) (lf 12416393353)) (lf 1614019) (lf 136905372803241) (lf 3227993)) (node (node (lf 106113677893777) (lf 122054918258696) (lf 106113677893777) (lf 106113677893777)) (lf 16040714439) (lf 1085498367919587504) (lf 139651064135806)) (node (node (lf 15906218125) (lf 1802332) (lf 15906218125) (lf 15906218125)) (lf 16846119067) (lf 141304224768221) (lf 1116999922857476160))) (node (node (node (lf 97316510998665) (lf 131955623592020) (lf 97316510998665) (lf 97316510998665)) (lf 1414197357364863002) (lf 15906676963) (lf 3490079)) (node (node (lf 51129237069837) (lf 1117024660258488360) (lf 51129237069837) (lf 51129237069837)) (lf 12027736546106338197510) (lf 1925347) (lf 3285391)) (node (node (lf 12081004712) (lf 108861046964236) (lf 12081004712) (lf 12081004712)) (lf 6241820755) (lf 8389566565) (lf 131954482839580)) (node (node (lf 16040583343) (lf 129755660517446) (lf 16040583343) (lf 16040583343)) (lf 123709890928797) (lf 141304358985951) (lf 131955624009812)))) (node (node (node (node (lf 13020315782) (lf 131956831969382) (lf 13020315782) (lf 13020315782)) (node (lf 132503030833297) (lf 127553684439066) (lf 132503030833297) (lf 132503030833297)) (lf 9371954918371161194702) (lf 70926889394241)) (node (node (lf 12147990681) (lf 9150539907251877609496) (lf 12147990681) (lf 12147990681)) (lf 12819325087) (lf 131407143526599) (lf 3424567)) (node (node (lf 105014166282395) (lf 136355549610104) (lf 105014166282395) (lf 105014166282395)) (lf 876623) (lf 9298240007367613317292) (lf 3539325)) (node (node (lf 10920940896786378440712) (lf 8781650055176219508748) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 118211594469526) (lf 140754200461544) (lf 131954482970668))) (node (node (node (lf 1188972292462395396) (lf 954849992085504030) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515687) (lf 127558113624156) (lf 1515687) (lf 1515687)) (lf 6510321697) (lf 141304224555201)) (node (node (lf 14429642899) (lf 1080959578549895196) (lf 14429642899) (lf 14429642899)) (lf 141300197695649) (lf 136905372803303) (lf 3342661)) (node (node (lf 10625756950164884652056) (lf 1117024664419237990) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 13758931085) (lf 9372026984762097385646) (lf 107215269789760)) (node (node (lf 15704899756) (lf 140748226822176) (lf 15704899756) (lf 15704899756)) (lf 6241869851) (lf 17114816699) (lf 878307492936286266))) (node (node (node (lf 221195) (lf 131953878761530) (lf 221195) (lf 221195)) (lf 12953526453) (lf 15772459235) (lf 3227913)) (node (node (lf 32437673631771) (lf 1117024659453181980) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 9150666052579047833768) (lf 3318163)) (node (node (lf 123705863905425) (lf 140746616209416) (lf 123705863905425) (lf 123705863905425)) (lf 2752590) (lf 1007715) (lf 954870333587488792)) (node (node (lf 15906218125) (lf 1949806) (lf 15906218125) (lf 15906218125)) (lf 51133398294557) (lf 141304224653533) (lf 117661167542358))) (node (node (node (lf 96766755176584) (lf 131955757809750) (lf 96766755176584) (lf 96766755176584)) (lf 1564735) (lf 134705812644037) (lf 3424553)) (node (node (lf 88521223397517) (lf 1144046258291195948) (lf 88521223397517) (lf 88521223397517)) (lf 8486466157489772093634) (lf 68726792478765) (lf 3391859)) (node (node (lf 125356406571176) (lf 129751768203276) (lf 125356406571176) (lf 125356406571176)) (lf 121510330785989) (lf 7852564533) (lf 109964250300446)) (node (node (lf 35737416622125) (lf 127558113624156) (lf 35737416622125) (lf 35737416622125)) (lf 8265136760400524181660) (lf 140204578824383) (lf 1026938375871692886)))) (node (node (node (node (lf 1105927) (lf 138554572824700) (lf 1105927) (lf 1105927)) (node (lf 132504104607889) (lf 127554087092256) (lf 132504104607889) (lf 132504104607889)) (lf 9371954918370892693662) (lf 141304359002337)) (node (node (lf 98966516727954) (lf 7895918118056491204636) (lf 98966516727954) (lf 98966516727954)) (lf 17114325151) (lf 1044962122311188646) (lf 3440955)) (node (node (lf 855771900802187414) (lf 9150548947436481200212) (lf 855771900802187414) (lf 855771900802187414)) (lf 1679555) (lf 140203907735787) (lf 3441023)) (node (node (lf 128104447402121) (lf 108861986488346) (lf 128104447402121) (lf 128104447402121)) (lf 8120885333) (lf 140754200363192) (lf 1008913530592428078))) (node (node (node (lf 92919001325703) (lf 1116979578671136798) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368215) (lf 9445723866517553774662) (lf 1368215) (lf 1368215)) (lf 141302345490653) (lf 141303419248833)) (node (node (lf 7895918115861830975622) (lf 1035937875927810076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231119008) (lf 136904835915945) (lf 3162443)) (node (node (lf 88521357598865) (lf 76974940848136) (lf 88521357598865) (lf 88521357598865)) (lf 1062970472097415308) (lf 132507192107185) (lf 123158389719136)) (node (node (lf 1417261) (lf 120958090969136) (lf 1417261) (lf 1417261)) (lf 14967087323) (lf 70926889607277) (lf 1116999922454822970))) (node (node (node (lf 1206988891270258698) (lf 116561655496788) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12953526425) (lf 57731139264581) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 7822176178857304195102) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 125907840344261) (lf 8255299691) (lf 3359079)) (node (node (lf 8265006124671624773784) (lf 130851011411976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 5839167571) (lf 2056419) (lf 131954482806808)) (node (node (lf 11142328850567662002214) (lf 122058944790596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 68725718556701) (lf 1153060609606910172) (lf 16107765771))) (node (node (node (lf 1204243) (lf 1135030261064368224) (lf 1204243) (lf 1204243)) (lf 8523358271) (lf 16443613413) (lf 3408175)) (node (node (lf 10805813389) (lf 131954818678848) (lf 10805813389) (lf 10805813389)) (lf 8486466157489704943750) (lf 1639378441399517228) (lf 3252619)) (node (node (lf 6912598055) (lf 87970325725196) (lf 6912598055) (lf 6912598055)) (lf 14832804037) (lf 16712114389) (lf 1144021518340046878)) (node (node (lf 1369129474381414440) (lf 127558247841886) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298167940976408625308) (lf 1153061709118423230) (lf 1144031966183538774))))) (node (node (node (node (node (lf 155653) (lf 131956429316192) (lf 155653) (lf 155653)) (node (lf 132503030849705) (lf 130857453863016) (lf 132503030849705) (lf 132503030849705)) (lf 69825364418591) (lf 70927023841377)) (node (node (lf 14161240211) (lf 138554572406908) (lf 14161240211) (lf 14161240211)) (lf 8523341871) (lf 61029942616135) (lf 3375413)) (node (node (lf 1302559) (lf 1117024661869101120) (lf 1302559) (lf 1302559)) (lf 127556839325892) (lf 139104127590605) (lf 3473785)) (node (node (lf 15503581351) (lf 120955675049996) (lf 15503581351) (lf 15503581351)) (lf 5839151175) (lf 16443547861) (lf 1026927928699289640))) (node (node (node (lf 11208302727) (lf 756690508969213980) (lf 11208302727) (lf 11208302727)) (node (lf 8855301943827363070096) (lf 8191345257408394657840) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 794719) (lf 141304358904001)) (node (node (lf 1237015) (lf 900812294920142876) (lf 1237015) (lf 1237015)) (lf 11806492703664705568800) (lf 66527500754985) (lf 3408193)) (node (node (lf 999903581552459926) (lf 1135039062526099552) (lf 999903581552459926) (lf 999903581552459926)) (lf 1925327) (lf 140203773485231) (lf 86871082819614)) (node (node (lf 15637881001) (lf 1310752) (lf 15637881001) (lf 15637881001)) (lf 8120967253) (lf 8523833403) (lf 878307492533633076))) (node (node (node (lf 110512261243017) (lf 1008900884195442732) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 8781713150650979549278) (lf 8120639541) (lf 8120639541)) (lf 123709958095008) (lf 9482770504547611443392)) (node (node (lf 88520954929289) (lf 9150593952646429409308) (lf 88520954929289) (lf 88520954929289)) (lf 581699) (lf 136904835899593) (lf 3260753)) (node (node (lf 123708011454623) (lf 1114120) (lf 123708011454623) (lf 123708011454623)) (lf 7449731143) (lf 132507057856689) (lf 16107724944)) (node (node (lf 15906250925) (lf 140749300564016) (lf 15906250925) (lf 15906250925)) (lf 16846151899) (lf 14020102025499227619436) (lf 1026927930309902400))) (node (node (node (lf 918828892453732493) (lf 138551888052348) (lf 918828892453732493) (lf 918828892453732493)) (lf 1531963) (lf 128108474425541) (lf 3490077)) (node (node (lf 1286173) (lf 1080987067146305576) (lf 1286173) (lf 1286173)) (lf 1026937276964839618) (lf 16040943843) (lf 3195245)) (node (node (lf 15369347241) (lf 96766418878476) (lf 15369347241) (lf 15369347241)) (lf 14698569875) (lf 8121131109) (lf 954870333855924252)) (node (node (lf 16040468655) (lf 120959567364166) (lf 16040468655) (lf 16040468655)) (lf 139103053766869) (lf 14093889002893577273406) (lf 139651400097918)))) (node (node (node (node (lf 1204359) (lf 131956697751652) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 107762474844186) (lf 106114751766697) (lf 106114751766697)) (lf 140202833862815) (lf 70927023611969)) (node (node (lf 12147990675) (lf 1080958478769815576) (lf 12147990675) (lf 12147990675)) (lf 12953575583) (lf 131407277777095) (lf 3522869)) (node (node (lf 86441664369572614550798358) (lf 131956429357152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 127556839325832) (lf 8855504637150434525356) (lf 3375485)) (node (node (lf 31339370061833) (lf 8560181039900245147660) (lf 31339370061833) (lf 31339370061833)) (lf 122609976533143) (lf 8658034793) (lf 109964250415148))) (node (node (node (lf 891803995751907463) (lf 131951865495580) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 2007221) (lf 127556503011396) (lf 2007221) (lf 2007221)) (lf 70925010329633) (lf 141304224751809)) (node (node (lf 10671562903) (lf 9150341751067296202780) (lf 10671562903) (lf 10671562903)) (lf 141300197744801) (lf 132506789404901) (lf 3195205)) (node (node (lf 35736342732825) (lf 9372081019704308629600) (lf 35736342732825) (lf 35736342732825)) (lf 1053962173398220994) (lf 9372026984762366017710) (lf 107214061830190)) (node (node (lf 128105521160329) (lf 127554087092256) (lf 128105521160329) (lf 128105521160329)) (lf 1549291054145634328) (lf 16980598971) (lf 131954483036212))) (node (node (node (lf 900812294652502150) (lf 131953476108340) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541145) (lf 6913040483) (lf 3547567)) (node (node (lf 101715631349897) (lf 9371972895929856196636) (lf 101715631349897) (lf 101715631349897)) (lf 1630403) (lf 132506789159081) (lf 3195229)) (node (node (lf 123705863938193) (lf 127552476479496) (lf 123705863938193) (lf 123705863938193)) (lf 16040845519) (lf 1153054011731837104) (lf 878296495538143256)) (node (node (lf 11879686285) (lf 1818718) (lf 11879686285) (lf 11879686285)) (lf 9224371956933029675162) (lf 139105067180253) (lf 1135014321366990912))) (node (node (node (lf 97317584773261) (lf 1135023663994601556) (lf 97317584773261) (lf 97317584773261)) (lf 12819325083) (lf 15369789637) (lf 3326241)) (node (node (lf 51129505521677) (lf 1080980470344876076) (lf 51129505521677) (lf 51129505521677)) (lf 118210990497927) (lf 2056427) (lf 3309935)) (node (node (lf 15302230184) (lf 120955675049996) (lf 15302230184) (lf 15302230184)) (lf 51132995625029) (lf 8389566549) (lf 1116999920441557020)) (node (node (lf 1071961176731410598) (lf 130855172161606) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139103322218653) (lf 141304358887647) (lf 1117009268907638868)))) (node (node (node (node (lf 872488965) (lf 1117019164512288870) (lf 872488965) (lf 872488965)) (node (lf 106114751733905) (lf 8117360113933724549152) (lf 106114751733905) (lf 106114751733905)) (lf 8265145767599913156766) (lf 70926620958785)) (node (node (lf 14295474329) (lf 8265105198911463276568) (lf 14295474329) (lf 14295474329)) (lf 17114325179) (lf 131407143297191) (lf 3473719)) (node (node (lf 122606352326811) (lf 138554572865660) (lf 122606352326811) (lf 122606352326811)) (lf 876635) (lf 1957999) (lf 3359103)) (node (node (lf 11879653543) (lf 9445777877827245113356) (lf 11879653543) (lf 11879653543)) (lf 122060220711062) (lf 1153058410180968632) (lf 1116999921515298860))) (node (node (node (lf 1188972293469052934) (lf 963857191340261406) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1515671) (lf 8560181070686570725444) (lf 1515671) (lf 1515671)) (lf 1056865) (lf 141303956250849)) (node (node (lf 10671546503) (lf 8412553052910864777244) (lf 10671546503) (lf 10671546503)) (lf 141300197630113) (lf 132506789404873) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1135043461646352504) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 15906611405) (lf 9372022478413690945710) (lf 13423370384)) (node (node (lf 128655344124076) (lf 1441840) (lf 128655344124076) (lf 128655344124076)) (lf 6376087579) (lf 16846119099) (lf 109964250529850))) (node (node (node (lf 1155085) (lf 1116994971833925690) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 1053968771944571074) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 1135039057962696732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1459221260487139394) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 123708011454617) (lf 8781370829800298774536) (lf 123708011454617) (lf 123708011454617)) (lf 22549364814) (lf 1666398940121808978) (lf 963877532842246168)) (node (node (lf 1433647) (lf 2097280) (lf 1433647) (lf 1433647)) (lf 68725987057749) (lf 139104664527069) (lf 123158725681248))) (node (node (node (lf 96767761850508) (lf 1144031962760986710) (lf 96767761850508) (lf 96767761850508)) (lf 4362592315) (lf 16443580645) (lf 3457321)) (node (node (lf 121506840682651) (lf 9150422825756193669166) (lf 121506840682651) (lf 121506840682651)) (lf 7896134315035445444742) (lf 68726792429613) (lf 3424627)) (node (node (lf 1368103) (lf 130851279847436) (lf 1368103) (lf 1368103)) (lf 14832804051) (lf 7852433461) (lf 1008913529518686238)) (node (node (lf 35737416622121) (lf 129757136912476) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976811344028) (lf 140203773386943) (lf 131955758227542)))) (node (node (node (node (lf 1543577607) (lf 139654084452478) (lf 1543577607) (lf 1543577607)) (node (lf 7084346957107568115856) (lf 130852622024736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 9371950412022486253726) (lf 141304359002305)) (node (node (lf 116558702772370) (lf 8264852999531353325596) (lf 116558702772370) (lf 116558702772370)) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 3473723)) (node (node (lf 999887088878043286) (lf 9150593983432754987092) (lf 999887088878043286) (lf 999887088878043286)) (lf 1794253) (lf 140203907735783) (lf 3473791)) (node (node (lf 12416589993) (lf 120956614574106) (lf 12416589993) (lf 12416589993)) (lf 5839167513) (lf 2056315) (lf 1026927929101942830))) (node (node (node (lf 110511187370119) (lf 1144001176435408926) (lf 110511187370119) (lf 110511187370119)) (node (lf 104465954029718) (lf 9445732873716808532038) (lf 104465954029718) (lf 104465954029718)) (lf 123710025212065) (lf 9482770506747171700960)) (node (node (lf 1253401) (lf 1117002669220626460) (lf 1253401) (lf 1253401)) (lf 1153027620231053472) (lf 128108608430249) (lf 3195211)) (node (node (lf 106113677910169) (lf 76974940848136) (lf 106113677910169) (lf 106113677910169)) (lf 647239) (lf 141303419363561) (lf 125357412974692)) (node (node (lf 59926672416781) (lf 122057602613296) (lf 59926672416781) (lf 59926672416781)) (lf 14832853203) (lf 68727732019293) (lf 109964250579008))) (node (node (node (lf 95118293082253) (lf 117661167124566) (lf 95118293082253) (lf 95118293082253)) (lf 16711688377) (lf 59930162520133) (lf 3293453)) (node (node (lf 837756402579759250) (lf 1080958479172468766) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377215173) (lf 16040960235) (lf 3408231)) (node (node (lf 8265006124671624773776) (lf 8117459179931387346952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14430150867) (lf 2056403) (lf 1116999920173121560)) (node (node (lf 11142328850567662002214) (lf 127556503011396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 12839492374438441861204) (lf 1139548161054703836) (lf 16107765827))) (node (node (node (lf 1237139) (lf 1144037460319125600) (lf 1237139) (lf 1237139)) (lf 4228341807) (lf 15906676933) (lf 3440943)) (node (node (lf 14832378013) (lf 1080987068756918336) (lf 14832378013) (lf 14832378013)) (lf 128106595147973) (lf 1639378441399468076) (lf 3375481)) (node (node (lf 11745435815) (lf 8117288045344570212364) (lf 11745435815) (lf 11745435815)) (lf 16443482325) (lf 16712114357) (lf 878307491728326696)) (node (node (lf 106114751783085) (lf 129757271130206) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 1153061708313116862) (lf 1026943873429831776))))) (node (node (node (node (node (lf 548869) (lf 1117015865977405536) (lf 548869) (lf 548869)) (node (lf 106114751783057) (lf 130857722298476) (lf 106114751783057) (lf 106114751783057)) (lf 105785658228184424664121374) (lf 70927023841345)) (node (node (lf 10537345171) (lf 139654084034686) (lf 10537345171) (lf 10537345171)) (lf 8523341855) (lf 13208364209916567371814) (lf 3391797)) (node (node (lf 34636831121435) (lf 1135039060378615872) (lf 34636831121435) (lf 34636831121435)) (lf 110514207752328) (lf 139104127590573) (lf 3539321)) (node (node (lf 15503515783) (lf 127552744914956) (lf 15503515783) (lf 15503515783)) (lf 6376054855) (lf 16443547829) (lf 131954482937896))) (node (node (node (lf 13355786375) (lf 954848892573876252) (lf 13355786375) (lf 13355786375)) (node (lf 169332575764533) (lf 8781650074967428808752) (lf 169332575764533) (lf 169332575764533)) (lf 6510338081) (lf 141304358772929)) (node (node (lf 2080579607) (lf 8412471988117571960860) (lf 2080579607) (lf 2080579607)) (lf 96718788228421268019740704) (lf 66527500738601) (lf 3440961)) (node (node (lf 1318945) (lf 1144046261780856928) (lf 1318945) (lf 1318945)) (lf 1794243) (lf 140203773452463) (lf 107212988088350)) (node (node (lf 15637749897) (lf 107762877497376) (lf 15637749897) (lf 15637749897)) (lf 6510256153) (lf 17114833147) (lf 109964250480692))) (node (node (node (lf 756688309946753158) (lf 131952939237420) (lf 756688309946753158) (lf 756688309946753158)) (lf 4362543145) (lf 1153045214564941984) (lf 9482761497348356702400)) (node (node (lf 10805780617) (lf 9371954881531346681884) (lf 10805780617) (lf 10805780617)) (lf 680003) (lf 136904835899561) (lf 3293521)) (node (node (lf 106113677893785) (lf 107761266884616) (lf 106113677893785) (lf 106113677893785)) (lf 7449862223) (lf 141303419347121) (lf 136352529252472)) (node (node (lf 1417357) (lf 1605700) (lf 1417357) (lf 1417357)) (lf 14967070875) (lf 14020102025499227619420) (lf 1035935129564659776))) (node (node (node (lf 112161730035853) (lf 139651399680126) (lf 112161730035853) (lf 112161730035853)) (lf 172631513350203) (lf 15638241507) (lf 3522845)) (node (node (lf 18143888236557) (lf 1080989266169593896) (lf 18143888236557) (lf 18143888236557)) (lf 1630279) (lf 16846282987) (lf 3244397)) (node (node (lf 15369412777) (lf 1146892) (lf 15369412777) (lf 15369412777)) (lf 8043744303020015894674) (lf 8121131093) (lf 963877533110681628)) (node (node (lf 131404458762415) (lf 122059079008326) (lf 131404458762415) (lf 131404458762415)) (lf 139103053766813) (lf 14093889002892771967038) (lf 963886881576763476)))) (node (node (node (node (lf 1597575) (lf 1117018065000661092) (lf 1597575) (lf 1597575)) (node (lf 106114751766673) (lf 108861986488346) (lf 106114751766673) (lf 106114751766673)) (lf 140202699612375) (lf 70926889590881)) (node (node (lf 14295474323) (lf 7896161310237346398232) (lf 14295474323) (lf 14295474323)) (lf 17114341567) (lf 131407277777063) (lf 3359031)) (node (node (lf 10551960982613844549654) (lf 131956697792612) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 127556839309448) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 57727649128457) (lf 9445624755439914237964) (lf 57727649128457) (lf 57727649128457)) (lf 122060220809414) (lf 13872528070710125199416) (lf 954870334929666092))) (node (node (node (lf 1122313) (lf 1116978479159509020) (lf 1122313) (lf 1122313)) (node (lf 1396149973103722518) (lf 120959567364166) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 794717) (lf 141304224686305)) (node (node (lf 14429659287) (lf 900814493943431196) (lf 14429659287) (lf 14429659287)) (lf 106115288670369) (lf 136904835916005) (lf 3227973)) (node (node (lf 53330676293661) (lf 1080990369707769956) (lf 53330676293661) (lf 53330676293661)) (lf 14832738501) (lf 8855513644349823500462) (lf 107214464483380)) (node (node (lf 8560118009301034123400) (lf 129753110380576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1549304248956256280) (lf 17114816747) (lf 1116999922052169780))) (node (node (node (lf 900812294652559497) (lf 954865385248292922) (lf 900812294652559497) (lf 900812294652559497)) (lf 8120639529) (lf 7181475939) (lf 3383707)) (node (node (lf 828750302635278472) (lf 1080990364875931676) (lf 828750302635278472) (lf 828750302635278472)) (lf 1728707) (lf 136904835670185) (lf 3277149)) (node (node (lf 123708011454621) (lf 129751499767816) (lf 123708011454621) (lf 123708011454621)) (lf 22549364814) (lf 1153054011731804336) (lf 878307490654584856)) (node (node (lf 15906250925) (lf 1900648) (lf 15906250925) (lf 15906250925)) (lf 1810525) (lf 141304224719085) (lf 1144021520621748288))) (node (node (node (lf 97317584773257) (lf 1144030863249358932) (lf 97317584773257) (lf 97317584773257)) (lf 16845856923) (lf 130307766132933) (lf 3375401)) (node (node (lf 1279072873855819802) (lf 1080981569856520236) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 127007083520135) (lf 1941613) (lf 3482023)) (node (node (lf 15302295720) (lf 122055186694156) (lf 15302295720) (lf 15302295720)) (lf 6241820741) (lf 8389566517) (lf 1135014318951071772)) (node (node (lf 1450033) (lf 140750776959046) (lf 1450033) (lf 1450033)) (lf 139103053717709) (lf 141304358887615) (lf 1135023667417153620)))) (node (node (node (node (lf 4630585349) (lf 1135033563021803622) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 8191147090228696973344) (lf 132504104607913) (lf 132504104607913)) (lf 9371954918371161194654) (lf 141304359002361)) (node (node (lf 14295670937) (lf 9150548914451132366872) (lf 14295670937) (lf 14295670937)) (lf 12819226783) (lf 1071984270166999238) (lf 3359035)) (node (node (lf 122606352326807) (lf 139654084493438) (lf 122606352326807) (lf 122606352326807)) (lf 12175328519692063621130) (lf 69826438291503) (lf 3383707)) (node (node (lf 11342766217) (lf 1261594) (lf 11342766217) (lf 11342766217)) (lf 999917328870719638) (lf 140754200461496) (lf 878307492130979886))) (node (node (node (lf 1188972293469052932) (lf 1008893187614048286) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564839) (lf 9445624786226239815748) (lf 1564839) (lf 1564839)) (lf 794657) (lf 141303956250817)) (node (node (lf 14429708439) (lf 1080966175619760156) (lf 14429708439) (lf 14429708439)) (lf 869299194036617376) (lf 132506789404841) (lf 3211591)) (node (node (lf 88521357631633) (lf 1144050660901109880) (lf 88521357631633) (lf 88521357631633)) (lf 14832738445) (lf 132507192107241) (lf 116561319952468)) (node (node (lf 15704998060) (lf 107763951239216) (lf 15704998060) (lf 15704998060)) (lf 6107586587) (lf 9372081034554964132026) (lf 1008913531397734458))) (node (node (node (lf 1206980094170578948) (lf 1008911879311720512) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 16711622837) (lf 1876069) (lf 3178765)) (node (node (lf 85232590957989897477251082) (lf 1144046257217454108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1459212463387459588) (lf 1925227) (lf 3391845)) (node (node (lf 123708011454609) (lf 108860778528776) (lf 123708011454609) (lf 123708011454609)) (lf 22549364814) (lf 2056437) (lf 1008913529116033048)) (node (node (lf 61027123601455) (lf 108864805060676) (lf 61027123601455) (lf 61027123601455)) (lf 53332555767837) (lf 1153060609606975724) (lf 125357748936804))) (node (node (node (lf 96767761850504) (lf 131956428898400) (lf 96767761850504) (lf 96767761850504)) (lf 4362592303) (lf 15638241477) (lf 3522857)) (node (node (lf 10537361549) (lf 1080987067548958766) (lf 10537361549) (lf 10537361549)) (lf 8486430125394151096454) (lf 1639378441399517284) (lf 3473779)) (node (node (lf 3154452519) (lf 140746884644876) (lf 3154452519) (lf 3154452519)) (lf 14295916741) (lf 16980582645) (lf 131954482855966)) (node (node (lf 35737416605737) (lf 130856648556636) (lf 35737416605737) (lf 35737416605737)) (lf 9298167940976811278492) (lf 1153061709118554334) (lf 1117010368419266646)))) (node (node (node (node (lf 2617319431) (lf 1135043458626453624) (lf 2617319431) (lf 2617319431)) (node (lf 8855301943827497320616) (lf 8191345248612301635616) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1843297) (lf 141304358969585)) (node (node (lf 116560313385106) (lf 8412426952121298173980) (lf 116560313385106) (lf 116560313385106)) (lf 1581121) (lf 1908841) (lf 3506491)) (node (node (lf 8191210140627843104918) (lf 9150593984532266614870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1925325) (lf 132507192058031) (lf 3539327)) (node (node (lf 11879653513) (lf 129752707727386) (lf 11879653513) (lf 11879653513)) (lf 8120967255) (lf 8523849851) (lf 131954482987054))) (node (node (node (lf 110512261111943) (lf 109962438246440) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362543157) (lf 8781650099156684619868) (lf 4362543157) (lf 4362543157)) (lf 141302345490593) (lf 9482770506747171700928)) (node (node (lf 2214797321) (lf 8412670146501176623132) (lf 2214797321) (lf 2214797321)) (lf 9445602264933327044768) (lf 136905372803301) (lf 3178833)) (node (node (lf 123705863954585) (lf 84671522357256) (lf 123705863954585) (lf 123705863954585)) (lf 778319) (lf 132507192074417) (lf 126456924602470)) (node (node (lf 164933992316973) (lf 127555160834096) (lf 164933992316973) (lf 164933992316973)) (lf 16846135515) (lf 70926889492573) (lf 954870336271843392))) (node (node (node (lf 94568470151309) (lf 123158725263456) (lf 94568470151309) (lf 94568470151309)) (lf 12416524441) (lf 59930430971973) (lf 3326221)) (node (node (lf 981871590655615122) (lf 9150539910550412492830) (lf 981871590655615122) (lf 981871590655615122)) (lf 954875284611965122) (lf 15906726115) (lf 3457383)) (node (node (lf 8265006124671624741008) (lf 8707854069482969071624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14295916691) (lf 137455329886418) (lf 1135014318682636312)) (node (node (lf 1360147564766552102) (lf 129755526299716) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 12839366271999406669852) (lf 1153060609204256988) (lf 16107765955))) (node (node (node (lf 1269907) (lf 131956697333860) (lf 1269907) (lf 1269907)) (lf 4228341791) (lf 16443547845) (lf 3457327)) (node (node (lf 121506840682637) (lf 9150593972437638709312) (lf 121506840682637) (lf 121506840682637)) (lf 110514274869385) (lf 139104396091621) (lf 3408249)) (node (node (lf 11342766215) (lf 8560009903114404757516) (lf 11342766215) (lf 11342766215)) (lf 16443416773) (lf 16980549861) (lf 109964250382376)) (node (node (lf 97318524526737) (lf 130856782774366) (lf 97318524526737) (lf 97318524526737)) (lf 69825498701911) (lf 1148555359906676926) (lf 1035951072684589152))))))
set_option maxRecDepth 524288 in
private def p18515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae234ac7090d291b4638486d08aab1be42aa46bd8dea155235dc6f70aa90c5e35e83168d2b1aec18b422f8d2a08ba349c693045d1a46348822e957b18dc56a4aaf86c62ba254ec261157912be2578aae8d1b189434642fb859a0bea179c2cd05e50d9e167836685bf0b2c16f42f9859a0be217ac2cd05e91156168845485c70b2c17142e585960b92263c1c915390b0626382c094a30b2c5284b79838206ca5bbc23d01922dd6115809a96e707040b64b71834205b2172c32f06f211fc1724b6f86960cb24c2c3bf13092db606386ed833e011a369c6d30dd911ce23284730abd0b86165830d05c10036063800c96d716b40db4af180462bc25b4c45716cf067c0b64b6588ae05b2549c06915252bc6012823c801b0274006804695432a840c846a385962bc232ac6a30ca9197e32f86a30d920d4a5b1c57f0bad2d8627481e50365298e0108b5c943308bc2aa8a630d21282e0d2823c930b0ef42af4649803219220d6c1ad0479198e385866292f713ac0dc4979941625ec4bc80e91309282e50580e701da2842505ca1901d6282a32cc70b0cb1215e15088568dd70b3c19646cf85960b82358c7c30f9e18243e546818d9e1bac35841fb802a063c02c868103f5002600a800896bf0a4c1384b5d817e00c25adc4ed0abd2d6619e89c896af071c44b4b55838e06da5a9c15d02b22d4612d82b8969f08ac0b54b4d86ba157a379c6f30aa919ae36a866a8cfb0b2c1818af083bf08bc33e81de96772cec2af44278032117c32441338212109c05f813296970c441b7835916930f7c5a3c6cd0d811b96372870b0d812d1632f86a30d922bb201bc0191612016201ac037000200d25a1c239056d2d061bd8b3f85960b92544c0ad15112cf605b839296770b44275832c96670cdc599466d8d4619b259cc32d166f139c272855e966b094c15b4b3382022c82598c18f00652a4e19b8a92960310fc5804b2f8bea106254cc43d065e2a62596c2d10abd2cae1dd8b1c965313a40e381b2964f096c15b4b25818e0122591c369013a02f40184b21838e019a366c70b0d992c7e21b8358963b13a41964b1b838e05aa58bc3bb0bda2c5a58cc3bb162f10ec20c4b1588720d62589c2cb066611dc1704b1180fe177a587c01516092c3627481b8961710d41ac4b098cbe1a8c3648358960f005402c4b058626295a330c1a30099002602b86570cb21c2438586610ca2035400480329607271c197842f13952c062f6841895ff009c17f82f694af295c02c4afd855a0acc11e4a5794ae13ea57dc42f086e287a539c015031e29ca57cc33f13b52bde32385230c811a0e369868295eb10d4212842f14812bce19c806695e30cbc1bd82de94d70cd45354aef82f2291a576c43306b11ba636986e895d70ccc033441b84be033a20bc41b0646105a574c0b307212aae14a8aaa95cf01fc0094ae5858600641a882d715c71ab43604ae180322b7e02c8add86a22b6e32f86a30d912b6612b809a95af0a3c15c46538df6194a56ac25d0b3713242cd4ad38e161b92568c26314cd2b3e2658ac8959b0a3c31282be9597034c13447158e2e1c52564c2610b292b1e0a582bc8d671acc02c46ad8e161ab2560c2c300322b0402b4ac5899e16c2561c35d07252b0616b86b38cbe1a8c35946898e061a2234bc7170d2d2afe25b81818302126a554c26115512af6263859495770a6429746878afe1a1a346c259051e085c15c464d8c9a1a3255cc5a70bed19d637786748e031c0c3804ab78afe1762343c4ff0bad048634386fe823b047411c8120956b160c2ec4ab38b06169c2ec46a98c9a1aa2558c45109011b7e37786de955f15e455682330b291bc62be82570b29193e32786f10aa92ab6228849a8d0f1c443434aab8b6617ea347c64f0d1e08ba339c6a70e0619ca36dc7170db52aa62bb8594954f16cc2af4aa584fa2a8e2d1826695431b6c38b866e953f169c2fc4a9d89c606ca2efc3c101bd176e2ef85570bb52a6e057893786ba0e42160c57911250af61608231057924d6130857b0b31241648289350c0e24da54cc0fd06f60fca54bc115152b01fc06f4a9381fe0182548c58509012a3e313828f0bf52a3612f81ae951703ec0304a8984b604f406746e385620aac11e464b8c961b8a543c1d30672018a373c6e70d5f1bec3574a8584b206bc541c23705712a0619b810100c129fe12e859a8cfb19f4381869285ef0b3417b48978666018a2d8c2610b35146e44b82390bf9103e28d832d06c2103c2d88a7d872208e42fd471d8aae15741c041dd850a179c0ee871d0cff1bbc33f4899815e033a44bc3910aba17da449c2610b3122464488893112e0e6444c4a7b84c6166a44ac2630b312246447889507362242447c39f074a223a53cc18514ef114424c4a758af2164a539c05903f21a0632c870b0d0129c60f2852e8c93016432d86490d5e0b62537c253057529b637586ce94d7138c196405980a20162534c0210065299e2bb859694cb096c15f4a638e221bca35ac7090d69298611786850e2e1a3a52fc19f009529760d3804a94b7031411e4a598e12198252bc6e90da619721eac3d50ada171a043c087002529560c0823c94a70a542d9827094a30ccc1704a4f84b605440674a4d8a4e24ce0c2849c91d724cc25188ea9497060424c4a49815e0e4247ac27504ee23d2523c44d090d) (ReplayFast.packedGroup 6 0xc8c24580b90c4a14d40f489191236004c0118afc923701f457e4919856a0c745908072912300a417b40b982b6122c1e083bf18aa0cac191852f03d206dc05c8455130902e60ad82b3055a05a411e807d013502ce05c80b30025122e0ad82b30dde0f041df8c55130a2c34448848b0b312246293851f0c791bbe0ad832b06460f942e8862d0c3a18c42958c7511221bbc48c83a1073a247248cc91b074e247a377c3a90dde0e8c48c4c119822027263bc8e3121e129c4894c75877a0eec4c28493071d31ce26c83410d292a2e2798a8b06a9319e32c8c6687f70ec419f831687eb0fd418e83fa98e310bc1a84c3b803230ea637c4e3036d1a0616b868107bd31b601082e898d710bc1b7835118d32b8c16b4c6781d6319600c8056968f2d1c1aa40638672018a631c1790946064a630c16b02da12fc37845138aae165a267c4cf1125142e285831f0a252a3e0c284988ce7169c2048a8e854f19cc15345a98b5216ac1964285850a178a62fc4a1148d1c3e18080270e1d3176165832f0659316e19b80ff07e524d6160893505c5316632286430aee224a324c2c30c91315e2748b7898ab0a241384c538ada0f6c2e34a9f829e0aea30cc6190532148c54f4c518b5a09c414884c6854b181c13d82a494fb155c2ac840914f9313e28e85fc989b13742874b718b4e17ea126c65b0cb21abc12682d889f311dc5b8431386a60c4c27c4c4b86820d4a624c021068b0d14623cc290e112a860e0832b07820efc0d981b703c609c235bc0ed184e30ba328c431069d093601086510d6e00c401982eb049a2a822eac4dd0baa0cb233ac6750d15301e6038a94988b064423186d70ce1310e19583f2882710ec2094c418202019a61fc47703422cfc0e681730132019a61ecc3d15b630ba61ec015187703b402b4a638ca6298a61cc65506a1104e1a68412952f03c454b4c3788de296a61ac5d308820fdc19585089863196461886c106a130ce27084df06f20dcc2af4c318042195c32d86b50ca60ba41d0803095171a5435f406d80da2a2a617c43306a130b635f834e8cab19543644a6994d20baa615c5d307e130a635c86c2984f2b6c02b4c25968e0f8a611c01518431c2456d8058983f0ecc18b4a69894629a260ec2cd08a2004c17c82f706922aba330c0cb0cc12ce61668b3898370d2417b4c19878e048a60bc06b17292e3600b8b8c982b13742984c138d462cbc23b830c982301f411e4c0f85fa2c4a606c013011a05c2601c3c518052c8e00b8b22979b0c0c5e64bff81ee2ffa605c10117fd2ce61a58b38981309142c742958b660a542fc4c0785260382031c06b03a2018a602c46908f2157a601c4ed065930061cc82e897ff0ccc5fec1c300cd2fee17f86a297f30cd42864bf7808202720d6c0b70729066e0cd81ac97eb0eec5354bf381f201fc07046a181020e241b345558d42155206ac109076a0352242cb81167d0d161a28484954305e45508aee97e3032c5784bc7859a2f1a5f7c1c1043d223e07c888e97db0124026819f00e92fae061823c97d300ac11e45d585a217525f3c4d909f12f9617f837b013a02840568be384aa033a5f0c1b3036e05f414881ec8e1f0d2c387442388460f725efc3390396019a5e5c57d17952f7632c805917b706ec0b64bd983c206ca5ebc09b0b1202725e8c33517a12f5604d809d17a708b41c04bd18a1a14442e9854e96472c8c16b4bcf838a14325e6c33108de1b3a5dbc331176d2c3e26e834b0a6e2c3a5e5c2570b2d2f26040836697832f040194bc789ba2dba5e2c1c902d92f0e1df83c104e12f060c5816c977f0f242af46eb8dba1b5c23145d5866a14242e6c5d50b9a2614375855e9753138c0e28ba8977b11f45974bbb8b9e157a5dcc33105fe2ede23e86ce976b11f459f4bb38c8e19142d385fe97630a542d985fe8d77118c36c86ba975f137429d850c94b7137429b850c81b30ecc06c40cd819a296a5d6c54508e214325d5c29104e12ea6198854508de14325d3c2ff004e0122209c5ed08252d7e2da8b5e816b08f4058c0b1016a004a5d2c33316412e8e2df84fc974301a45454b9f891a0bca5cec0ff16412e6e07f833716412e660368b90972f071c02f4b958386017a5c9c33300c12e460e18896971f03c454a4b8d86de0b5a5c5c3770abd2e26350871e970f124c22a4b8581e2223a5c1caf100252e06236847f0abd1be61e386f896ff17b43214b7d833e2dca52cc02705fe012a005ca590766002c06a4b7b94b20ecc06c800b80161a52242c48505d52d2e00a80569683031c0234b2f865e2d0258bc2fd0d452c3e246852e960306f458340c98182032411e4ae986960bd256ac4671583122c22a488f80fe027238bc38705d11c460d3804c8e1f123417b4521804e0b34009440f8a42103a385c42f16951c2619e8352884f0b0c2134703837a2c3a37dc05115811be61a68b008def0d3459746ef8756223a16bc2c305ad0b5616182d485b30b0c16c40db80a6036a06cc05301b1035e02980d685d70b1417546d58942244a06ac05301a90ba616282e880af014402b405b80a2016a355c34d162d1a8635586a08cef1aac33b46678d56199a35ec7030d791a4e3818692862f1c2c18b46658daa199236cc6ef0db11bce38886f28deb1c4438746d78e221b5a34cc7110d3119a638b86688d971bec36546b98df6)) (q (ReplayFast.packedGroup 6 0x34ba69acd351a6f10bc1ac4d358d8234ce3568b8c9a63115c6944899955e028404e825511312c8e07b807f00422c8a697cd29006534860298d209a5b136427d4d2b88ae349a694c18b1a4f071c0b64315862a1ab43668d2585aa13c41ee46eb866e04041fc4487889a1bac243448f98da0e742474d0f80a6343a691c30f10c12dd637986dd15dd298e00b870914c61b0a065c0cb16e934861d98c729a3f0e8c3fa40838106004a512c4331449030e061807d0139065e0d18197047902ee061807d017534761b482d4995330243578ca8969f068c5a745df876603a41ef442d815a020c2ef4135854210b409a4d1b80a60ecc6178a0b98e61afa0ccc1991415002e617800b0d7d1a56029869497e70f045f94bc180362f0268cc31d0656143a68bc35d07010d5e1a083569a2b0ad44ea41a9855e06a41124d13803231ea5e7c4e3179d288e21084311445340618c8d009a2300845344d0f867e1a561da869481af0ed408480d6948310ac21c8a40977f0f2c5df4bab836e2eac0d94d0d98a2144261dc2d715c60d62385cc3b01da1964360870b185d342e360891a8227044c2948b7699cb0d046724d09816e08f267dc01919f61c225f2c2d915c6246a351cbe50d452dee0298b7a8017014c0054cd18ad63342683c33d185d30d619a8c348243091409045f1887e17c205cc44101712a7e1298a9e987f0ccc61f4bad839e2eb2299c28d0a65179613d85e4992b128c64a446589d6119227cc1c109f11be608a86f895df128c5774c9189c63242682c333167d340e275845495ab02bc56144e589ca2b5254ec57915393406192850e99ff115c6794b25804e2c9267eccfb06a533ae0e48cea99f72b8c16c4cf99796134267bc349059a2fd267ac28b03d933ce16c8ae3189533c6271850e970b031c5c24abb957614aa258c4510962292a677c43d07e533b623e816c962303e45884ad185fe1b3a315c62b15a1123e010848e85d70cf417546878b5a1a1a675c1a719d311c40b64ce784c6165a56dcc2f15b632c2672c01918d5338e140840699c302240094bf989c62fe2386c33f0e19109e0de8426965b0b3c5964cdf802e31aa66ec0f700fe2c8a66dc1d30a2133662bd859289cf14bc296829b09ce335e20685fa952f02640b943c7878e2a5a66ac331167d334e0108342998b0f7c19f8b46976b0cc45da4b8985fe0b7a386c42b06a1169622b8b2e8a6704f45af4281850216941338b890bc514b629983250a59048666281210e191c5e03f80dc8a530b34015801286870d0c38b45258a4a14a41964c5783ca315a2e3c5a30b8d334627a85c4999f15942538ccd849e163a665c0b7024933262b78226998f132c2d84cc58ad2089a661c62d04ba299a660c3ed089532fe3448226997b168c1344cbb853217f22f2c6070b33167c2f240c18a76030212bc57d04ad0a9e12382a70321095e12b859899730b341678b0c996f1cec0094cb58af622522f8c5f1023210621c8c239072132ce4318a7b0b62013a658c0ed00b5310619b8c40993f327c1d64049809213340234caf802a32b602c86590d82312a655c0f700c12cae1668b2a8a6b0ca429a4ca98d862c7a019c02100661c22653c1bb03653296013804a994709b40d84ca18652004a64fc6cb0d85327601382f68cab114424b40338caa00ca088c0830222037a64dc19702d532660cf806f0449325e23d846b0abd246e210891a96072c0c1ac4c9582f211342444a69802e1b0435f86c30d5a1ad43298a6905b1324e1a08354992307240db49199232302252dc4710672074c52d4c8f802e0b5a646c3030d9d0bae01082ea991716e427b4c89837a0162643c1bd16093216238850a90bb10dc05f885c99070bf423b86ce98570eec21d8c2a99030bf43674be980522fa263ec33305bd0d5e21a835698f3081c0d9405795ba015a5b7c4e9059a2dba50cc44d1431306e0738c64973f0d2c5cf4b5f84b60aea586c0af0725247e11c8231019d217601a86530d860d62018cc390061216e41783a510511bbe10782bc8ba30cbc59f4541881a0a6c2fe43e78726306c1c843e584a2029c349408b8116004a0aec045099a0c32060c1cf189902e6195891f0ba202e456a89848173247c2e883e51902030405c832b064605740a882b30c3a18c42958531130a124c63e8ac1061202bc42d8863073621720aec0b9123e1bbc2a08c8307ce057406380728ddf0f041dd8b5f0dde31e22a0c3c106560c8c0f28541161a294c2984c83923e0f9c18e8b2098f302b4092491f81820f041df8c790172247c1568c83161932061bd8c80990707a40644c81877a0efc18e8484891f005c01840c181720ef41dd83270646098c64080fd018e03042cc8a490a7a320c1fa808b012e004c247802d173e133c262816e891f0cac191848f03d214ba641c53d06560c8c30b8531158307a40f5823c88cb11945604c818ba215ec63fc0fd07e931f60f481eb019902e607e80b898f7197c02c4c7994a631543204c7590d60ea44414c0988be0b6257bc5391899247e57b8b0c817302e41e083bb064e302405c83c107760c9c377891e98130a4c48fc0b102491bbe14b8b0c81731bbc1fa837d01712476212891b867e0d5a48ccae306a5233e57182d48e1b15a4604464d8c9a1c4a359c4a5119d122e34b870c82b3006435982d68173056c0ac832b064e) (ReplayFast.packedGroup 6 0x30ae10082591a891a8e03f86a294db10841d88cc48d8b29b436245079a0a2bac28383f896bb10dc61c8b5c86ff0dfc6824bcf8cb21b0463844e189c20c940138b89179e0d7417a4a9987762a6260cc0fb17bd30161a48b7f804e0bdc258804a8d7710fc5bf45a1859a0b2c1828734889f113c27885a10d7530060758b4a97e30cd46154b9381f601a45c94bef84ba15e45f3c6390b2d2f6e0aa8b5f057a0a2c48f80410441090e30881208327089c33a81928453090c1144b75889a2dd226fc4df08a929a6010833d14d20d4a5e7cc0515a12ece44b8aeb01f601da5d7c57b0b2d2e3662382ea970707040d8446f866211bc6404b6b86de177a5adc3110d012d5e0f78b1580ee2d5a571c01518f52b860e18c40953f0cd45e34a7180ba01d2520c09d04aa0282005c0e90015281622b8d1c86470c8c1fc49ff87f6342a4f4c30d176d279e22b8c8a8d731ae466949a98b7e13da1a1c00106851b16362891a8d731ae46a34395815e0e52372c6e517cd0f461e882d493270d0419f899291c710cc520484993fe272a1bac3750102027241fc9131222129447146af89c620fc5bc411381fa044a32bcc1901c117560ce81950479156e0f18ca28a8b07744e8452d8026060c11e445396d62eaa16bc5450a1614345d782250442137c661893309a106ae4d4852d0ab606ac4e7421d838a143a0d5c45302b20dbc0d589ab043a175419e89f70e1e27920d5c15906de006402c86570d6a06ac03780c705ae011c4f2801b067a300457045d5868208722adc0190a5a21244a680590cb61abc16c84570cb21b040ac836913522e346ad89e713e627ec4f4833507760d2453789ad086e08742ad83410baa2812537c3bb01fa33ba4ffc0ed1349279e19e8c3093670cac1fc44538032016432d86af08a60b624d8c34113fd26a60ee8a03109306842968bee907f0cd40b68205179d03c603f80f101351a5618082f48c93031c0278d65008d156e29d834f06822812296c9cf034207744e881bb19d1114e22b8545066a2f3a169c1c1033e2df40b58b4f0b0e1204168855b08a62eac0d9807f03c62e0a158c04b17e2013a0eec1dd0032067c1588ae3153d0ac662581fe849b07040f1822084470a3c298421d886e2b820f2c4e914e107765ad894503ca01540d48071093e07bc00c82d3043a32b402c8659049a1b0411189a913da06843868b1513ce27bc2f68307107e2124433817703b9088e00c821d0c92115c65681a10562152411189d3091a14b431084d08563087400c80590cb21b040d482b1162a2752158cb0b136508760dd81a90342088410e8549034206c41448a6f02d507960f281a10d2a27220f2c055035201c45d982b103ca006402c86590d8205646568055035201c44d884371ab60dbc4ff8ca50876070442242b1859a06ec67c82b1055607845f48d430dc52ece0f28019176632b46b58a08976706844ea801917b6115c16c86af0d862c2a2ffcbb318b2224c2ab85fe99f306842a48224987703c468a4b6d8de205ba17cc02705f1297e0378a5e94172fa41c682fa86af01bc5b641ff98ae274a0d4c1a903fe00644e7845f05b21abc36189d518ae0d5c4e944f789b213da4a9c3b107b91b9e5058c4a835306840d481bb18ae33fa0d4c1ef093e00640d481a1195a07fc03786e700b2093432c86c1161630ec4f7853f091a33e2373cd6b12a513ee37384fa9a2b01fc5bb4cff803205b467f89d2987732b45044b0584562fa254fcb6505b106a65828019037606840b6845705b21abc3618c4b035214fc4e941a9834206ec0ff80190352089411082a91a2a078421a80c9047a30ec0b5887700fa0da454f809c9ad313545e5816e82270f04088811299f3192422b8b8f99f205ba089c0fd07822e3c03f8112960b07fc0ac8d6906d20dbc5828d6b886a00da582c01913f2344c63f85b9160935a620f80369acf12442684d65804e0c126a8c5b90c8d07fe0ff8b5b8032315c6a886af0d862d6a6a8cc09139d329662589f6964b01bc1808b2481c72efc0714c6998d20d4a5f7c64916cb115c5b942d7860232920ffc1ff0a920ad45f78c570a920ad40ff801905ae2d925f7c1bb193225125b2ccad12a10b5e0e08c9883ff315c0ff82d688eb11d42c1817285af00644e58d5113a507fe62b81ff0376068400c89d318961b0435682d706d22fbc5a580e508820fd44e985b9189613643608ad316ca13da5f7c6590d822d6e62589d2849b006412641ff8342152415a8bef0342192422b8b5b03fe05b25adc549056a06845ad4d638306004a5adc1c1044925ee0dc897b16b5308600c8c209abf16e46af4d6186d2357e21e8c7e9abb069c1808521011201326adc33f084a2b826acc2d10025355e07380d48a330d0428c424d867a0932276c4ed03652f76129823c948b0cfc5224695803233ec384845717ba1b021a3c3470d291bde21e83bb0ded3556291852709a1146626c85189aa71c741384d51868231aa6a7c0fb172d353611580a29a9710bc6908c2d868230b2614c91d18520d0a6a4c6e5069d0c561b7842f0586247436086ad062a0b5c00183fa9a8f1b0c48e4d4585160ae26a1c07d0025350631d82bc870f0e1c3e94d3f851e17f269ec0171231101e08483b5080d34ee1b7842f187534e6384848f867a1b0435f86c30d5a1ad4329848f191d34be00b82d908ae))) (q (q (ReplayFast.packedGroup 6 0x9340c38151105d061e12a80cf008220ba08dc97101bb06ac4ee405f823603740c380e506760aac02f815111a20ac2155c0dd030e093419d82ab0552054404480c70616119c5ee8c051ac60882233c187004224c21e5c31f0369037601080dd0412061c0d840dd83420f2c2c38467030e0394126809701ba26142d5822105162f740c18ce106362cb41f983f90b962f6a06ec1a1079611dc06e85ab8042061c54a44ed81d2265a06ec089030e0394126802104420a2c27680dd018e0c1a1e5c16d030f03941268097041e083410883cb02aa0aa40b48b95030e0fd45978845018e330c1838d6717b9061e0b4821107960aa415a820d018e2f2c2d5824d0676261c5ee84d1030e124416583068b570f2c010813d0b56272c2ebc0eb132d16ae072871687970f2c18d824d04aa14ce670803d019d0f2e10780e5012e0f2c08d806112f20fe419383cb01ca093404b825507ea11564638ce082370394010808902350f2e07280210b06073c044845517e603841e585dc88ab03941078b950a66073c0b48583012e25e41f98c2d064e16ac4c285d708aa061c3714533849a0954463863319c214cc5af8321064e32e414788a2849b00841268211126308240d8411b8e2e04f408d4911863e26ca468ca81041e3102269c31905ed09361168021192209340a882b51796134c154808911a207f41008bdd030605b46ac8a89002523460108b8289a7068426a84d302d22344110487190fa21c420288369147107422442ab930e284c0738a1a849b0aac12642b19436284c0748a32849b0ac45af828b0042244412642b196be0a2c01088a285570954155819f019d0aae155802117c624c41584a95840e06c206ecb9501b90cee24f82570675037606e897895130b2c240433b80420cec498c2071223083c0d848ad892a13741a588c10a611ace46986b31155046e146811a8677008419d88ad042206c20cac417032922ee45284a51175231e01e88c691d70fe422548e786ce16dc2af48c1851e2f72456c33b11820884456816910fd22060448d5919c20b3424d433b8676230410488d11082129444048d1851606145ee433b86760824441411b81ba046a2dac451030e0bbc24d433b804216d40d842db8a020b6c19d48c782aa033a2dac8c1115a05a4108880f18ee16d40c38ce1118700f4177802c9183059c10a821710fe22b60108b650402228e10681b08dab1b54488489d8082293a44dc8a5094e22f2422c0c7061d1a1e30189d48caf234425188ac81bb195c06e45b591ce23ac49844ed84aa0b345f48ce0830f061c67043c987b60f64434402184aa0a2401082b703820f2411e81e109d90f2612a8289045a024c1e48b2d19c22bc454443c98b6a09541448021056e07040f084ed079231522dac28917b906560ca89cc804300840a38151172e259a1e4c22d152a0c9c2da83c90d0e33842af8169030e340a343c327065633840c181b2832b065434388c1080a231a343c4030802230a0cac89d11360ffc451402181120a24010852917b900861448bdd012e055409e8c31018e051c0a880bd16a626d415a81951796275401084310d0e2fc40c3885f108a0c340b4821109a12fc60448cb68d0f27542188195037605b404b8873105221a40c183db04421a1c1eb402192b228bc00a843500412d4e04b8155027a30c4063814702a20a240f78b5310e6308c0c181bd17e130c65888c7f0b5a3152611c097186225646118a2e986310bc43b882910d218c41ed83d690e7022404b8ce1196e1cdc65c883187321ce21ebc83110da0f5c43d486b90d621cc1cd8882980b095411e817f19c11a660be8c308cf71a6433d4bb3980a342a5adc36f193e31c2076c43301da2d6a5b1c1c717651bae1df8b808a0f0eec165833702022cbc1bd850707e61bac21d85a916c5310e27181c919221434287847b08d6114c2d68b2d0abe0f241964bf1898e2742516c9c7145a07745f8833d09de34f4169893c97e328a40ee8982945b28b40ee898696b70dbc5ad8c6a8df70cd41dd85d317e20fdc1b486fa89d705f40f6448596f20704276831f09d62e04242855f0b1205c2612c433184a30ba616c31f188524be27181b4881716d45d5430b859a0b2c18541ad881606b2474c0ad081a047a473c92f11ce1284474492f894e12944974b2b86922caa37dc0e50df5045e08b8119032d24e61988b888e23009c38846e598e630b2018c6e51925008601080308917122c1344909894e090a483c17703e20642482c907120a24e44844d0b804e0bfc5d3804b153612c417c4cff85fe009c02649078bc2241a480c60b1201288e2198a2298b710f462d44df88d6137a603c07f180d08a62ba82288d430f0c35046f782321bda05dc0230175328e05b8ca28013014c0044cb38b1a32ca67cc33301f62c8262dc3bb18b51c461808710968f10044e64857857a215a1efcb4707bd33be1e38a0c96930d541b48b4894bb009c52e4ce980d2353a589c303162533160e98c4089bf124c26f4937831e2172018c33d00610f8e07283e285430a844ea42f385e622464488936994b005c19e8c6a9947102c49b43d188be13641618ad30d5a0c5c1e884f699172f2c04d4c818b1a244a623c523053217e261cc2410325241e4828939120d30c614b81ec9273182c49c49078c06241a49cc6111271240630186091201) (ReplayFast.packedGroup 6 0xc962178ade8647138c19c8bac85db09e45308cc885b7185c5b842b184ba1652156c25d0c722eba05ac29701690aae2bd8ce684d70d741f341b5868225d20d8c3eb0701060e1f4838082ff104414d80b70bf615741cb413d942e108450a410b8b6e2cb2030c28b04120afa02fc27d04cd00f601e8183036100f665081b68073006469d402180be095401c8237056e05540a8802102fe21ca010c25500be00e404b80210b06022411b82b7018e04f415c86310c5a18740a881550e8a004c5f4803d082e16ac1c98a6f0aba17745da830710c100f61ca886a80770e943a340218076095402f8039046e0adc0a3813d02a2055415c8021012e0fd401e86370e2e0cec4298a1101a620e201ec03d00c2095402f8039046e0adc0a8802110aa095402f8039046e0adc0a8815500420e944284061807a095402f8039046e0adc0aa803b0572180409e815100c20f6c2b685c70e26199c085418784fe2b2a085c12701de034c233883680c3095402f8039046e0adc0a8815510f600f402f8255007208dc15b81510dc500f612a805f007208dc15b8151012e21b412a805f007208dc15b814702aa025c1fa815110d200ec12a805f007208dc15b8147027a008404b83d9007a237c47c80d30e2e284201ec03b07b2095402f8039046e0ae430082b7027a008404b8563007a01844da818f018e2562030c15100c1033e20182870b31018630083d90ac6333437f86f50b8e213a01ec8db11c209fc06985a30916171a01dc03b00be00e412a8237056e05440a38155012e061c414403b84aa017c01c823705720adc0a381510c6e20b201cc10b093e095c08580930112018402f803b007a0c6c00980610112024c085805f007600e406788c3056100e612a809700c2022401c8093021606d402f803b007a0aac2c3816904d6231c1fa82db055909ae45288b1115e07c44da403b893e2a3401d8045032b1d8c009403d821600e4049806100be00f4158832300820c92067c0cf0cae232a067c0cf114e128445440cf894a129c464403d812606d402f826b056a01845ee828d1182008406783c5007a00b41768194878b025c1e243c9864214d2192c15100f1033e2c3816900be09ac15a81b50216127c0498061012e0b7c1eb8ab114ee2bdc15e80c7019d09ae085809300c20aac04b826b0b0e0ab2135c10b18ee025c59f81b50216127c460805f0042025c12a83c90c7a211415e41b5812e0aac03080930216160c02f826b055a0c9424f8a8d0076011444081b4864b025c15580610126042c2c1826b055a31dc44e882c855b127c46081670d662ab42288499115a2ac4166834b0a62220418f85b505bd09ae02f810b093e024c0308631057a09ac27f855084d7025c24f8255018e06bc158830f19aa1542085c2550216160c135862d0b2d09ae02f810b055a00e4049806104d614cc57e8075012e0c92299c05f02160ab4135809300c2025c15e8151064b20a41d28826855b055431982bc84d7018404988c500c2024c01082ab021606c404b818702a21bbc31888d2830f061c413410b804223041558bdd021602240678097078a009c19240cf8126025c0308bdd04aa033c52782ad04d50c961168097064a06e44bd832b06cd0c961468b0d072a0d8419284188217159c049806117ba0a3415588c100be00840aa82b5057a180431c88b3012e09cc0b488d50d0e22d444f88cd117e232c299810b02c6229a343c27311aa15ac46988b71142235c08581631155042e2d1810a8acf0aac01081b08a67159c2b688d889ab093c483403980c2017c04b8039057a05540a8814704d7209c5e5885a830f0e944174039812600e45cb410b82ee093c66686fd0d2e1c54347826b0216166201cc4d500420aac0448039030d135657e8be287af22ec45e4323905620bc2538824856b05546a042b1913622e2030cbdd051a0084072871700c106d636a890e80c30ad402f8155057a18cc07282ab0042025c19181b5063e018403341b580420aac0da8061812e008402f82ab056a055415e863306462f74030825502d2025c010805f11820ad40aa82bd0c7618cc31c816305620f2646383c480c3025c072833707f2247c193806100723382191c0e512f224440dc430b86320c8a15ac0e517ba0a341558021012e0ad438b83c9061625e21e5c42515f50f2607280210556071c1e58066878b08b40448ce11ab20c9c1948cb911cd0ac663b84d505610cee07283c907ad0ad601088c105562f741468151055a0cec5e580e50e2e025c15a8417197216ac1e285330d0e1d9455a855d0b520d241c9476590da1b8e1d288888d0f0f644ea8a110c1e034c42a43c5979621e443e832508320f1455a868710f50c9619281b88b570c6418e8418856b039438b89cd056a29242ac855d0bb216ac4288869106e21ec06983db142116ae299840311160e9443745339066119e1d2883a856b21c415a883d07fe20d222ac9d50852273219dc0e5012e0c2e61681b8856b1004201887485570a2c5ee424d8516060c5ee4187994206e202fc05f01260ad45e5824d0556061a126c24d113a024c02f8097104d0aae02f8093055609341d2830b0556017c0498a4f10510c2e02088288557095404b805f012608b4155845504990ad612a809700be024c11682ab049a0ad429942ab8eca32e43b3839b07321db45f38768830f)) (q (ReplayFast.packedGroup 6 0x91c0bb82ed0f59043e050805f117e1d8c050805f117e043c3c682130e6905d628184be82570b2c16783eb1179043e050805f117e053439a40ad85a20b343ec8abf0efd017e4ea8611053e1db441c88711112017c3dd85b3188e02b43ca887304261d1a056c329194d017e05689d5053e18442d1810f10de017c11f80930f5d017e4ea81db10e20a7c444877904f2017c65d84090fee02ac133869b02561a4a02fc1db10e205243bc8279053e20e416882cd03461d1c109879503e6017c34e867f03b205d40bd849d0f11076e43881490ef209e4444829f1072145428e85230f12068c0bd874704261e540f9805f0cf6076a109c21314e1043e14f89d50c222224056877904f220e412480a7021e1a4c14cc12b0a3a148c3c4817b034504ae0ba89d510720b44166849d0f1205ec0bc81a30efa0a6410281ec821f275430880ad0ef209e434d8aa2815b27544448871053e20e414d8881081a313c29187890346275430888ad0f76220429188f5059a05fc3fb8139015a2754308817b0eba092405488d281432754308829f00220394050883910e22224070810f0eba2f5c04e8a53025a1eec13a812b0ef20a6c2068c4f06f904ae16582cf01a6185c1e78380821f03944ea80a110e222240708611059a1c743bc812b0d1e09e404b8ad50f5e1a5c3fb823f19921eec0558685155619a41fe810e8d1f04ac3f68a5307b61eec13a80d30c2d028607280110d1e0aac5e580a08d1f03940088c8a86fb1e2434780e513aa21c444480e1053e20e430882d1059e0f3c1be8aa70f7609d434b80970eba0924096861701a61de44408ca30a461fdc0d180a902f6234e349869b15491a5e07280110f5e026c11f8cc90d0a1a5c1f387790e3b0a6c09f88e88d1f27544448871053e20e430882cb059e0e0438e858914fa311c3d787f7034608fc664827702f61a1434780ab0ef2234614d8cd6919b0e743e948c391861f22462c81b0c262012358c8c50d610386193801101c222b406f48899112184430588229197054c39948c98b020b2c1678380897f0b441658579097e1202463c8050c2a2062462c8c51016182c40348c58c2a183441048c3903a183440248c18fae22fe16582cd09920c1242ac2cf059a215245ec57b070122ee0b78ac50fc522e616589c68edf2754193831b00221dbc1fc86110eda0aac64548b7873a1fd245ac819103a180c40d48b393aa004404d80a102aa0aac41b48b186520c84111c28b044522be19481b2915b103455548ab84220ca410481b2892f0b4416684969153203427a881a914f081c5bc48a5914a229c40586031011229e304860f1045229640f88210c0a201a2b9c7750ed21edc2b9875691470b2c16683069143132439a489f85a20b3428f8932913b2274411860d101122763098607101521c6438881f0c2a202244dc011013d222e1cd87f0830716040c148899042181c40f488193aa21c430886070a82208243ec9d50f9a1f2c301860f0f9e15043e1487b808e0c1a43cca9d18c121d61cd87be90e705343a348718c22184c403486f8eba18443a7486d84a605aa435c5ad156921a61cd87c0892f147424b485b84662a0a42ac409071d21462518786909f169c596468d847e33221e4cc2b0d1a0f2240ac8150fad2116020809e907b0b2c166804306111e5e3f087e30c061f920d1c1a30f2d1df63be878a902b12843f047c7953a05aa3c4c7c7102d1df63be86110f111f1e40a86110f8d20ee3de87e10c221f8a41cc81b103218443e44837900a206c3078818906b2074303881a906703ac506482f8fc220b61cf87d290571d441d587e090530b3c166874707560e7c3908b0d0e71209e0078011196d20960d58a388f430e8c3e04767806634c467e476585960b3418387348e2f0b3416583048e271f4c65c87508e0b1fa43f686fb859e0b341d5839f0ea62c343f3403b807632da377c39b07521d52375c2cb059e00440638bd48d2b009c34a437987760b2c1bc83730b8d1b8e1f8809907ed02160428c968dab18b415840dd81ba26fa359c2fd173d1a1e12c8217159919d6301859f18a5135625384d48bbb08246a2455389ea15ac2538ccf0e0a1bfc36c86f508c6154c66843f382a22c9a1b3c5ad0bb90956197837307e60d9c5c481ac83471e8c30887a0823f068c027825502d5020e0118082815b02b414d840d023e2aac5f984468cd702bc056841c8ccf15bc1138675120d197e65f869a8caf096410682b68c73197c02d4617997a03bc332869e8bf32fa417d410d81a604322b9c0d30bf1064e2b981928bf7054453245f9814e04322e8c2530571173e2608304830b14ac0c285308b930cc423e850c8b8f300c59d449b9ab2126a2dbc4dd0a6e14aa218c4311a922e8a2dac3bd0dd5166649189250c2223f22cbc4250a69161e1978b8906e60de4568802705fe0efc60e855e8acf06f463d455d94ea33642e8453595ba3222299c92b125a18444814495802e33f2245c5c90b9e2cb2211c3b10b7e108a0e8c33901ee32ac0e8807688cf08dc11881ae84d305ec28b8a46821b09fc134810d0cd61a7a0e8c1d115e5113e0cf804f012605aa20bc027060201321fac4530a1d0fa631085f887cf168c0c3433b82fa0cec0d743d9816602ea1ebc43b0df50f162b5844e872b138c1988c9108fa343219dc23103d900ae015849505ed) (q (ReplayFast.packedGroup 6 0x1f0c0538761064e0c6c08280d302521d3c04b83f9088d043616782d10042017c3e780ef154e2f2c3e589d50c1e1f0c0538761059a10240bf8a490ee2034c094874e81df017c0528bcb0f96275430787c3014e0c9c18d858911d5029e02f80210f9e02643df87cb10aa21a2052c05f014a029c07787c30f920434131859b0f7904363e4874f021a0e9c3df410d81521ef2077c0a700be02940bb80210f9e21543e088cb0f7e0e743a740a7814a029c0a781770022055404e40a780420c9c1678321059a029c11c828f051a202c3bd8419072e2d1c3fd40a7814e029412e82b8814f0084455881d0552029412e80a70a260fa2053c32916c207f40dc80211156207405283270596003c1908011059a294c5558295022a07945b080df041e08340a380470fbe12e418440a593aa043405280ef021e183c01080a7104d03be10d8157106d029608689d5021e183c010805f05a20b2c41c87cf0f8604fc3a7825102821ecc077887d02720a6c20688d10a2a148c28e853f0a760384092855703461e2424080a504fa05ec3e2822f0dbe317a077c05f021e275430787c3027e1d3c07781418042017c3e78aab08121e8209fc9d5021e183c02f87c300421f3c093813f0292038452980d2821b2754087860f0042017c08687cf0f86050455584090f820e8c465874e82832754087860f00be04343e1814102861cca0a0c05f021a2754087860f0f8603be09380d3029a1cca069c05f0ee21ecc2d18761030e034c34d869f0d12199407783db0f7e05043a780970f4a0914664414184fe008402f87cf13aa20e414c83e4821b2754087860f024e0084193800f0022076407280a7114a20dc65b828f028217ec3ba80df0eae294c3db85a304fe0f9c2b9869b07fa0f9469f8c4f0a461ffc0bd879a814f275430781d901ca049c1938011028a055c0aa80df0e4e1d2c39080a714a61cc2053c0a7051e1d142d1827f030e043434d83fd07ca34fc62785230e7e05ec39641d983b2053c0ab872283b3003c0088769029632da0c9c2890ba1043e010805f0f962084147810f04a60ae402f87cb13aa064c0ed8836821f017c3e5810f03b2064c02f88b30f9507660a58746821f017c3e5802110420a3c0878b510eb9043e05e805f0f9600443a3814b0135008602f89d50bc2043c45288b50042180c3e581d903b7055c3a341d993aa180c0c982bc835b197c0c3419384361d1a010c9d5021e1784452805f0f9a207c0c981ad0fde00841d4875e80430c9c1908155004219ac22441ad821e017c3e689d50bc222d40d6821b0e9106b62f089d5021e017c3e681930b12042c4528253035a0afa085c329064e0a2408541ad82ae1d220c9c10f13aa178445a8193035a13343cb41ad93aa043c2f081ac8327043c4ea85e1032606b638b879683271e2c087881f0f6215a4122805f0f9a27542f088b505960b3424f819310221e5c25a8817060e11340178c630cde19c436d86d704d22bbc23187a30a2a13bc104854c8327043c4ea85e1116a13043cb417582ae0afa087c9d50142043c0ba81770fd62f2c0d687b10aea29fc5f781930fc506b64ea810f02ea05dc3f5856d014229fc5f787df03272b1425c881b0b3e1eb4406878710260904226819319721fd41ad864f0d0a089a0c9c369113505d640d86051009043e0508abd0fc605d446080a1157a2754302810f03231f540bb87d0821f275430280a104ba0b3c16687d514fe127c25984cb0fb21dfc0bc8bcb0f4e090408787d3072632e40d680a50ea21dcc114828714c1043e120817913aa18143ea810f0cee0e740c8875103de0ad2087c6e104d217743cc40a180be1f2445f87bc80bf275402f85e10c0e222441a88bf0fc5017e02f882313aa043c438829f103e092c0c98811107621543fc883905960b341d1839b060e0c143af87ef005e12d426680970f121df405087b08327275414f810f1076043c4ea829f10720b2c16685ce821f017c08787e3098a1c5a087c05f021e206a0bbc01105562ebc0958ad8821f017c08784c90fc5043e02f86f1117502a62648cd88143128c0bc819280bf275430980a100be043c054889d118a311c2ab8acf02ed02a608780a100be08fc0ec81db117e227c3f28855188e155c2ce85b319ce2b3c3bf87d10fae1d443e987b50fb2091c0bc856d01520d6c13a8a1883b707644ea82d1059a20d43f5880d10aa29342b687df0fea204c562835b10a211345e587ad0d1a1a14345864f0db216ec23141d993aa15e46738175106a1fac3ad8855116d043e050805f13aa043c0ec823f03b6099c41a88bf0fc9099e1948321059a21542a088d10b3a09e413384af02ea14ba13cc3210e2e22fc25c84e684cf14543ef877f0fa21f5c3e9851d0ada0d6c5ba87d883b72b143f288d10aae2b3c3ef41d993aa184c0ed417783b205da087c0a100be2754309810f03b7231466381db02ef05dc3fe817582ea21e20edc9d5118a076626487d482ef115c5b6410f8142017c0ec8cc70142017c0ec810f037621e445f81db093e12cc0bb879d0f0a091c3338bcb0f5505de2b584f502ed08fe16582cf0af604ac3b7838082ef1dfc3cc87d903e6091c0bb844d1889076e05081d9021e06ec02f8879117e1bc43eb87e50efe1e643d38497048e199c25187d883b3017c4ea88350f3e1ddc42a87f501561f7c56287871796) (ReplayFast.packedGroup 6 0x179409285e282ff09ec2cf824b00c218042c5803b059e0b343eb881503fa1bf436d871504d217942f18799024b0ff428a838f024a1f4c2028772828f18bc01d821902fd012601d80490fc2051c0f7818303221f8c31789d5036205fc3de41b18c1607d43f286190f31064602487e10fae0b3c16680610c0218ec3118ccf0f7a1f9437e81f50db61c543cc85e5113e0ff43ec838f070e32520c1c1830fc6018431d87bd03ea07dc3cc878d113e1f640b484a504861e9a0a3c0490fc2093c0078011028e060c3f180610c76188c3de87e50322065408682cb059e16140d8419184f6167c03086010ac60b4416582a30d4e1a9438086f50b1e19d42e2849f0fa213bc5484183807618bc2bf89d5109e1f9430587bd043605fe0ab82bc828f01243f087d702fe051c0c087e2828f093c03086010c76188c66787bd0fca1c1c13d814682ff01243f0810d8fa202861cd83a90e25012620f82cf059a18d40c880610fc618ac5338751046a0e4c466403b8e8a043401d80490e6900ee0c1803a80931d1416582cd060a003c1838049197202820aec5830abd053e0d188c902fd011e1b381b680771d1401d89d5008e18a40a740a18e8e1cdc1cd8738807700ec0ae873301421cea106c8c70f910576023857702ba1cea104c1410e0a32e41d2888a840316042bb814083fb1594250858e82bb00ec39980470c1a213c3a540a18c2a1d1a01dc047007618c43a2403b808e00ec2c0884f0e9602840ae873a83cb15dc4274183808e060616582cf0305057602382cb059e060c01dc03b0e6d025e2c0884e8077003c008803b012e32dc02385a705a20b3c2af85771051025e023803b0ce61ce43a2810d07361d1a01dc74b0e8a011c16882cb007615fc27f848109821cd201dc03b01421cec0868747012e0b2c166873d0e6a129c0ae872d030209a4106873e83030574396810d0e8e025c39e86e10cee13541d4872b0e42084415a415d807604343a38209051605541d48720821b22fc39a40a193aa011c30487470e8a2284086403b808e003c00886330c5a00ea04bc729012e1d1402382170c621cd4266854e812f1ca402382d1059a025c55f86310791025e3948329064202840f280970a55028645880a104b2011c30e82b881430ca41688321059a085c100852f0302025e25e8734808f02840ae800f0eca011c025802f0e8a32e411f80970c6a07f42648257112a158412088310f061ff43d48179094630e2120c15d001e1d94023804b0e8a025c2648cb50e6d025e04b8746847f1d140ae800f0eca012c39f82cb059a083625a8304812f025c0ae87650022003c65b804719720e7c39c409782ba003c3b2804719720284025874505960b3431d85cf060a127c106873301421d24127815d001e1d9402387450e721cf404b89090e46024c39740978c02158c2c786ff0dea188c3a5867507461cdc3908121012e1cba117c2cb059e2f4a114cad70041089e194831b0a1205a4287420d82ba1ca20aac15514c907f62bc800f0096011c262889483cb0ca4007832100220b340c2849b0a5503be07787f483b7203c3ac83a30fe505760ae874483b308d411d81ae82831c140a083a9074e201a0a0c75702821d720bfc1d90eaa05fc3a941d983b205fc1d087e883b31fc41d387e6836718dc31281ad8346061e0d681870fe20eac3fb41ad8eae1d741cf875483470c9c1678321059a0e3c1c980b70831062616782cd016e0e5a0c3c3a30742201a0bfc39d07321d5a0aec15d0b4105ee1488c9082ef145c142414f801e00440a7415d899a1cd20a7c829196d052616782cd1679017e02f80610f99008603080211045051e35482a2828722a43c9410b851e042a0a0c3a50df504fe19c8cda8273006416c40cf8c0a033a094c1c9072904961018698821f0cc461b410d8aee1b52015c34b005501862dc806081c30c7c27040ab846a282a053c1c90d5d02960138d5c81431d24030c0a113aa029c0308837014a086c05540a58142029415e40ab801e00443a3860f196d018607080a1014a043412d806101560b340ae800f05960c1425a8189060e010422482cf161a00843a5828f081a02ec11e410d81c202840528021021e043415e410f8156038405080a5057a1a1c165800f059a086c43d410d84361d2a070c0ab05960b3418380e10eb602ac020874481c30384010881d10aa347a077c3a30eb50386053881881a70ca410781b281571f7c05380a1014a275405586870f2d02ae01087e501a6003c05080a50156096c02680770e69034e45580a0814f0284052802104ba029c45f87e501572b3410d8734814f028412e80a500420aec147881c814302844ea805f014a1f2c30787c30892017c4ea87cb0c1e1f0c05387a5048a00843e78409081a1f043b880ab0f66168c06983a30e9d02ae055805f0f96275441c80210f9e0b4416785b3154e0a5462385150a3a068c3c4828302f608bc36f8c5f07361f142c287be81a7017c01087cf13aa1f2c30787c308121f0420680d3012a21d2069c05f0ee21f2c05387a5048a15bc0d68760814f008402f87cf13aa0b441678bcb0f96183c3e180a70ec203bc553810d0f820384206877101a604a43a7809710e9038602f80210f9e02945e587cb13aa183c3e180a701c2043c08e8770821f0b3c168802100be1f3c0778aa7014a2f2c3e589d50c1e))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c05b8b2d0bd62c641c0800f114601740ee806b12da0dbc3f5405d8076011c008804102860b3c16680610042017c04a804907261644596838f0bd60c84321800f11460b2c05b8b19070210fc03a805d018501260568097009205e404a8061002202a44094097802200843e44049815a0104010805f00c202542c88011012e0122056c0110f0d012600880470eb60104030802100be02542c8803b05960b3c02481ef0fea0e841ce88050fd60e042208d2700e9012604a8061093e0044020802100be180415387f5026204b41ce8805009204ac3f540a98972003a04bc2d1059e09ec13a881d154e1ee204ac0110082008402f80a90c7d01263b5801180c20044264800e80230b2c166800f060a00ec0078049008e0104010805f0c020c9c18d82cf059a152404a8011012e05dc1c780ad00ea11141fc805d024a033c0ed80d30fde1fb42a9878081a71bbc1ce87f6815b0104010805f0076053422080ac819f1d4c3ae839b0ea902b6165800f059a1bac1834097812a025a008c095012e004401d800f0092011c0a6821302d9004604a80410042017c01d800f002202b45fb814e815b0104010805f087e02b419382cf06420b3420a8b0d02b502b601d81490276061a04ac00f0092011c04a822f02dd0256007803b0082008402f854900920254320844100ea011c693409580760104010805f0a920c9c18d862307ee03f40808074808f018402384c1001d011e0308095008e02a6020802100be003c323881902ee2154077409580c20104010805f008e18fa030c2cb059a0c140074021812a034c030800f004205dc0d940958082008400780a90022033c0a38329008202a404a85850042033c0698061021618f4147803b021a31e401d814b00760b341f980ad1586061a086c03b0296195c0b74095808202a401080d300c2042c31e832706360b2c16782cd07020fdc04a8b2d0bd60e3c0c3410b804202a4020803b06520c9c18d82cb059e15ec12e810b07020fdc0a588a7056d034e02080d3103e206c020825d0076086c31b822881a701040108809059e0b3408687f9161a034a086c02100820e7c40440d387561d7a067c327063602641fb822e804302a402082cf059a0ab4007817701a608bc067881f0ebe0e8c3fc8855071e10ec01040cf81520ab406788190152003c16782cd01a608bc030843b071e033c0bb80ee81a7033c3d6804101520ab400780cf01a62064030860105960b34182849f0241034e40d80cf8076055c10d8d4081530104054828f019e034c086862702aa215403087f9103e0e8c3af410d819e050406980a9051e0fcc01d40cf8152010401d8329114e188403087ef04ba0a3c01d80cf0bf604320aec17d0a5d04363af83a7101102a6054800f0076055c0698177021a0a2c0088b35013d04360208021015200ec0ab80d300ea043431d88af00ba1daa086c00f02ee0044072809c8153003c01d817501520502056c235168502a602080210c6e00ec008809d0296097401d8011013e15f411380ad02160adc10a820f02d9025e16782cd04121c140a0880707322c343fb4047898a003a020c03b05960044166800f012e011c0c0804113aa1ac446184c901520c2437888448083003c04b804700820604086803b114606242e58162815b0b4416584c50901010600780ad00760ca4020817f029e017407984528083003c023803b008218a40ae4181815a00ec0c881810c62060a0c8c0ad0076052c0078043042a01da0c0c0ad0076052c0238097001e034c15e862d00ea01dc02e818110da0ada0c0c03b0082043419382cf06420b3411c828d08320e5c0c3414f80760b2c16683090a9201da056c00f0022053c0bb8181013602b42e58bca8303011c007817702bb025c0d6414f801e00ec16582cd02ba011c04b814e82ff00ec16582cd0612152403941638082053a023c00f002205dc0c0809d007605fc023805d029a058c0b48b7300e90126024803a808f0044023800f02ee060404e4049899a20f2023c04902fe160c1f683290916011a0bfc17f07da003c0bb80111192027a0c4c57716590126024803a8307086c563417f801e00440a3c1770135025e04b814682ef00ec0bac2cb059a05720a3c00f00760b2c166814702bb010418341478022169c056809e825f15bc346864d0b8904963c8874d073a1e3a086c20d0c8a2752067c03b02ea017a056c2d1059e0572024c14d1981003e3ef80ad0092003c067861f03ca017a067c049019e1f52007c7bd0faa1f9400780cf8fc220ac3ea82cd074a1f4456a882c801f18344ea86290fc6033c38f86a90e321bd42cf800f00220f543e8810d054a04bc0988195012a1d42086c24704921dfc3a884cb1969033e2f280cf07fa0ffc3b981890fa502b6024803b015a034c086828f0c3a17ec100884e821b02b402487d50fca1f7c31889d50c12330c3f040d38076081c06940ad8fc6018405686250fbd034e069803a815b1f8c03080490faa068c41786370fbd02861018b7880931f7c024877f015a060c3f0810d0c0218ec31786230f7a1f8c3f2859f02fe130c0508177024a1e62086c0490efe060c3f089d500c21f8c0a387bd0c161f9442785810219060e31a8cc681430184300856305a20b2c16787190dea02843e8858507022a441e784ef0b85049613d859f00c2180401d82cf059a) (ReplayFast.packedGroup 6 0x2c44603810a830f117c1b788ce830310844a9412183920482017c02f12cd05fe2638c91052213ac0b641778b5a3242091cbb708e20724271816d099a1722087c9cd078e265a085c0b1024503ee635899081af31ac4b640d198d627d205dc33d016b00542b340978376043a036c33d00bb06f431c402f966600ba019c1cb016d00be019805d012e00bc03680b500d62e444ec40b58066025c02e802f00da25246248c5713ed01b603680a180d62e4403182d280db028419e82e7066601b44d28c2f0d821b342198bfd01ee0c340c489968143251c6248c5713c1025e4e589b50066017401789c70e121b0417380a106660cf41628097172626944e881a301a2346c06b8177038e274c4e684d702ea2eaa04bc2e706660b8422b809681430ccc05040978e121b0c32986bf0d6a1b1c325833d128a063c04b8c6c805f0174019805505ce00bc07d8ba513b902865ef8a8703a611f45db8bb505c2010c54b4097814200d202ec033067a0174085809713ea27cc38489190d7e000435a834505d227dc1c18b29038e07ac0f48b4f047a02d405d410b80ba33a40ca89a4812f017404acbdf03a6018c090810a80bb01541738097005e269402e833d012a30bc36086ad02fe117c0d6417f867a0154173802f134a02546178d11129d025e04b8095006627cc04bc09700ba0cf453480fb129e0d4c22f89190d82000c35683d105aa25441b48b2903d207ac06481799a9a304204bc033194a253202ec05505ce3064017805d012b29a44a4405d80aa0b9c60c802f134a0cf46178d1102f205fa024cc1900b900ce02a82e7093e00bc0198ba106722e4c04a89df00aa0b9c24f802f00662e8419c8095067a0b144fa804913fa0f1c4cf83b3085e0d4436086bf0d9a1ab40bb86b5093e0cf41b78c6b05aa0f7400082e9070a0f12024c91b0d7e1ad419e809680670154173849f005e060404a80490a2a03ec5ef849f0066253a0c0c33d0302061c63889d8830f0cf46388333030d060604a80490302296c4ef41818092025435f86b500aa0b9c24f802f01f60ccc5ef847709ca253c0c08cd302ea27f204ac05505ce127c01780fb036e025208cc31d063217d408c841c812b025402a82e7093e00bc0d881b303a2251c18a894a83b7044461d41d1867a0d4c36082c5078e1ab43668947127e0ecc0bb842f06de34920d9c095194a06c44e34095836202520c3c04912921ae40c389f080930154173849f005e33a40e881b30092253a0e8c05505ce127c01781b303a203ec0db895083a306cc0e882c51a96068c4a241d183660154173849f005e03ec4a481b780d22e5a0d9c1b103661c2436086ad1a5e27820d9c1b3067a337c4e341b39896123c4ec41b180aa0b9c24f8cf9005d012602a82e7093e3064017403380662e32017c02f12ce315c0244023804609340b5404980922c5458989ce8093272c4d28049138e06560d18179867a30bc36086cd08662daa024c9cb134a0cf461786c30ca61b0435686cd086601245b589c6812b276419e8095129100be0178967139e26940bc847706662cfc1b4833d134a06542198c2f0d821b342ef8b13066630fc03b8cab132d06565898477032a25220bcc9cb13a605e419e82c51a36068e4cb80f700fe032c5908013063a301c5784179867a10cc64986c30ca61b0435682c51a3601264e389451646265a017c02f02f225c44b989a5179a01c4024896d176a0da4219833d185e1b0c36586bf0d6a2f3403884771276259417580bf10ba120c1d7818b0b1613442a189770896215a0bcc02f12e625c401789a512d2298c675893a805f269401781790346280c19e8bdf08fa2ed40728369184a16e4271813e83472c4c27c8b1482f300bc4d289f308ee2c4c0bc819512bd05e65898a87175201da017c02f034605e4501894d00c604320bcc9a502f2253c4ef81a71a0e1b043568d2708ae06b61b782d4834727cc4fa817999d605e2017c9a5005e298c4ef89dd02f32a1c1918076812f0d0c6354033802e0cf40198179012d0656694885c826b0cbc09a4191866e04d61dd814681d30a844da40d7858a0cf421983550d820ec4364866d0d7e1b4433180e91a42042406b813519c5062663e83690bbd061e1a68465028e04ec1e18473030334141bf8b8a82ff074449f417780a6307a0bac34d0275020e19e8324801f003c041416f801e171a058c00f016102d600780b482c7003c29640b3801e02ca0aac00f19c1053e00785248293003c5fa4147801e2c720a1c00f0b5105060078c0c8277003c6014131801e29aa096c00f081d04ae007832c810f003c0434013801e004a045c00f011504965118a208243003c2638b4f03d22b0405a83d8821b072c5ef810b801e131c6488b4f052207b411d8c9b011a14b2080c40b036d03be1d884210d8a0f82069c36f085e1a02067c365192d02de27183f480bf005c02f40ad8776104a054c077150102861d184aa812f33f46348571090d025600b876680c315641e6405f9a5633f202ec077150d01260e7833108fa0b840d082d6808f003c57340418b0a2d3201dc83f14f231da010c0a116e5004663b8aad107d003e45c801100760084021800e80430b2c1668307001d0046020801100420c6c19480470a122742010c02102ee003a010c01100820184010805f012a164401d82cb059e0c841668049071e)) (q (ReplayFast.packedGroup 6 0x11ec04e8b7f168212c40b3804505f62abc68b809e813b009c037814b02a2216c53b82fb155e345c04e40818392142c2358d01019200bc0408a850552060a040c02f019204a442d807319ea02044da41298a1611ac23e8d01005e032415782a917d20c3c17b8a8f0442081c26340c983920322081c5fd0bee08c42ab8594819300bc680850b08d611ec064812f004e04a45258ac905f6146c08141298b262bd42218599025104be28580c900e604ba064c50b08f6032456489d508aa110c2cc40c9843e078c285821f08fa34640c48c9103c203240ed8d5302f10626046818902d504860908c908307067452585d5016617e20bec8771106182444340a7807e029a04bc4e3012d02de0e480b682ef0cd405b4011893e004201dc49f007502c653a80b08133180404c4101865604020b9c32f06f105760178bd082af0b745d940e185fe03820a1c30d012104fe53689cc827b324443581ca825b01d443b412981822712092c1770bb1047e4c18a0f01d628ba025c04b023e2bc2090c19302d504661b1838e8207110c57a81ae805f00bc071c001139102ae4c681ab1469018600c8be4805f00bc071834b091a16dc29b84dd157611c403080ab0bda06645c740618a6e0d2c26e848d157616dc2388b0f09be2dc403082db0c3a35540f281a503320e2c2fc40e3805e14dc06fc1c91909034e0a5815707ed00be06981c9005e137419a84df0696173428840d388f600bc26f8985153e00ba067c0990249030647e88f103ee2392058c6f10b6205ca04dc6f10f8d026621c8a230852287a040c841108e07c4425407d827a10ac5124043924e249430388fc805f137c03e833903a62f1c01783c302ea325c2af822d02e100be03e8081150e01a40138339178e074c5ef834b09ba04a4205811d005e02646268af7025a060c04d8043011a004a04dc34b004e327401586610a3e0a745f5809281330d2c0a18098805f074c19c84dd027e00bc286408189ba01f40e98339178e2f7c04080f308162d52040c07d150e01dc04d847b00fa0ce426f834b0182050c2af8ab7010202c41158013036e2fa2058c47b06720d2c060814309be157c5e3836108fa06cc1a5853b03a62a1c014816b0baa080c2f78c14813701f419c81d30696137409f850d028614e455a81ca8133009c00980cf178d024e013804d15d202cc0cb407d824205f403e85010a0611ec26f84dd01a604045e3407d80fa072426e834b18ae024c0fe8099011b02340b54099812613741a582230312315c26e834b01260724100409383d2072403e834b02fa026c0fa8099011a024c115834b09ba05f423d84df189a34640098be91576074407182f1020604645e4815f192e095c2f9863f0885026e1a5817d03ea072462b81e902fa11ec23e834b09ba04bc64880b109be0d2c26e807f01c6131c0b5815d04c2097c31f809f0bda149c18782f280fb0d2c26e809b0456037c1118be90026131c03e8ac081bf05f404d81670392315c0f480df1369026e0e48c570696137404d820182d607f6233825902b9026e0be834b013607d62828c42813705f40e48c5703d2026c097c9b503ea2a7406fc859108e07dc420409b98ae07240f4817d01360d2c26e84ef0c0204bc058ca53098e05ac295863f052207641308a54813711ec26f8bbf01be01fc603852903b6131c0588ac10456026c20d816a825f2164429884d025e2212096c0270696147409682fa83eb275444288830c2221620f5c1c90a1504be2d1812e83d3315c03941af835e27520f3c07f0a5230ea0bec12102f906be29989011252181c47f417d839608ac62b8bc5035e05f426340df80fe037a071c1d104da038a0c2cd09199610440c241e58c8e17a45dd415d83b205740d741d185360a5c29841cb839205c20aeca5502b9037e5df80de836f14ec0f38c150bde2aca0d9c30f05e906b6412899483132c14009412591c60492017c539005d05fe44b8aeb01e601da094c0f715e5034e5df8bc681872c2c500406581d6019205dc37106d61af2032c3b301a500ce19c81cb006603cc0324033867200ca04bc1c908a6142a048c07310c101b6378816a80c3186c5b8402f828601842ec400d812205e2000c06d0186000427c802e8003003400089d31892273a000c00118ae00be017800d017626d2000c001005e003400a806d067a31ec04b89d080030b9c036800113d22742073c1bd1369030e036800105ce2744053c47d0662048c170408388e22fe2036c9c71a720032027c457014d00364a2800180da000427c802f025201b40ee89c680030004072808300da067c01780c3134a01bc063800d009e0b745be40c381ca049c0738849132e0dec588807f17e60f0406182550526032c0b184848003273c036800103fd020e094806d09de0b4a036c9b500da020c094817f005e03940de87090d822b4c4e582e5065e2cbc1bd845708da13f42dc898507f105fe0178129037a30844e34083867a00bc09481bd15b62694041806d825201b4017412993a204a40e784c703c607845a78af1047a01f4009412982fe00fe5db81c9025233b401f804682ff271c0178019035a145419e8c7b19f6043e0dd845702fd00060178345189600046134083805e03ac0418189021d06c64e580eb021d06b64e9812113a1068e091830c832b006c0234189800230a2085c3c101f2) (ReplayFast.packedGroup 6 0x312c36086590cc603344cc8c910292148413289d900f6024406c40cd87fa0f5c0d88c648197278400c83d71a7627da064c00112d6017401983c7005e00044eb89ed13360f5c62589e518ce1b02054cb590acd028e248819b019a33fa02ec05d136901a600089ee80bb275401980a3018e0174013834905fe2bfc67f82f5071a01a42588ad1063a17c40cb405d8066028c000805d153228ba02ec9d112ce00cc0518a99087e0f1c02e82ff085e243202ec001023e2d6402e40a3818e259c4e389d10002109c4e48711139d025e1a48aff027a2b42034c0c70e1e17b4013843f05fe33fc574802b18b20e3457e403b82c624d2019c003007601a4019403b800600fc04b8969012e000c01789930076028c4b7842506a21b0435685d3088203f463f8a051869028e04b896f0006025c4b6891d0d821ab4366836f03020b542dc845703d5025e4e689c700060cfc2128ae506a20da43608b850d5a04e422b8096812320cc5154007974e009c17f870f01920c6404882f4800726d40018006813f2a044b9400393a2027c5998002813f273404f89668007274400389cd0152028c07a82c30002000c4d589e50e1a009c38786bf13ee136468780471339000e00082c3067e26ac4f289f308561c3429089190d821afc03d80030cc61b4403f899d076a042420386e50502036a051c0a9139a028c674833f038e252400b849518d2115c1a98d2702e21b0c0c58653006a2f040098aaf07520e741168921099e242a060c0a5163502d60008a288147028c4b6800701530c544e640a3800e027c4e64007800e271a04fc33f0032165a047c00113d500c6013808f002500b601880a8800f27440718007005a0ccc097402d800e2ccc016403186662e72016c9cd000e00c40168b1480b72d24682402d867e000401681bb112e2bac51780e5029a10841d880ef100620045454031800e2c5400383331906273421281c7164205e444b817f029623c408088fd018207cc23389d511ee17fc0a78c58800f016c08c8031000e2fec04f405b800227240de80070062009c17f807517da29640b3884702ca2a6c02d8ad0800f27340188145000e0462048cb7f0251016e18c82f4800f051419f842506aa1b040de865900b6039400380c7165e0dec1ba80a3071e05a40bb4007884a001c03cc00113c9001e0de833f06aa1b0432c805b01ca14d400380c7000201441d886e5023e28c45c2807f01e2003c023858906ee032c5608af104da25ea018c9cd012201e401880e9182624ec19f842506aa1b0c329807901d202d403c886105fa24dc4b840b590c20bf44bf818f108200d4172837b112631d2018c09100f203a4609809100f203a44e680b5037a0cfc21283550d82196402d80e50cc614d400280311aae24fc075c6a3162100c6172832f165e0dec22b846d113200c44c28bc916722552048c9d50122273408180eb023300044b540eb8002255c05ac33f016902460a189cd0122110408c4091939a04dc20f809112da107c048893d083e024419f83550d820ec4363868300e61d0c3a0831709ae25c40c7884101d6119c0ec81bb09e6079c229888481d7211c26b81f91082075423381d902ca06e40f3887f04e213c42d6888481230cfc1aa86c10cb206f4583809112920cfc1aa86c10cb206f402d8c89000e03945838051076203ac1fd86e5127e135c4ad807f069614a4009802905de2aec5bb4137939a0466212807310ed03ce013835f002502ce18c8b88807b0ccc0e3814702fe0402016c333038e2c840bc889711e203cc09b88dd0802100c47788f3023202cc529803d005a004a0bcc333038e2c840a6889682ef23b4446839d11dd059e17f82e314b2059442340cf819e21da0b1c02706060b0425d84d31919054600e801f04ee077a0a2c2ff004e14845578ae905f20bd418c86cf027b12c40638cfe825f2e24290808f164104b65848b0082532a6c1714125818e105a088c2fd091a0d2c44886b282070bf404840f580ee03a622283cb10ed037e1808a5c819332343878157171102e60de80b7968a32c2055c1bd195d027e22283cb0259026e05c814681070cc456881571271010e30089250106010c3018a7f1245020e30089271a7e2ae404140438c02010c041c1030b3102061a08cde80c31804223806080db00bc50e4061857a03a447e40458c0200ee01d833917be03cc05b403b807600bc0228c910392131c2d6829103da08ec119806117f205dc042816280c332442d68ab7027900ee01d8061039e020a030c03b034201140e78475024900ee0228061177a020419a81cf005e131c0f081e3154202dc03680f5022200ec157823c807703d4550811103c632640d685d5061e00ea040c04500c20cd40e7802f1572131c05b806d0102081c0be8145162102060e78c99061e0202036caa900d9020647d89130c16245a030c1cf008a32442d68ab5156e05c2022c0df008a0cd427181c90a1d01160408045150e052c5ef40458102011442d802f19ea131a022c02f010234fc02281cf0a1611f423d86550562026c0e7850b08fa115c04f80011476263c51b80611479027e221817c813708540378309107e026a040c1c9010102760bd84ea810300bc0408bb118dd0206040890513a9026e00080aa8103026c2854045808a0ce40e98cf0808b07240408bb9004e00bc0648d010a16))) (q (q (ReplayFast.packedGroup 6 0x117400e8961003f0f0407c807f180e14a4520888f085a08f200ec97300020d0402986e7076e0ee437986dd16ba007c00e84890a3221740eb818d0d2101460388065015a251400080510162044c4b5405198961afc16180b112e6258426c834700a225ba058c341011d02b60388065128a026e62586c10cb2005c1a080d719120342047c07b1a2501c60388944809307bc02440819922131c0988291178501c60408cc500e10206047896680e300bc038808f004207bc040804912d9023e010802f13a607bc00b802f068232b4087849480e334d44fb40658042251202fc0ad08820d3435586f700be0fbc04d405f86ba1be42f6834d0d7618f4159857b166e0612010c0211369013e1a6834913d9008602781c3009e3104010404f8042002c4b38545005e274c2a28017009e33ca028c34118961b04569801718d20da421e80fd18fe0f1c61685b91a5a06ec229402198ae0084005808113a500860058051002e017c03289f513ee33cc22b8a8709c60082032c05b002e24644f9405f80b6068402f405b868227da028cc5700b6002c028807113ee0194385806c80cb005c66f8059078e01944d0407180a2002c00b81b501f501461a0805b0016005c161807100a206ac6258cf308b611843608d1318d2196463289cb06da0f4c18b84db037e1af433c4071801602044b6405b801607740da8cdf12d90116172834b065e13a40a383bf0161002e02d89430016016c4db402d960e1964360865d0dd22cbc22b83128017016c022802d0015011602d800b008a00bc4b289c100e226f419f808e81630ef44c28b81170d01c600080cd13710116005805b000201144dc8965002a2c5c63d81bb00e20114047c01501ce31ea038c9c108fa2ed4619815c8017016c00589ba80b7016c4a3800b00b601c4609800112b901c6038800b00b6302c4a4407198ae016c005895900e22ef44a74071811e02cc058893b00a2254449f894b00e2250408e843702120ed439286e4811f03f454c8b2f12a2252c26c891d0d822b4c2da808e816703e4075405b98ae016c00580b315c201e2059c05b001602cc57089d881672b84059805917320f2c1a786c90cda26ac1998bfd01ca03dc4f88133133902ce1a48507173226ac1a480b313ee312c3618653017e00d40c5833302762e04693405b98ae016a066c32f1655032e2e985470051016e02d89c681930d0452240c799ee2742058c2e507760cbc1a480b0818b0bf4197834902e60b7a058c0b302dd016e005805b12ce272c4e984d918961b0432c8ad315422d2c072808f865e0dec59789e707f1016e05889d08067152c00186010065002e00589b480af11bc01fc4c708fa072419d816c8017002c4a2402989c60872005c9c703fe00a40718b99007e015c26c833306822ff407289a50866265c029800b020e023a02bcbff005100fe5cc83330682070c5fe80e517fe02c408089af133e10cc62583b30d920f7c02d866d06d211fc09989fd06921a840b74029868200a44b383cf109200fa014c0e312ce00541a0842f195a015c0dd80290bad02ce1bb86a081630714271847d098e17241028b7281531964600899e814f00bc4e840a3934200bc4cf409793da00bc4f5406d80da26ba047c4d907660d0464986e50d821afc16482c70d9a2dec1f08aa30b8216f42aa4085838a24ba014c0470ab600a40f3403f979e2d2a019c03f088e033a018c6010a7a000a007cc9104de003c0428197178900ae01c80e300562ee401c82ff0066152c2a6805d19fe031401884ad01462b441718319063a1a542f88a9a80630bfc0138aff05f209ac059402b8072038c019870f069600fc57f851d028a009c17f80c7009a2ba4015843f022e0e342d58afd171200c40ad405d896e130c57f831915a101161a089c2807326d44e38039008a2a4c4b34059867e26c2022c03900ba00cc0228ceb034e006403d80590cb21b040928001189627b202ec039005e000400c805d0e1e02a44f5405d805e017403dc1bd13a101764e8815906d2006463d833f084e321c6af89fa808b00fc2a58441066a138c0e485d302ba2f8423d846b02d62614371403999d2271c4e5803912cd00fe2a8802f0a9d00ce071803f006601141a48149007e00cc0178601098e32440e48ceb013a0a540b580b1024221ac482403f80660174047803f05fe180403d80971902280a04bc2ff014d023e047803f80ba2e4c4da805d007e0cbc04b80c901c5025e04b85b900ba00fc01986010cfa1574172832f01c60bfc2c38ad11712034c2368373120a2ce42af85af18ba0d242fe851b046e126417c40c98b0e2b445c48b6f02ad025e02e803f17f600cc02e803f16b2046421a83550d822b4c0de85a509f900fe02e80330c02025c01f85bf019201e417f8601196628ca064c5bf0c02025c00080c913c9029e53d80a681930bfc2df8a33086a1634486891302a6029e01d8cfe812f0c0c03d403f806618042ed8885006618042ed805d007e0bfc48a403f800218042ed8435124a00fc22183c7023d01ee0d384771ad1017667489d100ba271a034c9750e1e046202ec03300ba039c4b3405d9ad6259a01fc8d5029a2492019cce90066017403d803f12ee00bc03483490292278c5048ce513f101ee019805d005e01ec0538331012d029e02e80a700f7259c064803300ba00bc1e383490196) (ReplayFast.packedGroup 6 0xff4433886509520eb42f3859f08b202ec38d40298012038c00180070056002c5fd8965134626ec07380b680170d2c57f8493004e0bfc574833314a231f402080f302ea2a6c1c88092800f315c001c001139200245fd80e3000e00dc0188003007e001e5dc80088007000c00480371272020c005807500520da45ef80e5027d000e01480370866002c0038075006a01840014029806e00b4005c009001600a40198037006300c44fa40338012002c019802985fe0cc4367847908d2020c49c802701c22f340e280f3007a157c17c8a9b009a080c10c80850b5a00a2019c033007f00dc01889ae8067010c004800b00b200fc01b802705fe2b6c0dd803317d9010e004803f12cd002e005803780120bfc0138a5f005500c601b8059006213bc021807d06aa1b043668ad3000e01d44dd84ef006a000c00482ff18fa0da40228423144d001e0038008808b13bc00482ff14a200d422b89a90005010e004803f05fe009c5f681c10067067c0138032807f0bfc0358a5102ae31f201ecbd914ed00de016800b8382002417f80270016067c5f6803382aa05aa018c4ef001207bc018803303de00dc018805909de002417f8a51006a115c00186010132111c1aa86c115a613dc2dc8b13008500de01881ef09de002401b803380ea001e0038032806f00c402c81ef09de002417f8a5118fa115c1b48035000602644fb84310b7e19440dd86c115d61b341f1403580120bfc63e8a51004e152c02e84ad009a2a6c17c403183de00b6004800b00ea002417f8349004e2e9c5bf801781160b8a00ac42f086e25f2005c2ff004e0d2417a838915fe0ccc5288c7d08a2161409d855e8013251400b800b0062013c0de80151602196c32c86530d8200240c781fb14e62cc4625803504920542004c017001201144ee4009802e002c01884ef001200fc01b81190013002400b800b0062013c0de8ae3025a0cfc217802d13e100261a48049026a00dc00b800b03de01cc01e818f0062013c0de8b0103f62b8c096865b053e0c4420f8653006a02f4028815f02c2041408a80e5001210bc4ce4051886e10bc4d5404f806e259a024c349006e005c00581ef00e600f40c78045006213bc2a588611082013c1dd82e518ba133c26b8883009206f400a81fb025a32b452b829f0c2a107c6a88a08809300dc00b800b03de01cc01884ef008a152c01e8861031e210402782e5099e220c0da804906a610f436188770ca60eac01a404f806e259c0188017001606f40294049806e005c005893712c500f600b800b0062013c01e8048809f0124018801700162c0432c86c1008a0d6421789f2809300dc0228970807b06f4016403781c600dc024834b002e002c0f7803c80932ccc00b804900a2276400b800b008a00c426c81ef09de152c6918077061e1f6c3ee8d4b13fe33bc0274051802e2782024ccf90091013e00b89da808b013c0228966809f038c60780368093005c5ab800a808b01540228017001600c4277803e808b00c400b800b0092014402282fd1602196436081bd009e044458182de80a3005c00580310092011417e8b010cb21b0402886b307122c0c0ba84730d9d014669b80c513ed013e5718359067e10bc58b8a3e8093005c4b48017001600c40248b010cb21b0458f89a6809300c400b800b037a012457c8ae2809302ac58086590d8206f4571835916062784381841f0b7234dc58589d913c60eec29e805f07e1011601880170156002a01fcb5900a100c6000803113d600fc5db8031034500fe00b80b5006300fc018894e807f00bc0188017001607bc02b8017128d00c600b800b03de00c45b1804f0062005c024800a806300fc4b9805b00ca011401f8017001600c44fe833f00a100c600b800b007e00c450189f5031e217469b89af0d820f1c0544065802e002c01f806501920142032c0c7002e002c01f807b00a5016e027803f805e00c400b800b03de00fc01b4053960e19643608ae306b210bc02d404f802e277a018c0a70062005c58b89c6806300c40278017001603244b98051802a01ec63d404f88de00de00b89c6806300c401b8341140d00de0188017001625cc03d801515be32b42178a428063005c018834102462782018c017006211bc4ec8969187a269a018c3c7002e048c1a986c10cb226040488b4a804310bc00dc18706b1005e4a28051004207bc00b807700362a044d28b1f0d8219645808966803b10dc0de80368037006c038802103de005c0368077003a027c21b807b006d007669a89f4802f006c0108071003a01440278b9b002e014c4b381ef002e2c042b384270cb20cfc4fd86c10062030a029c0590ace2ccc4ba404f80a2007401080010036013c032819100420074028801700a6259a032c43d07760004027801700a625d419b80ff18b6019c09583f706d206ec26b85b909f6323a029c567037a321c0ac85b91ac1014669a89ca803b01c44e8401b928a007401081ef00e2014403b80651502312c36186530d821ab403f8341092a005c22b805313562d7400d8b97038e0502029c2c300a5019662586c11a662a044fa405198961b040288b9b00ca312c36186530d821ab403fc19519b9019616189cb00a7352c4cb40519a662e6c4fa401d928a01441a080710586005c0108c4b000212543638c690da60da42b8809b011e25ac4b989631a7a)) (q (ReplayFast.packedGroup 5 0x1c00284ef000233dc04b40098006002400d80388017001c002802f001202544ba40078682001c016800f0032003400586b71395003e0058007002a00b40f78341086e0d5436086ad0012001401784c7039202740b6845705aa04341b7896c8017001c01681ef18961b043568009000a00bc2718c91098e072404e817b02ba07b422b802505aa004c0058369001e3144046830a802b001c006c1ef0041002e0408004800f26d4003800b086e00b464986c10d5a003438589ca801b00140048063039e25b41b78b6905a9002e004800500c6000c08d8005039e00240cf8c91098e002c290816b03c20a4404680890019001e01180071349004667580088017000c1828005066a073c004819f098e2df406581e303c229d4025820b002100164e8800b002e001400e802c80170014016801500120154013802901be002c03a4029800207744dc4027800a005c0168019000632a406e4017800a00b44d28015800600240d48038800f006c004400580120014003803101c5001e00280090056005c0028007002a009c093800900d20b0c26c8315123a25b435f8d0f02162582013c005000e0024000800b131500564d2800900de00cc002c007005a259c4e68015139e1c343608b3300021ab460480050cc600244e48027008e272c27680d5132d00564b380150041006e0cf806f000619240044007803600b400480070052038c1a4869507061c4405e8433006a2bb2015c02b00ea00ce06f8118805300a400d8009006601e4018c1a70181001e00380218062002200dc007005a00a401080370036273a01bc029139500ce014896c804300cc004802b004226b2019c009005626aa011c0090056268a00dc4330035001e0038015801201ac00a8c17039a113c0cf8b67098208941108023010e1bb2016c003138d00560508008800f005c0168029000e00cc00a800902320d2438786950e2206d41c180bd16b500d636186cb06de0eb2019c0010012002c4c4402d800200240168b2512d500b60048357004e000c51640299666259a00bc0031301002e0cf81c1014a05aa003c00905a6000e014802d0012009c17f800300160154003802b005e01d45f6807b002d00a60018007005200bc4e0402d800600bc000802913d5002e00080290012000c017851512e6002c04b40298012038c5fd8029005a00cc05c89ca802f002401382ff14b2210c0b2801680670024003803180562692016c009000e00ac00180e30016258c03a8bfb12da10cc3878971004e0bfc52c8ae917da02bc0cb8273031602f41a58aff09060e0c28a83590076217c43086c70d86218c2258445081218bc32586cb0b1a) (q (ReplayFast.packedGroup 1 0x44fb800901da01b2000c005000e002c277800900da001c00284ef0002025c017800313c210dc006805915ca0d441b486c1003e196460d80a2801b) (ReplayFast.packedGroup 0 0x50022002c0038005005e13bc00189e10032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18515 : (runProg 6 (evenMask 217) (s18515,get4 s18515 0) p18515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h30 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6125 u7 7) u30 30) u71 71) u94 94)
  have u89 := (R (R (R (R Z6126 u7 7) u30 30) u71 71) u94 94)
  have u59 := (R (R (R (R Z6127 u7 7) u30 30) u71 71) u94 94)
  have u123 := (R (R (R (R Z6128 u7 7) u30 30) u71 71) u94 94)
  have u40 := (R (R (R (R (R Z7120 u7 7) u30 30) u71 71) u94 94) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4657 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1232,(R (R Z7166 u7 7) u71 71),Z1232,Z1232⟩,Z2389,Z3264⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4894 u8 8) u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u27 Z1566 27),Z2588,Z3546⟩,⟨⟨(R u74 Z715 74),Z5736,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1854,Z2791,Z3860⟩,⟨⟨(R u91 Z971 91),(R (R Z6982 u30 30) u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2164 u108 108),(R u121 Z2978 121),Z4280⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4728,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1250,Z7478,Z1250,Z1250⟩,(R u40 Z2437 40),Z3297⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5069 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,Z1626,Z2649,Z3596⟩,⟨⟨(R Z774 u71 71),(R Z5832 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u101 Z1894 101),Z2840,(R Z3976 u8 8)⟩,⟨⟨(R u82 Z1028 82),(R (R Z7066 u7 7) u71 71),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u44 Z2230 44),(R u57 Z3110 57),Z4412⟩⟩,⟨⟨⟨Z185,(R (R Z4795 u8 8) u56 56),Z185,Z185⟩,⟨(R u27 Z1396 27),Z7836,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2477,Z3313⟩,⟨⟨(R u74 Z592 74),Z5165,(R u74 Z592 74),(R u74 Z592 74)⟩,(R Z1658 u94 94),Z2685,Z3690⟩,⟨⟨Z811,(R (R Z6733 u7 7) u71 71),Z811,Z811⟩,(R u40 (R u37 Z1961 37) 40),Z2894,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R (R Z7115 u7 7) u71 71),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R u101 Z2311 101),Z3175,Z4524⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u91 Z1429 91),Z2555,Z3441⟩,⟨⟨(R Z669 u69 69),Z5354,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1761 u66 66),(R u101 Z2734 101),Z3792⟩,⟨⟨Z829,(R (R Z6885 u7 7) u71 71),Z829,Z829⟩,(R u121 Z2102 121),Z2946,Z4148⟩,⟨⟨(R u85 Z1175 85),(R (R Z7135 u7 7) u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2353 u38 38),Z3211,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,(R (R Z7172 u7 7) u71 71),Z1236,Z1236⟩,Z2414,Z3270⟩,⟨⟨(R u74 Z488 74),(R Z4901 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u91 Z1580 91),(R Z2618 u59 59),Z3566⟩,⟨⟨Z728,(R Z5749 u56 56),Z728,Z728⟩,(R Z1867 u104 104),Z2800,Z3866⟩,⟨⟨(R Z985 u81 81),Z7003,(R Z985 u81 81),(R Z985 u81 81)⟩,Z2207,(R u121 Z2982 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R Z7688 u30 30) u94 94),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,(R u40 Z2443 40),Z3301⟩,⟨⟨(R u27 Z522 27),Z5083,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1640,(R (R Z2670 u36 36) u56 56),Z3619⟩,⟨⟨Z778,Z5850,Z778,Z778⟩,(R u101 Z1899 101),Z2852,(R Z3988 u8 8)⟩,⟨⟨Z1033,(R (R Z7073 u7 7) u71 71),Z1033,Z1033⟩,(R u44 Z2239 44),(R u121 Z3136 121),Z4444⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4816 u8 8) u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u27 Z1400 27),(R (R Z2486 u104 104) u108 108),Z3322⟩,⟨⟨(R u74 Z603 74),Z5178,(R u74 Z603 74),(R u74 Z603 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2690,Z3696⟩,⟨⟨Z816,(R (R Z6742 u7 7) u71 71),Z816,Z816⟩,(R u101 Z1995 101),Z2903,(R Z4044 u8 8)⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R (R (R (R Z7119 u7 7) u30 30) u71 71) u94 94),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R u101 Z2320 101),Z3186,(R Z4540 u56 56)⟩⟩,⟨⟨⟨Z390,(R Z4869 u8 8),Z390,Z390⟩,(R (R Z1470 u25 25) u30 30),Z2573,Z3460⟩,⟨⟨Z675,(R Z5408 u56 56),Z675,Z675⟩,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨⟨(R u82 Z927 82),(R (R Z6891 u7 7) u71 71),(R u82 Z927 82),(R u82 Z927 82)⟩,Z2117,(R u57 Z2950 57),Z4164⟩,⟨⟨(R u85 Z1187 85),(R (R Z7141 u7 7) u71 71),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2367,Z3239,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1242,(R (R Z7347 u30 30) u94 94),Z1242,Z1242⟩,Z2427,Z3277⟩,⟨⟨(R u74 Z495 74),Z5022,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u91 Z1590 91),Z2630,Z3574⟩,⟨⟨Z751,(R (R Z5779 u36 36) u56 56),Z751,Z751⟩,(R u37 Z1879 37),Z2804,Z3875⟩,⟨⟨(R Z1011 u18 18),Z7025,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R (R Z2219 u108 108) u123 123),Z3089,Z4340⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4766 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z7703 u30 30) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u40 Z2449 40),Z3305⟩,⟨⟨(R u91 Z550 91),(R Z5105 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1650,Z2677,Z3637⟩,⟨⟨Z796,(R Z5857 u56 56),Z796,Z796⟩,(R u101 Z1937 101),Z2856,(R Z4004 u8 8)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7080 u7 7) u71 71),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u37 Z2278 37),(R u121 Z3143 121),Z4464⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4842 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1404 27),(R u121 Z2516 121),Z3352⟩,⟨⟨Z618,Z5184,Z618,Z618⟩,(R u101 (R u65 Z1704 65) 101),Z2695,Z3750⟩,⟨⟨Z820,(R (R Z6746 u7 7) u71 71),Z820,Z820⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R Z2911 u104 104),(R Z4084 u36 36)⟩,⟨⟨Z1137,(R (R (R (R Z7125 u7 7) u30 30) u71 71) u94 94),Z1137,Z1137⟩,Z2335,Z3196,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z4876 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,(R (R Z1496 u89 89) u94 94),(R u82 Z2580 82),Z3509⟩,⟨⟨(R u74 Z698 74),(R Z5490 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,Z1811,Z2758,Z3833⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R (R Z6897 u7 7) u71 71),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,(R u44 Z2129 44),(R u57 Z2954 57),Z4212⟩,⟨⟨Z1202,(R (R Z7158 u7 7) u71 71),Z1202,Z1202⟩,Z2376,Z3247,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4712 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1246,(R (R Z7438 u30 30) u94 94),Z1246,Z1246⟩,Z2432,Z3292⟩,⟨⟨(R u74 Z504 74),Z5039,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u91 Z1597 91),(R Z2642 u123 123),Z3591⟩,⟨⟨Z760,Z5789,Z760,Z760⟩,(R u101 Z1889 101),(R Z2829 u56 56),Z3882⟩,⟨⟨(R u82 Z1019 82),(R (R Z7058 u7 7) u71 71),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u44 Z2224 44),(R (R Z3102 u108 108) u123 123),(R Z4384 u36 36)⟩⟩,⟨⟨⟨Z172,(R (R Z4780 u8 8) u56 56),Z172,Z172⟩,⟨(R u91 Z1388 91),Z7765,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u40 Z2455 40),Z3309⟩,⟨⟨(R u91 Z558 91),(R Z5151 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1654 u94 94),Z2681,Z3645⟩,⟨⟨Z807,(R Z5871 u56 56),Z807,Z807⟩,(R u101 Z1941 101),Z2887,(R Z4020 u8 8)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z7109 u7 7) u71 71),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,(R u37 Z2296 37),Z3158,(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4855 u8 8) u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1425 91),Z2542,Z3373⟩,⟨⟨Z643,Z5190,Z643,Z643⟩,(R (R Z1735 u36 36) u38 38),(R u37 Z2703 37),Z3780⟩,⟨⟨Z825,(R (R Z6833 u30 30) u94 94),Z825,Z825⟩,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R u121 Z2933 121),Z4100⟩,⟨⟨(R (R Z1169 u7 7) u21 21),(R (R Z7131 u7 7) u71 71),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z2345,(R Z3207 u94 94),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R Z405 u104 104),(R Z4886 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u27 Z1559 27),Z2584,Z3530⟩,⟨⟨(R u74 Z704 74),Z5677,(R u74 Z704 74),(R u74 Z704 74)⟩,Z1815,(R (R Z2776 u38 38) u56 56),Z3841⟩,⟨⟨(R u27 Z945 27),(R (R Z6921 u30 30) u94 94),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2160,(R u121 Z2974 121),Z4244⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z7162 u7 7) u71 71),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2380,(R Z3259 u123 123),Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4659 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1233,(R (R Z7167 u7 7) u71 71),Z1233,Z1233⟩,Z2392,Z3265⟩,⟨⟨(R u65 Z443 65),(R (R Z4898 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1570 27),Z2594,Z3550⟩,⟨⟨(R Z721 u94 94),Z5737,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1860,Z2792,Z3861⟩,⟨⟨(R u91 Z979 91),(R (R Z6983 u30 30) u94 94),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2170,(R u121 Z2979 121),Z4288⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1252,Z7482,Z1252,Z1252⟩,Z2438,Z3298⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5072,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R Z1628 u30 30),Z2651,Z3613⟩,⟨⟨(R Z775 u71 71),(R Z5847 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u101 Z1895 101),Z2841,(R Z3980 u8 8)⟩,⟨⟨(R u82 Z1029 82),(R (R Z7070 u7 7) u71 71),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u44 Z2233 44),(R u57 Z3112 57),Z4416⟩⟩,⟨⟨⟨Z186,(R (R Z4803 u8 8) u36 36),Z186,Z186⟩,⟨(R u27 Z1397 27),Z7840,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2482 u104 104) u108 108),Z3314⟩,⟨⟨(R u74 Z593 74),Z5171,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2686,Z3691⟩,⟨⟨Z812,(R (R Z6736 u7 7) u71 71),Z812,Z812⟩,(R u37 Z1969 37),Z2896,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u85 Z1124 85),(R (R Z7116 u7 7) u71 71),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u101 Z2313 101),Z3179,Z4528⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4865 u8 8) u36 36),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u91 Z1430 91),(R Z2563 u18 18),Z3443⟩,⟨⟨(R Z670 u69 69),(R (R Z5378 u36 36) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1762 u66 66),(R u101 (R u85 Z2736 85) 101),Z3799⟩,⟨⟨(R u82 Z920 82),(R (R Z6886 u7 7) u71 71),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u121 Z2106 121),(R u57 Z2947 57),(R Z4152 u36 36)⟩,⟨⟨(R u85 Z1176 85),(R (R Z7136 u7 7) u71 71),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2355 u38 38),(R Z3233 u59 59),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1237,(R (R Z7296 u30 30) u94 94),Z1237,Z1237⟩,Z2415,Z3271⟩,⟨⟨(R u74 Z489 74),(R Z4902 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,(R u91 Z1584 91),Z2621,Z3568⟩,⟨⟨Z737,(R (R Z5764 u36 36) u56 56),Z737,Z737⟩,(R Z1868 u108 108),Z2801,Z3868⟩,⟨⟨Z989,Z7004,Z989,Z989⟩,Z2211,Z3052,Z4308⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4762 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z7691 u30 30) u94 94),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u40 Z2444 40),Z3302⟩,⟨⟨(R u27 Z531 27),(R Z5084 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1641,(R (R Z2673 u36 36) u56 56),Z3620⟩,⟨⟨Z780,Z5851,Z780,Z780⟩,(R u101 Z1901 101),Z2853,(R Z3992 u8 8)⟩,⟨⟨Z1034,(R (R Z7076 u7 7) u71 71),Z1034,Z1034⟩,(R u44 Z2242 44),(R u121 Z3137 121),Z4448⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4822 u8 8) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u27 Z1401 27),(R (R Z2487 u104 104) u108 108),Z3326⟩,⟨⟨(R u74 Z605 74),Z5180,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2691,Z3727⟩,⟨⟨Z817,(R (R Z6743 u7 7) u71 71),Z817,Z817⟩,(R u101 Z1996 101),(R Z2908 u104 104),(R Z4048 u8 8)⟩,⟨⟨(R u85 Z1131 85),(R (R (R (R Z7122 u7 7) u30 30) u71 71) u94 94),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u101 Z2322 101),Z3187,Z4544⟩⟩,⟨⟨⟨Z391,(R (R Z4872 u8 8) u56 56),Z391,Z391⟩,(R (R Z1473 u21 21) u25 25),(R u82 Z2574 82),Z3465⟩,⟨⟨Z680,(R Z5412 u56 56),Z680,Z680⟩,(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z6892 u7 7) u71 71),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,(R u44 Z2118 44),(R u57 Z2951 57),(R Z4176 u56 56)⟩,⟨⟨(R u85 Z1189 85),(R (R Z7142 u7 7) u71 71),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2368,Z3240,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R Z4696 u56 56),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1243,(R (R Z7349 u30 30) u94 94),Z1243,Z1243⟩,Z2429,Z3280⟩,⟨⟨(R u74 Z497 74),Z5026,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u91 Z1591 91),Z2632,Z3575⟩,⟨⟨Z753,(R (R Z5783 u36 36) u56 56),Z753,Z753⟩,(R u37 Z1880 37),Z2805,Z3879⟩,⟨⟨(R Z1013 u18 18),Z7029,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R (R Z2220 u108 108) u123 123),(R (R Z3099 u108 108) u123 123),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4775 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R Z7719 u30 30) u94 94),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u40 Z2450 40),Z3306⟩,⟨⟨(R u91 Z554 91),(R Z5111 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1651,Z2678,Z3641⟩,⟨⟨(R Z799 u8 8),(R Z5863 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1938 101),Z2857,(R Z4008 u8 8)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z7081 u7 7) u71 71),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,(R u37 Z2285 37),(R u121 Z3144 121),Z4472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4845 u8 8) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1421 91),(R u121 Z2519 121),Z3353⟩,⟨⟨Z621,(R Z5187 u56 56),Z621,Z621⟩,Z1712,Z2698,Z3756⟩,⟨⟨Z821,(R (R Z6747 u7 7) u71 71),Z821,Z821⟩,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R u57 Z2923 57),Z4088⟩,⟨⟨(R u82 Z1140 82),(R (R (R (R Z7126 u7 7) u30 30) u71 71) u94 94),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2336,Z3198,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z4879 u8 8) u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,Z1553,Z2581,Z3510⟩,⟨⟨Z699,(R Z5505 u56 56),Z699,Z699⟩,Z1812,Z2762,Z3835⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z6898 u7 7) u71 71),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,Z2148,(R u57 Z2955 57),(R Z4216 u36 36)⟩,⟨⟨Z1203,(R (R Z7159 u7 7) u71 71),Z1203,Z1203⟩,Z2377,Z3252,Z4628⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4716 u56 56),Z88,Z88⟩,⟨Z1247,(R (R Z7440 u30 30) u94 94),Z1247,Z1247⟩,Z2433,Z3293⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5065,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,(R u91 Z1598 91),(R Z2644 u123 123),Z3593⟩,⟨⟨(R Z771 u71 71),Z5793,(R Z771 u71 71),(R Z771 u71 71)⟩,(R u101 Z1890 101),Z2834,Z3883⟩,⟨⟨Z1025,(R (R Z7059 u7 7) u71 71),Z1025,Z1025⟩,(R u44 Z2226 44),(R (R Z3103 u108 108) u123 123),Z4396⟩⟩,⟨⟨⟨Z175,(R Z4781 u8 8),Z175,Z175⟩,⟨(R u91 Z1390 91),Z7786,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2464,Z3310⟩,⟨⟨Z560,(R Z5152 u36 36),Z560,Z560⟩,(R Z1655 u94 94),Z2682,Z3661⟩,⟨⟨Z808,(R (R Z6713 u7 7) u71 71),Z808,Z808⟩,(R Z1957 u104 104),Z2889,(R Z4024 u8 8)⟩,⟨⟨Z1095,(R (R Z7112 u7 7) u71 71),Z1095,Z1095⟩,(R u101 Z2304 101),Z3160,Z4504⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4859 u8 8) u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1426 91),Z2544,Z3375⟩,⟨⟨Z644,Z5199,Z644,Z644⟩,Z1750,(R u37 Z2714 37),Z3784⟩,⟨⟨Z826,(R (R Z6837 u30 30) u94 94),Z826,Z826⟩,(R u57 Z2067 57),(R u121 Z2939 121),(R Z4108 u56 56)⟩,⟨⟨(R Z1170 u21 21),(R (R Z7132 u7 7) u71 71),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2348,(R Z3208 u94 94),(R (R Z4573 u36 36) u56 56)⟩⟩,⟨⟨⟨Z406,(R Z4887 u8 8),Z406,Z406⟩,(R u27 Z1560 27),(R u82 Z2585 82),Z3538⟩,⟨⟨(R u74 Z708 74),(R (R Z5713 u36 36) u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1817,(R (R Z2777 u38 38) u56 56),Z3854⟩,⟨⟨(R u27 Z954 27),(R (R Z6935 u30 30) u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u74 Z2161 74),(R u121 Z2975 121),Z4252⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z7163 u7 7) u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2381,(R Z3260 u123 123),Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4660 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1234,(R (R Z7168 u7 7) u71 71),Z1234,Z1234⟩,Z2401,Z3267⟩,⟨⟨(R u65 Z450 65),(R (R Z4899 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1571 27),Z2600,Z3563⟩,⟨⟨Z724,(R Z5747 u56 56),Z724,Z724⟩,(R (R Z1865 u104 104) u108 108),Z2796,Z3862⟩,⟨⟨(R u91 Z980 91),(R (R Z6986 u30 30) u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2172 44),(R u121 Z2980 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4752 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1253,Z7673,Z1253,Z1253⟩,(R u44 (R u40 Z2440 40) 44),Z3299⟩,⟨⟨Z512,(R Z5078 u36 36),Z512,Z512⟩,(R Z1629 u30 30),Z2656,Z3615⟩,⟨⟨(R Z776 u71 71),(R Z5848 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u101 Z1896 101),Z2847,(R Z3983 u8 8)⟩,⟨⟨(R u82 Z1030 82),(R (R (R (R Z7071 u7 7) u30 30) u71 71) u94 94),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R u44 Z2235 44),(R u57 Z3118 57),Z4428⟩⟩,⟨⟨⟨Z187,(R Z4806 u8 8),Z187,Z187⟩,⟨(R u27 Z1398 27),Z7846,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2483 u104 104) u108 108),Z3315⟩,⟨⟨Z596,Z5175,Z596,Z596⟩,(R u37 (R u1 Z1672 1) 37),Z2687,Z3692⟩,⟨⟨Z813,(R (R (R (R Z6737 u7 7) u30 30) u71 71) u94 94),Z813,Z813⟩,(R u37 Z1970 37),Z2898,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u85 Z1125 85),(R (R Z7117 u7 7) u71 71),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u101 Z2316 101),(R Z3180 u30 30),Z4532⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4866 u8 8) u36 36),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1447,Z2570,Z3456⟩,⟨⟨Z671,(R Z5399 u56 56),Z671,Z671⟩,(R Z1763 u66 66),(R u101 Z2738 101),Z3811⟩,⟨⟨(R u82 Z922 82),(R (R Z6889 u7 7) u71 71),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u121 Z2109 121),(R u57 Z2948 57),Z4156⟩,⟨⟨(R u85 Z1178 85),(R (R Z7139 u7 7) u71 71),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2361,(R Z3234 u59 59),(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4680 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,(R (R Z7343 u30 30) u94 94),Z1238,Z1238⟩,Z2418,Z3274⟩,⟨⟨(R u74 Z491 74),(R Z4962 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u91 Z1585 91),Z2626,Z3570⟩,⟨⟨Z747,(R (R Z5770 u36 36) u56 56),Z747,Z747⟩,(R (R Z1869 u104 104) u108 108),Z2802,Z3873⟩,⟨⟨Z1006,Z7005,Z1006,Z1006⟩,Z2214,(R u44 Z3069 44),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4764 u8 8) u56 56),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z7693 u30 30) u94 94),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2445,Z3303⟩,⟨⟨(R u91 Z544 91),Z5085,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1642,Z2674,Z3633⟩,⟨⟨Z789,Z5852,Z789,Z789⟩,(R u101 (R Z1904 u69 69) 101),Z2854,(R Z3996 u8 8)⟩,⟨⟨Z1035,(R (R Z7078 u7 7) u71 71),Z1035,Z1035⟩,(R u44 (R Z2245 u36 36) 44),(R u121 Z3138 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4834 u8 8) u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u27 Z1402 27),(R u57 Z2490 57),Z3339⟩,⟨⟨Z608,Z5182,Z608,Z608⟩,(R u101 (R u65 Z1698 65) 101),Z2692,Z3743⟩,⟨⟨Z818,(R (R Z6744 u7 7) u71 71),Z818,Z818⟩,(R u101 Z1998 101),(R Z2909 u104 104),Z4064⟩,⟨⟨(R u82 Z1133 82),(R (R (R (R Z7123 u7 7) u30 30) u71 71) u94 94),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2325,Z3192,Z4548⟩⟩,⟨⟨⟨Z393,(R Z4874 u8 8),Z393,Z393⟩,(R u85 Z1487 85),(R u82 Z2577 82),Z3475⟩,⟨⟨Z686,(R Z5477 u56 56),Z686,Z686⟩,Z1800,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R (R Z6895 u7 7) u71 71),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,Z2122,(R u57 Z2952 57),Z4180⟩,⟨⟨(R Z1199 u71 71),(R (R Z7143 u7 7) u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2371,Z3245,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4700,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1244,Z7428,Z1244,Z1244⟩,Z2430,Z3283⟩,⟨⟨(R u74 Z498 74),Z5029,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u91 Z1592 91),Z2639,Z3577⟩,⟨⟨Z754,(R (R Z5784 u36 36) u56 56),Z754,Z754⟩,(R u37 Z1885 37),Z2806,Z3880⟩,⟨⟨(R u82 Z1016 82),Z7033,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R Z2221 u108 108) u123 123),(R Z3100 u123 123),Z4360⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4776 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),Z7737,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3307⟩,⟨⟨(R u91 Z555 91),Z5132,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1652,Z2679,Z3642⟩,⟨⟨(R Z801 u8 8),(R Z5869 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1939 101),Z2858,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R (R (R Z7107 u7 7) u30 30) u71 71) u94 94),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z2291 37),(R u121 Z3150 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨Z247,(R Z4846 u8 8),Z247,Z247⟩,(R u91 Z1423 91),(R Z2537 u81 81),Z3359⟩,⟨⟨Z640,(R Z5188 u56 56),Z640,Z640⟩,(R (R Z1733 u36 36) u38 38),Z2699,Z3763⟩,⟨⟨Z822,Z6791,Z822,Z822⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4092⟩,⟨⟨Z1148,(R (R (R (R Z7127 u7 7) u30 30) u71 71) u94 94),Z1148,Z1148⟩,Z2341,Z3201,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R Z4882 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,(R u27 Z1554 27),(R u82 Z2582 82),Z3512⟩,⟨⟨Z701,Z5529,Z701,Z701⟩,Z1813,Z2771,Z3837⟩,⟨⟨Z936,(R (R Z6899 u7 7) u71 71),Z936,Z936⟩,(R u74 Z2150 74),(R u57 Z2956 57),Z4228⟩,⟨⟨Z1206,(R (R Z7160 u7 7) u71 71),Z1206,Z1206⟩,Z2378,Z3257,(R Z4636 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4720 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1248,(R (R Z7442 u30 30) u94 94),Z1248,Z1248⟩,Z2434,Z3294⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5066,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,Z1603,(R Z2646 u123 123),Z3594⟩,⟨⟨(R Z772 u71 71),Z5799,(R Z772 u71 71),(R Z772 u71 71)⟩,(R u101 Z1891 101),Z2837,Z3884⟩,⟨⟨(R u82 Z1026 82),(R (R Z7062 u7 7) u71 71),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u44 Z2227 44),Z3105,Z4400⟩⟩,⟨⟨⟨Z176,(R Z4783 u8 8),Z176,Z176⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7790,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2465,Z3311⟩,⟨⟨Z565,(R Z5154 u36 36),Z565,Z565⟩,(R Z1656 u94 94),Z2683,Z3663⟩,⟨⟨Z809,(R (R Z6720 u30 30) u94 94),Z809,Z809⟩,(R u40 (R u37 Z1959 37) 40),Z2890,(R Z4028 u8 8)⟩,⟨⟨Z1111,(R (R Z7113 u7 7) u71 71),Z1111,Z1111⟩,(R u101 Z2307 101),Z3166,(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z287,(R (R Z4860 u8 8) u36 36),Z287,Z287⟩,(R u91 Z1427 91),Z2547,Z3378⟩,⟨⟨(R Z665 u69 69),(R Z5218 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1752,(R u101 Z2729 101),Z3786⟩,⟨⟨Z827,Z6850,Z827,Z827⟩,(R u121 Z2093 121),(R u121 Z2940 121),Z4112⟩,⟨⟨(R Z1173 u7 7),(R (R Z7133 u7 7) u71 71),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R Z2350 u38 38),(R Z3209 u94 94),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4888 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u27 Z1564 27),(R u82 Z2586 82),Z3539⟩,⟨⟨(R u74 Z710 74),(R Z5734 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1847,(R (R Z2779 u38 38) u56 56),Z3858⟩,⟨⟨(R u91 Z967 91),Z6940,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u74 Z2162 74),(R u121 Z2976 121),Z4272⟩,⟨⟨Z1229,(R (R Z7164 u7 7) u71 71),Z1229,Z1229⟩,Z2382,(R Z3262 u123 123),Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4664,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,(R (R Z7170 u7 7) u71 71),Z1235,Z1235⟩,Z2406,Z3268⟩,⟨⟨(R u74 Z486 74),(R (R Z4900 u8 8) u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u27 Z1572 27),(R Z2616 u59 59),Z3564⟩,⟨⟨Z727,(R Z5748 u56 56),Z727,Z727⟩,(R (R Z1866 u104 104) u108 108),Z2797,Z3864⟩,⟨⟨(R u91 Z982 91),(R (R Z6988 u30 30) u94 94),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 Z2175 44),(R u121 Z2981 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4759 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u30 30),Z7680,(R (R (R Z1330 u10 10) u25 25) u30 30),(R (R (R Z1330 u10 10) u25 25) u30 30)⟩,(R u44 Z2442 44),Z3300⟩,⟨⟨(R u27 Z518 27),Z5082,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1631,Z2662,Z3616⟩,⟨⟨Z777,(R Z5849 u56 56),Z777,Z777⟩,(R u101 Z1898 101),Z2850,(R Z3984 u8 8)⟩,⟨⟨(R u82 Z1031 82),(R (R Z7072 u7 7) u71 71),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u44 Z2236 44),(R u121 Z3132 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4809 u8 8) u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u27 Z1399 27),(R Z2485 u104 104),Z3316⟩,⟨⟨(R u74 Z602 74),Z5177,(R u74 Z602 74),(R u74 Z602 74)⟩,(R u37 (R u1 Z1677 1) 37),Z2688,Z3694⟩,⟨⟨Z815,(R (R Z6738 u7 7) u71 71),Z815,Z815⟩,(R u37 Z1972 37),Z2900,(R Z4040 u8 8)⟩,⟨⟨(R u85 (R u82 Z1127 82) 85),(R (R (R (R Z7118 u7 7) u30 30) u71 71) u94 94),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R u101 Z2317 101),(R Z3181 u30 30),Z4536⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4867 u8 8) u36 36),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),(R u82 Z2571 82),Z3458⟩,⟨⟨Z673,(R Z5404 u56 56),Z673,Z673⟩,Z1765,(R u101 Z2740 101),Z3813⟩,⟨⟨(R u82 Z924 82),(R (R (R (R Z6890 u7 7) u30 30) u71 71) u94 94),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2112,(R u57 Z2949 57),Z4160⟩,⟨⟨Z1183,(R (R Z7140 u7 7) u71 71),Z1183,Z1183⟩,Z2365,(R Z3236 u59 59),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1241,(R (R Z7344 u30 30) u94 94),Z1241,Z1241⟩,Z2420,Z3276⟩,⟨⟨(R u74 Z492 74),Z5021,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u91 Z1586 91),Z2627,Z3572⟩,⟨⟨(R Z749 u7 7),(R (R Z5775 u36 36) u56 56),(R Z749 u7 7),(R Z749 u7 7)⟩,(R (R Z1870 u104 104) u108 108),Z2803,Z3874⟩,⟨⟨Z1008,Z7008,Z1008,Z1008⟩,(R (R Z2217 u108 108) u123 123),(R Z3074 u59 59),Z4336⟩⟩,⟨⟨⟨Z141,(R Z4765 u8 8),Z141,Z141⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7699 u30 30) u94 94),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u44 (R u40 Z2446 40) 44),Z3304⟩,⟨⟨(R u91 Z548 91),(R Z5092 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1649,Z2675,Z3635⟩,⟨⟨Z793,(R Z5853 u56 56),Z793,Z793⟩,(R u101 Z1936 101),Z2855,(R Z4000 u8 8)⟩,⟨⟨Z1040,(R (R Z7079 u7 7) u71 71),Z1040,Z1040⟩,(R u44 (R Z2249 u36 36) 44),(R u121 Z3142 121),Z4460⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4840 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u27 Z1403 27),(R u57 Z2493 57),Z3341⟩,⟨⟨(R Z616 u108 108),(R Z5183 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u101 (R u65 Z1703 65) 101),Z2693,Z3746⟩,⟨⟨Z819,(R (R Z6745 u7 7) u71 71),Z819,Z819⟩,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R Z2910 u104 104),Z4080⟩,⟨⟨(R u82 Z1134 82),(R (R (R (R Z7124 u7 7) u30 30) u71 71) u94 94),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2329,Z3195,Z4552⟩⟩,⟨⟨⟨Z396,(R Z4875 u8 8),Z396,Z396⟩,(R u85 Z1493 85),Z2579,Z3508⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z5484 u56 56),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,Z1801,Z2753,Z3830⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R (R Z6896 u7 7) u71 71),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R u44 Z2128 44),(R u57 Z2953 57),Z4184⟩,⟨⟨Z1201,(R (R Z7144 u7 7) u71 71),Z1201,Z1201⟩,Z2372,Z3246,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,Z7429,Z1245,Z1245⟩,Z2431,Z3291⟩,⟨⟨(R u74 Z501 74),Z5033,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u91 Z1596 91),(R Z2641 u123 123),Z3589⟩,⟨⟨Z757,(R (R Z5785 u36 36) u56 56),Z757,Z757⟩,(R (R u37 Z1888 37) u38 38),Z2824,Z3881⟩,⟨⟨(R u82 Z1018 82),(R (R (R (R Z7057 u7 7) u30 30) u71 71) u94 94),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R Z2222 u123 123),(R (R Z3101 u108 108) u123 123),Z4380⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4777 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z7740,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 (R u40 Z2453 40) 44),Z3308⟩,⟨⟨(R u91 Z557 91),(R Z5134 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1653 u94 94),Z2680,Z3644⟩,⟨⟨Z805,(R Z5870 u56 56),Z805,Z805⟩,(R u101 Z1940 101),Z2886,(R Z4016 u8 8)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z7108 u7 7) u71 71),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,(R u37 Z2294 37),Z3155,Z4488⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4852 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1424 91),Z2541,Z3372⟩,⟨⟨Z642,(R Z5189 u56 56),Z642,Z642⟩,(R (R Z1734 u36 36) u38 38),Z2700,Z3776⟩,⟨⟨Z823,(R (R Z6830 u30 30) u94 94),Z823,Z823⟩,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R u121 Z2931 121),Z4096⟩,⟨⟨Z1157,(R (R Z7128 u7 7) u71 71),Z1157,Z1157⟩,Z2342,(R Z3206 u94 94),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z4885 u8 8) u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R u27 Z1558 27),(R u82 Z2583 82),Z3515⟩,⟨⟨(R u74 Z702 74),(R Z5568 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1814,(R (R Z2774 u38 38) u56 56),Z3839⟩,⟨⟨(R u27 Z941 27),(R (R Z6900 u7 7) u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u74 Z2152 74),(R u121 Z2973 121),(R Z4240 u56 56)⟩,⟨⟨Z1212,(R (R Z7161 u7 7) u71 71),Z1212,Z1212⟩,Z2379,(R Z3258 u123 123),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1249,Z7474,Z1249,Z1249⟩,Z2435,Z3295⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5067,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,Z1606,Z2647,Z3595⟩,⟨⟨Z773,Z5820,Z773,Z773⟩,(R u101 Z1892 101),Z2839,Z3886⟩,⟨⟨(R u82 Z1027 82),(R (R Z7065 u7 7) u71 71),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u44 Z2229 44),(R u57 Z3106 57),(R Z4408 u56 56)⟩⟩,⟨⟨⟨Z177,(R (R Z4789 u8 8) u36 36),Z177,Z177⟩,⟨(R u27 Z1395 27),Z7835,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2471,Z3312⟩,⟨⟨(R u44 Z583 44),Z5159,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1657,Z2684,Z3689⟩,⟨⟨Z810,(R (R Z6732 u7 7) u71 71),Z810,Z810⟩,(R u40 (R u37 Z1960 37) 40),Z2892,(R Z4032 u8 8)⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R Z7114 u7 7) u71 71),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,(R u101 Z2310 101),Z3172,Z4520⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4861 u8 8) u36 36),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u91 Z1428 91),Z2553,Z3380⟩,⟨⟨(R Z666 u69 69),Z5282,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1760 u66 66),(R u101 Z2732 101),Z3789⟩,⟨⟨Z828,Z6871,Z828,Z828⟩,(R u121 Z2100 121),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4116⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R (R Z7134 u7 7) u71 71),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,(R Z2351 u38 38),(R Z3210 u94 94),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4890 u8 8) u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u27 Z1565 27),(R u82 Z2587 82),Z3540⟩,⟨⟨Z712,Z5735,Z712,Z712⟩,Z1848,Z2790,Z3859⟩,⟨⟨(R u91 Z970 91),Z6942,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u74 Z2163 74),(R u121 Z2977 121),(R Z4276 u36 36)⟩,⟨⟨Z1230,(R (R Z7165 u7 7) u71 71),Z1230,Z1230⟩,Z2388,(R Z3263 u123 123),Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18515 ok18515)
