import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352864600176) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 130857722298476) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 141304358969537)) (node (node (lf 1216014783430647814) (lf 103363488743436) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 855780697969049742) (lf 141302345490593) (lf 3408183)) (node (node (lf 50031738724379) (lf 129752305074196) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 1957999) (lf 3506547)) (node (node (lf 88521357615247) (lf 1540156) (lf 88521357615247) (lf 88521357615247)) (lf 141300197728417) (lf 140754200363192) (lf 136352327729216))) (node (node (node (lf 73733) (lf 87970057289736) (lf 73733) (lf 73733)) (lf 163834346553388) (lf 6241869907) (lf 3178761)) (node (node (lf 14161191059) (lf 81373390077966) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 13134604257418583777378) (lf 3227975)) (node (node (lf 51129505521691) (lf 127553684439066) (lf 51129505521691) (lf 51129505521691)) (lf 103916399599773) (lf 62129856946225) (lf 12482797626)) (node (node (lf 1318945) (lf 129755660517446) (lf 1318945) (lf 1318945)) (lf 126457260597382) (lf 68726792364093) (lf 17046683760))) (node (node (node (lf 9597689991) (lf 122054918258696) (lf 9597689991) (lf 9597689991)) (lf 59926672416781) (lf 53332690034775) (lf 3293461)) (node (node (lf 7822230220957683957892) (lf 120955809267726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973103722518) (lf 1071984270166999206) (lf 3539287)) (node (node (lf 51131384569869) (lf 127554087092256) (lf 51131384569869) (lf 51131384569869)) (lf 4228243487) (lf 70926083956785) (lf 105563585773596)) (node (node (lf 123705863938201) (lf 127558113624156) (lf 123705863938201) (lf 123705863938201)) (lf 1810641) (lf 14093889002893577273406) (lf 774706004842872862))) (node (node (node (lf 92919001325701) (lf 81373255860236) (lf 92919001325701) (lf 92919001325701)) (lf 26941189316623) (lf 139652943757470) (lf 3326245)) (node (node (lf 18143619768329) (lf 84672327663636) (lf 18143619768329) (lf 18143619768329)) (lf 12416622761) (lf 1049465172316979368) (lf 3178861)) (node (node (lf 8117288054694580748428) (lf 120958090969136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 70922862567457) (lf 16980582645) (lf 98967589650476)) (node (node (lf 11745435815) (lf 122059750096976) (lf 11745435815) (lf 11745435815)) (lf 1712209) (lf 70927023841345) (lf 1116987273641852972)))) (node (node (node (node (lf 548871) (lf 1135030259722092640) (lf 548871) (lf 548871)) (node (lf 128105521225897) (lf 8707908159957497610334) (lf 128105521225897) (lf 128105521225897)) (lf 134155184283796) (lf 1157564759124213952)) (node (node (lf 10604372102) (lf 114358605185036) (lf 10604372102) (lf 10604372102)) (lf 8781505959783715618958) (lf 1153045214564942032) (lf 3391803)) (node (node (lf 10404369013426501156891) (lf 140747421515796) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504365) (lf 110621361578709332567834702) (lf 3408249)) (node (node (lf 122606352326807) (lf 129754989428796) (lf 122606352326807) (lf 122606352326807)) (lf 141300197630113) (lf 8523833435) (lf 15436677222))) (node (node (node (lf 9463472261) (lf 103363220307976) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 6107586587) (lf 3178765)) (node (node (lf 1220629) (lf 84671925010446) (lf 1220629) (lf 1220629)) (lf 105564995961004) (lf 134156258156770) (lf 3244363)) (node (node (lf 33537051025421) (lf 120956614574106) (lf 33537051025421) (lf 33537051025421)) (lf 139100905906333) (lf 70926084202577) (lf 83570400452632)) (node (node (lf 53328528793625) (lf 120960238452816) (lf 53328528793625) (lf 53328528793625)) (lf 128106595147913) (lf 141304224768189) (lf 6641602571436743295004))) (node (node (node (lf 10134610055) (lf 140746616209416) (lf 10134610055) (lf 10134610055)) (lf 59927477723149) (lf 69825364451359) (lf 3244315)) (node (node (lf 1677910023) (lf 130851414065166) (lf 1677910023) (lf 1677910023)) (lf 1564839) (lf 1908841) (lf 3277149)) (node (node (lf 121506840682651) (lf 120957017227296) (lf 121506840682651) (lf 121506840682651)) (lf 17114341567) (lf 2007267) (lf 136349911810076)) (node (node (lf 1008894837821505688) (lf 127558247841886) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1810573) (lf 141304358756543) (lf 7084360466799689891884))) (node (node (node (lf 900812293645844612) (lf 84671790792716) (lf 900812293645844612) (lf 900812293645844612)) (lf 7449600047) (lf 53332690051105) (lf 3244331)) (node (node (lf 88520954929301) (lf 8117288049742616723476) (lf 88520954929301) (lf 88520954929301)) (lf 12953526425) (lf 8255283307) (lf 3309933)) (node (node (lf 1302559) (lf 130853695766576) (lf 1302559) (lf 1302559)) (lf 96718788228421268288241712) (lf 16980549813) (lf 116559775957036)) (node (node (lf 11745419399) (lf 8781650092559614853200) (lf 11745419399) (lf 11745419399)) (lf 184725470322766) (lf 70927023743041) (lf 9371810776238875213870)))) (node (node (node (node (lf 1204357) (lf 1144052852273938544) (lf 1204357) (lf 1204357)) (lf 1044936280432255142) (lf 122609976631495) (lf 3195139)) (node (node (lf 1204243) (lf 127552744914956) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 7181492323) (lf 3277117)) (node (node (lf 86871888846994) (lf 8117288053041151606810) (lf 86871888846994) (lf 86871888846994)) (lf 35738221977645) (lf 17047609574) (lf 3375485)) (node (node (lf 105014032031887) (lf 122058407919676) (lf 105014032031887) (lf 105014032031887)) (lf 581699) (lf 16980598971) (lf 139652339056726))) (node (node (node (lf 1105927) (lf 1114120) (lf 1105927) (lf 1105927)) (lf 4094009357) (lf 68725987057749) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 7674638246268285353998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363716799950966136852) (lf 61029808136231) (lf 3178833)) (node (node (lf 33537319477269) (lf 96767761055776) (lf 33537319477269) (lf 33537319477269)) (lf 9298023808194401632412) (lf 62129722695761) (lf 1144008871808360492)) (node (node (lf 10625756950164884652056) (lf 140751448047696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1044949476249747592) (lf 9445872513900345131228) (lf 6862999529118679597084))) (node (node (node (lf 13356032135) (lf 8707908112678497615880) (lf 13356032135) (lf 13356032135)) (lf 129754184654988) (lf 105785658228184424664121374) (lf 3490079)) (node (node (lf 10671562903) (lf 120955809267726) (lf 10671562903) (lf 10671562903)) (lf 3825639449) (lf 66528037642343) (lf 3318163)) (node (node (lf 103914386186381) (lf 130852622024736) (lf 103914386186381) (lf 103914386186381)) (lf 12819226783) (lf 1859795) (lf 117658348077086)) (node (node (lf 15167963299) (lf 129757942218856) (lf 15167963299) (lf 15167963299)) (lf 7449747535) (lf 1153061709118554302) (lf 864785693971841068))) (node (node (node (lf 147336437276676) (lf 87970325725196) (lf 147336437276676) (lf 147336437276676)) (lf 91277957943850287122137102) (lf 70925010313297) (lf 3440943)) (node (node (lf 101715631349909) (lf 103364025614356) (lf 101715631349909) (lf 101715631349909)) (lf 16711622809) (lf 1941613) (lf 3285391)) (node (node (lf 34636831121423) (lf 129754184122416) (lf 34636831121423) (lf 34636831121423)) (lf 106115691323553) (lf 13872528070710125199416) (lf 11543642156)) (node (node (lf 1384489) (lf 130856648556636) (lf 1384489) (lf 1384489)) (lf 15034097864) (lf 70926889525313) (lf 1117002671636545600)))) (node (node (node (node (lf 89070240841860) (lf 81372987424776) (lf 89070240841860) (lf 89070240841860)) (lf 7181131821) (lf 122060220809366) (lf 3318163)) (node (node (lf 1812127763) (lf 122055186694156) (lf 1812127763) (lf 1812127763)) (lf 11216124826914795126824) (lf 59930430972003) (lf 3440961)) (node (node (lf 1286173) (lf 108861986488346) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 139654017630382) (lf 3441023)) (node (node (lf 8191075032088930599054) (lf 1622086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12027736546106338197510) (lf 68727732019293) (lf 139653010145376))) (node (node (node (lf 4764803079) (lf 129751499767816) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 12839492374438441861148) (lf 3244303)) (node (node (lf 99516071190661) (lf 8117414147233648443406) (lf 99516071190661) (lf 99516071190661)) (lf 134153036562613) (lf 131407277777095) (lf 3342673)) (node (node (lf 51131384602653) (lf 108862389141536) (lf 51131384602653) (lf 51131384602653)) (lf 4362592287) (lf 62129722499121) (lf 136349643374616)) (node (node (lf 123705863954589) (lf 1933420) (lf 123705863954589) (lf 123705863954589)) (lf 745539) (lf 2089087) (lf 1008892085954936860))) (node (node (node (lf 1188972292462395396) (lf 5682263784414951669772) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1433647) (lf 139653010940118) (lf 3326241)) (node (node (lf 14429642899) (lf 8707854072781503954958) (lf 14429642899) (lf 14429642899)) (lf 8120705081) (lf 13282160193960349040680) (lf 3408231)) (node (node (lf 121506840682645) (lf 8707709976285125509168) (lf 121506840682645) (lf 121506840682645)) (lf 35738356260897) (lf 8389566565) (lf 94569274638376)) (node (node (lf 1315106070263595012) (lf 140753327095916) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 5302181903) (lf 2105473) (lf 1035937877001551916))) (node (node (node (lf 94568470126724) (lf 7305703363693911605260) (lf 94568470126724) (lf 94568470126724)) (lf 131404458762415) (lf 141302345490653) (lf 3326257)) (node (node (lf 828750302635278484) (lf 1212436) (lf 828750302635278484) (lf 828750302635278484)) (lf 104466222637210) (lf 13429788193594314407980) (lf 3359091)) (node (node (lf 52228882882575) (lf 8781650074967428808752) (lf 52228882882575) (lf 52228882882575)) (lf 106115557171361) (lf 140754200461544) (lf 11677859886)) (node (node (lf 3825541129) (lf 130856782774366) (lf 3825541129) (lf 3825541129)) (lf 6107586579) (lf 70926620958785) (lf 9298276011418640646208))))) (node (node (node (node (node (lf 155653) (lf 138551887888496) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 140753327095916) (lf 128104984289447) (lf 128104984289447)) (lf 51132995624981) (lf 141304224751841)) (node (node (lf 1216014783430770703) (lf 8117414146134136815628) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1071961176731410598) (lf 123709890896033) (lf 3424567)) (node (node (lf 50031738740763) (lf 130851816718356) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026797) (lf 62129856929895) (lf 3539315)) (node (node (lf 105014166282395) (lf 120958896275516) (lf 105014166282395) (lf 105014166282395)) (lf 106115288670369) (lf 8523849851) (lf 138551351017536))) (node (node (node (lf 1409392645) (lf 96766150443016) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 8255152219) (lf 3211529)) (node (node (lf 10403111059) (lf 8117234003248553295886) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 1099008067021611234) (lf 3293511)) (node (node (lf 15944730714125) (lf 129752707727386) (lf 15944730714125) (lf 15944730714125)) (lf 139100906021021) (lf 70926084202601) (lf 15033172035)) (node (node (lf 18144022470681) (lf 130855172161606) (lf 18144022470681) (lf 18144022470681)) (lf 126458200121478) (lf 114852675792889672658419772) (lf 138555109113976))) (node (node (node (lf 10134560903) (lf 127552476479496) (lf 10134560903) (lf 10134560903)) (lf 4094009357) (lf 69825498701911) (lf 3375385)) (node (node (lf 7822230220957885309060) (lf 122055320911886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564857) (lf 1044962122311188646) (lf 3490139)) (node (node (lf 88521223397525) (lf 129753110380576) (lf 88521223397525) (lf 88521223397525)) (lf 8523341871) (lf 811091) (lf 13423050780)) (node (node (lf 123708011454621) (lf 129757136912476) (lf 123708011454621) (lf 123708011454621)) (lf 1941713) (lf 141304358985967) (lf 9371720695450234617886))) (node (node (node (lf 110512261111941) (lf 8117234002149041668108) (lf 110512261111941) (lf 110512261111941)) (lf 61026184060943) (lf 1843297) (lf 3424553)) (node (node (lf 18143619751945) (lf 8117261028144852451348) (lf 18143619751945) (lf 18143619751945)) (lf 12416622745) (lf 1117020816129196200) (lf 3195245)) (node (node (lf 8117414157133615939724) (lf 122057602613296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953509409) (lf 16712114405) (lf 102266124582956)) (node (node (lf 15503532199) (lf 130855843250256) (lf 15503532199) (lf 15503532199)) (lf 62128917192783) (lf 70927023808625) (lf 1135001672419770412)))) (node (node (node (node (lf 548883) (lf 1144037459111051360) (lf 548883) (lf 548883)) (node (lf 128104984289417) (lf 8781713156148537688168) (lf 128104984289417) (lf 128104984289417)) (lf 1761367) (lf 1157564758855778496)) (node (node (lf 11678113926) (lf 1146892) (lf 11678113926) (lf 11678113926)) (lf 1071961176664227982) (lf 1013431976714698912) (lf 3506491)) (node (node (lf 10404369013426366930962) (lf 8707908119275567382548) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33539064504349) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 105014166282383) (lf 130854501072956) (lf 105014166282383) (lf 105014166282383)) (lf 9445602264933595480224) (lf 8255266875) (lf 1638512))) (node (node (node (lf 10000343173) (lf 103363220307976) (lf 10000343173) (lf 10000343173)) (lf 499757) (lf 8255135771) (lf 3195149)) (node (node (lf 29138736029715) (lf 87970459942926) (lf 29138736029715) (lf 29138736029715)) (lf 105564995961000) (lf 134156258181349) (lf 3260747)) (node (node (lf 51129237069837) (lf 122056126218266) (lf 51129237069837) (lf 51129237069837)) (lf 7084401006900703232156) (lf 70926084202545) (lf 774704902311346204)) (node (node (lf 35736342732825) (lf 122059750096976) (lf 35736342732825) (lf 35736342732825)) (lf 128107132035209) (lf 141304224719085) (lf 6862963500321660567580))) (node (node (node (lf 11208351879) (lf 8560280116893024223240) (lf 11208351879) (lf 11208351879)) (lf 103915728511117) (lf 69825364418591) (lf 3277083)) (node (node (lf 5838675991) (lf 140747018862606) (lf 5838675991) (lf 5838675991)) (lf 1564823) (lf 62129454243941) (lf 3293533)) (node (node (lf 86322065875085) (lf 122056528871456) (lf 86322065875085) (lf 86322065875085)) (lf 12819325103) (lf 2007251) (lf 138548935098396)) (node (node (lf 1008911880453079196) (lf 129757271130206) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1941645) (lf 140204578824415) (lf 9297969755648862617644))) (node (node (node (lf 900812294652502150) (lf 8117261023746805940236) (lf 900812294652502150) (lf 900812294652502150)) (lf 7449468943) (lf 70925010329681) (lf 3260715)) (node (node (lf 84122774184073) (lf 96766955749396) (lf 84122774184073) (lf 84122774184073)) (lf 16711688377) (lf 893035) (lf 3342701)) (node (node (lf 18144022454287) (lf 120958090969136) (lf 18144022454287) (lf 18144022454287)) (lf 96718788228421268019740704) (lf 16443547861) (lf 123156845821996)) (node (node (lf 15503581351) (lf 122060555403356) (lf 15503581351) (lf 15503581351)) (lf 1513271053890756686) (lf 70927023611969) (lf 1135002771931398190)))) (node (node (node (node (lf 1335429) (lf 76974940848136) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 122609976631447) (lf 3227907)) (node (node (lf 1543675923) (lf 130851279847436) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 15504023779) (lf 3309885)) (node (node (lf 102265185861787) (lf 96767358402586) (lf 102265185861787) (lf 102265185861787)) (lf 35738221977629) (lf 16040902830) (lf 3416479)) (node (node (lf 122606218076303) (lf 129754989428796) (lf 122606218076303) (lf 122606218076303)) (lf 680003) (lf 17114816699) (lf 125359358771296))) (node (node (node (lf 1006706695) (lf 120955406614536) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 68725987057693) (lf 3326221)) (node (node (lf 86321931657363) (lf 96766553096206) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 13208364209916567371814) (lf 3211601)) (node (node (lf 51129505521685) (lf 96767761055776) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808193998979228) (lf 62129722695729) (lf 123152819290179)) (node (node (lf 10625756967207516225564) (lf 1802332) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 127556839325832) (lf 9445872513899808129212) (lf 7084360458003596869660))) (node (node (node (lf 1122313) (lf 8781695088973470040072) (lf 1122313) (lf 1122313)) (lf 1062952877965025420) (lf 140202833862871) (lf 3178785)) (node (node (lf 10268893319) (lf 122055320911886) (lf 10268893319) (lf 10268893319)) (lf 8120639541) (lf 62129454243881) (lf 3342687)) (node (node (lf 121508719730843) (lf 140748226822176) (lf 121508719730843) (lf 121508719730843)) (lf 17114325167) (lf 137455329886418) (lf 123155906297886)) (node (node (lf 1315079681447624708) (lf 130857453863016) (lf 1315079681447624708) (lf 1315079681447624708)) (lf 5436465167) (lf 1153061709118423230) (lf 9150449846254446313516))) (node (node (node (lf 147337511018500) (lf 8117288045344570212364) (lf 147337511018500) (lf 147337511018500)) (lf 97318524477583) (lf 53332555735073) (lf 3178801)) (node (node (lf 101715094446217) (lf 8117414150532183326740) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 68727060930667) (lf 3309935)) (node (node (lf 52229017165839) (lf 130853695766576) (lf 52229017165839) (lf 52229017165839)) (lf 141300197744817) (lf 1693423836756607032) (lf 136350985551916)) (node (node (lf 2751782921) (lf 140752253354076) (lf 2751782921) (lf 2751782921)) (lf 5839167571) (lf 70926889394241) (lf 1144024269400817728)))) (node (node (node (node (lf 1089541) (lf 84671522357256) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 118211594469526) (lf 3326211)) (node (node (lf 10109185061857406386195) (lf 127552744914956) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 11216124835161333678124) (lf 7315693667) (lf 3547567)) (node (node (lf 18143888236565) (lf 1261594) (lf 18143888236565) (lf 18143888236565)) (lf 95509714830349899919622172) (lf 62129856946281) (lf 3309953)) (node (node (lf 8191210140627843104918) (lf 120959567364166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023060679) (lf 70926889492573) (lf 15301738596))) (node (node (node (lf 1543626759) (lf 130851011411976) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 12839492372788973043740) (lf 3260687)) (node (node (lf 6641530511650192507012) (lf 108861181181966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1098981675520925844) (lf 131407277777063) (lf 3359063)) (node (node (lf 33537050976269) (lf 1310752) (lf 33537050976269) (lf 33537050976269)) (lf 8523358271) (lf 70926084153425) (lf 92369446043676)) (node (node (lf 106113677910169) (lf 1949806) (lf 106113677910169) (lf 106113677910169)) (lf 876611) (lf 70927023726687) (lf 7084324430306089467934))) (node (node (node (lf 1188972293469052934) (lf 5903624713299868942348) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 4228259887) (lf 123160269340830) (lf 3195173)) (node (node (lf 10671546503) (lf 8707908115977032499214) (lf 10671546503) (lf 10671546503)) (lf 3825541145) (lf 13282196226605860028456) (lf 3424615)) (node (node (lf 103914654638221) (lf 108863462883376) (lf 103914654638221) (lf 103914654638221)) (lf 35738356162593) (lf 8389566549) (lf 13423149096)) (node (node (lf 3154452519) (lf 140753461313646) (lf 3154452519) (lf 3154452519)) (lf 7449862223) (lf 70927023841401) (lf 109962706419756))) (node (node (node (lf 1171471) (lf 96766418878476) (lf 1171471) (lf 1171471)) (lf 131403519221903) (lf 123710025212065) (lf 3391797)) (node (node (lf 828746454143238280) (lf 120956211920916) (lf 828746454143238280) (lf 828746454143238280)) (lf 137451705696443) (lf 13429788191944845590572) (lf 3391859)) (node (node (lf 52231030431759) (lf 8707908134668730171440) (lf 52231030431759) (lf 52231030431759)) (lf 141300197728441) (lf 1153058410180968632) (lf 123157382692916)) (node (node (lf 7046766601) (lf 140752387571806) (lf 7046766601) (lf 7046766601)) (lf 14430150867) (lf 116061638510497148659695712) (lf 1035953272043389028))))) (node (node (node (node (node (lf 548869) (lf 139651399532656) (lf 548869) (lf 548869)) (node (lf 128104447402121) (lf 140753461313646) (lf 128104447402121) (lf 128104447402121)) (lf 134155184283858) (lf 141304224751809)) (node (node (lf 9961593105864873598982) (lf 8707709956493916209164) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1071953480082833550) (lf 141302345474209) (lf 3522871)) (node (node (lf 50031738707987) (lf 120956211920916) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026781) (lf 62129856897071) (lf 3252619)) (node (node (lf 122606352326811) (lf 122058407919676) (lf 122606352326811) (lf 122606352326811)) (lf 141300197695665) (lf 8389615707) (lf 139650862661696))) (node (node (node (lf 106501) (lf 96766150443016) (lf 106501) (lf 106501)) (lf 401453) (lf 6241869851) (lf 3227913)) (node (node (lf 14161207443) (lf 8707529813608332689422) (lf 14161207443) (lf 14161207443)) (lf 864788446912544936) (lf 129757943210210) (lf 3162443)) (node (node (lf 33537051025429) (lf 130852219371546) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472877) (lf 62129856913489) (lf 917571)) (node (node (lf 53328528793629) (lf 140750776959046) (lf 53328528793629) (lf 53328528793629)) (lf 128107132035271) (lf 114852675792889672658288700) (lf 139654620758136))) (node (node (node (lf 11208302727) (lf 129751499767816) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 53332690001951) (lf 3162395)) (node (node (lf 1677910035) (lf 127552879132686) (lf 1677910035) (lf 1677910035)) (lf 1515687) (lf 1071984270166769830) (lf 3178845)) (node (node (lf 88521223397517) (lf 130852622024736) (lf 88521223397517) (lf 88521223397517)) (lf 12953575599) (lf 1666398940121808978) (lf 125354795368476)) (node (node (lf 123708011454617) (lf 130856648556636) (lf 123708011454617) (lf 123708011454617)) (lf 1712269) (lf 141304358887647) (lf 109962437984296))) (node (node (node (lf 756688309476966532) (lf 5903651734897633214476) (lf 756688309476966532) (lf 756688309476966532)) (lf 3154436111) (lf 53332690051153) (lf 3162411)) (node (node (lf 31338296188937) (lf 87970862596116) (lf 31338296188937) (lf 31338296188937)) (lf 16711622837) (lf 1117020815994978472) (lf 3244397)) (node (node (lf 8117414155484147122316) (lf 127555160834096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 70922862469153) (lf 16712114357) (lf 105564659515436)) (node (node (lf 11745419427) (lf 140751448047696) (lf 11745419427) (lf 11745419427)) (lf 1513271053890756686) (lf 70927023808609) (lf 1144008871808729132)))) (node (node (node (node (lf 1161964988953313284) (lf 1135043453861691504) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128105521160329) (lf 9445795942803289505896) (lf 128105521160329) (lf 128105521160329)) (lf 1540282755446358038) (lf 1157563659344150720)) (node (node (lf 11678236815) (lf 120955675049996) (lf 11678236815) (lf 11678236815)) (lf 1450033) (lf 1153045214564941984) (lf 3522875)) (node (node (lf 102815008792731) (lf 87971265249306) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 110621361578709332567638062) (lf 3187075)) (node (node (lf 122606352326799) (lf 114361826410556) (lf 122606352326799) (lf 122606352326799)) (lf 9445602264933327044768) (lf 8255135803) (lf 14227996756))) (node (node (node (lf 10000375941) (lf 108860778528776) (lf 10000375941) (lf 10000375941)) (lf 368653) (lf 104576584825608357357961242) (lf 3244301)) (node (node (lf 46731190509587) (lf 87970459942926) (lf 46731190509587) (lf 46731190509587)) (lf 105564995944616) (lf 1892455) (lf 3293515)) (node (node (lf 51131384569883) (lf 129752707727386) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401697964) (lf 62129856716849) (lf 864785690951942188)) (node (node (lf 53328528777241) (lf 127557308317776) (lf 53328528777241) (lf 53328528777241)) (lf 127557309112518) (lf 141304224719037) (lf 7084324429206577840156))) (node (node (node (lf 13355835527) (lf 8707854069482969071624) (lf 13355835527) (lf 13355835527)) (lf 130304812916909) (lf 105785658228184424664186958) (lf 3293467)) (node (node (lf 5838725143) (lf 108861181181966) (lf 5838725143) (lf 5838725143)) (lf 1368215) (lf 66527500755045) (lf 3342685)) (node (node (lf 103914386186389) (lf 127554087092256) (lf 103914386186389) (lf 103914386186389)) (lf 12819325087) (lf 2056419) (lf 94568603549726)) (node (node (lf 1008911880453079192) (lf 130856782774366) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 5436465223) (lf 140203773386943) (lf 7084387488397454164012))) (node (node (node (lf 900812294652502148) (lf 6493974566855176880140) (lf 900812294652502148) (lf 900812294652502148)) (lf 61026049777679) (lf 53332689952801) (lf 3309867)) (node (node (lf 88520954929289) (lf 96766955749396) (lf 88520954929289) (lf 88520954929289)) (lf 12416524441) (lf 909419) (lf 3162479)) (node (node (lf 52229017165851) (lf 122057602613296) (lf 52229017165851) (lf 52229017165851)) (lf 106115691421857) (lf 16443547829) (lf 125355869110316)) (node (node (lf 15503515783) (lf 127558113624156) (lf 15503515783) (lf 15503515783)) (lf 184725470445649) (lf 70926889590897) (lf 7084387492795500675124)))) (node (node (node (node (lf 1204359) (lf 78074452492296) (lf 1204359) (lf 1204359)) (lf 1044936279962468488) (lf 118211661586583) (lf 3252619)) (node (node (lf 1812111379) (lf 108861046964236) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 15504007331) (lf 3350935)) (node (node (lf 102265051635858) (lf 103364428267546) (lf 102265051635858) (lf 102265051635858)) (lf 68723839311925) (lf 17047609518) (lf 3441021)) (node (node (lf 122606218043535) (lf 130854501072956) (lf 122606218043535) (lf 122606218043535)) (lf 1630279) (lf 139654890217658) (lf 15033303136))) (node (node (node (lf 1543577607) (lf 122054918258696) (lf 1543577607) (lf 1543577607)) (lf 7315234829) (lf 12839492374438441861204) (lf 3162383)) (node (node (lf 99516071190675) (lf 8781442890692871716878) (lf 99516071190675) (lf 99516071190675)) (lf 134702859460757) (lf 131407277777123) (lf 3244369)) (node (node (lf 33537319477261) (lf 103364830920736) (lf 33537319477261) (lf 33537319477261)) (lf 4362592315) (lf 70926084186193) (lf 94568200896536)) (node (node (lf 10625756967207516209176) (lf 1818718) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 745551) (lf 9335178535360133824700) (lf 900818891990007836))) (node (node (node (lf 9740061028098481635332) (lf 78074720927756) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 129754989961356) (lf 123710025162911) (lf 3211553)) (node (node (lf 14429659287) (lf 127552879132686) (lf 14429659287) (lf 14429659287)) (lf 4362543145) (lf 66528037642341) (lf 3514795)) (node (node (lf 88521223348365) (lf 103365904662576) (lf 88521223348365) (lf 88521223348365)) (lf 17114325151) (lf 8121131093) (lf 136350046027806)) (node (node (lf 1315106070263595048) (lf 140753058660456) (lf 1315106070263595048) (lf 1315106070263595048)) (lf 6375989319) (lf 1153061708313116862) (lf 9298023798844391161900))) (node (node (node (lf 147337511141389) (lf 6936768482219049484300) (lf 147337511141389) (lf 147337511141389)) (lf 131403519221927) (lf 70925010313249) (lf 3211569)) (node (node (lf 101715631349897) (lf 108861583835156) (lf 101715631349897) (lf 101715631349897)) (lf 4094124059) (lf 68727060930661) (lf 3342703)) (node (node (lf 52231030448159) (lf 140749300564016) (lf 52231030448159) (lf 52231030448159)) (lf 141300197744801) (lf 141303956283625) (lf 138550008840236)) (node (node (lf 3288670217) (lf 127558247841886) (lf 3288670217) (lf 3288670217)) (lf 6107619411) (lf 70926621089889) (lf 1008911877164236864)))) (node (node (node (node (lf 872488965) (lf 8707556831907562078216) (lf 872488965) (lf 872488965)) (lf 163834346455084) (lf 122060220711062) (lf 3416479)) (node (node (lf 10134659219) (lf 130851279847436) (lf 10134659219) (lf 10134659219)) (lf 11216124835161333661736) (lf 7315726437) (lf 3162439)) (node (node (lf 18143888236557) (lf 120956614574106) (lf 18143888236557) (lf 18143888236557)) (lf 95509714830349899516968988) (lf 70926084202605) (lf 10469531676)) (node (node (lf 8191210140627843104910) (lf 122059079008326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 126458200129735) (lf 70926889492541) (lf 16643981424))) (node (node (node (lf 2617368583) (lf 140746616209416) (lf 2617368583) (lf 2617368583)) (lf 33538393350157) (lf 139103322218709) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 114358739402766) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 134152768102548) (lf 128108608413863) (lf 3408215)) (node (node (lf 51129237020685) (lf 120957017227296) (lf 51129237020685) (lf 51129237020685)) (lf 4228341807) (lf 70926084153393) (lf 94568469331996)) (node (node (lf 123705863954585) (lf 2097280) (lf 123705863954585) (lf 123705863954585)) (lf 876635) (lf 69826438225983) (lf 900814494077648926))) (node (node (node (lf 1188972293469052932) (lf 6936642381429482881036) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 3288719375) (lf 139653010940062) (lf 3227941)) (node (node (lf 14429708439) (lf 5903651739295679725588) (lf 14429708439) (lf 14429708439)) (lf 8120639513) (lf 136904835915977) (lf 3539303)) (node (node (lf 121508719763613) (lf 114361021104176) (lf 121508719763613) (lf 121508719763613)) (lf 35738222010401) (lf 7852564533) (lf 11275206696)) (node (node (lf 6912548903) (lf 120959567364166) (lf 6912548903) (lf 6912548903)) (lf 6375989263) (lf 70927023841393) (lf 1117002670294368300))) (node (node (node (lf 1215997190170861574) (lf 8707655913298387664908) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 131403384938639) (lf 141302345490641) (lf 3424565)) (node (node (lf 828750302635262088) (lf 122055723565076) (lf 828750302635262088) (lf 828750302635262088)) (lf 137451705688218) (lf 13429788193594314358828) (lf 3424627)) (node (node (lf 86441664369572614550798358) (lf 8781695110963702595632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557105825) (lf 140754200461496) (lf 123158187999296)) (node (node (lf 57727649128457) (lf 130857453863016) (lf 57727649128457) (lf 57727649128457)) (lf 14430134419) (lf 116061638510497148122693696) (lf 125357748256868))))) (node (node (node (node (node (lf 155655) (lf 1144050658216755320) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 8781650099156684619868) (lf 101716705222793) (lf 101716705222793)) (lf 120960574963860) (lf 1157564759124410592)) (node (node (lf 95668115988614) (lf 108861046964236) (lf 95668115988614) (lf 95668115988614)) (lf 1071961176731410574) (lf 141302345375905) (lf 3359035)) (node (node (lf 10404368998033204142098) (lf 129752305074196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311931) (lf 61030076833839) (lf 3375481)) (node (node (lf 88521357582479) (lf 127555966140476) (lf 88521357582479) (lf 88521357582479)) (lf 141300197695649) (lf 8389615675) (lf 15302459492))) (node (node (node (lf 172037) (lf 8117360100739585015816) (lf 172037) (lf 172037)) (lf 3288702989) (lf 6376087579) (lf 3326217)) (node (node (lf 945840594210685075) (lf 84671925010446) (lf 945840594210685075) (lf 945840594210685075)) (lf 97318457409704) (lf 134155989721314) (lf 3195211)) (node (node (lf 51129237069845) (lf 140747824168986) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 62129856913457) (lf 16912449603)) (node (node (lf 35736342749209) (lf 1704016) (lf 35736342749209) (lf 35736342749209)) (lf 114912455614601) (lf 141304224768237) (lf 139654889193596))) (node (node (node (lf 13355786375) (lf 130851011411976) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 69825498701855) (lf 3195163)) (node (node (lf 2080579607) (lf 129751902421006) (lf 2080579607) (lf 2080579607)) (lf 1515671) (lf 1071983720075411622) (lf 3195229)) (node (node (lf 103914654638235) (lf 140748226822176) (lf 103914654638235) (lf 103914654638235)) (lf 12953575583) (lf 2056437) (lf 10469900316)) (node (node (lf 864779649745649816) (lf 140752253354076) (lf 864779649745649816) (lf 864779649745649816)) (lf 1941725) (lf 141304358887615) (lf 6862999537914772619308))) (node (node (node (lf 900803497552822404) (lf 6936669403027247153164) (lf 900803497552822404) (lf 900803497552822404)) (lf 4228243471) (lf 70925010329693) (lf 3195179)) (node (node (lf 10330428900450345598996) (lf 87970862596116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953526441) (lf 7449976939) (lf 3260781)) (node (node (lf 8117414157133615890572) (lf 129754184122416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96716463925156082222497824) (lf 16980549845) (lf 13423181868)) (node (node (lf 15503515811) (lf 8781641085360360095824) (lf 15503515811) (lf 15503515811)) (lf 184724396580942) (lf 70927023808577) (lf 9298023799943902789678)))) (node (node (node (node (lf 1106053) (lf 1144050653250650224) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 9445804950002544263272) (lf 828759099802173576) (lf 828759099802173576)) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 95668115988614) (lf 122055186694156) (lf 95668115988614) (lf 95668115988614)) (lf 35737416622121) (lf 6913040483) (lf 3178813)) (node (node (lf 102814874558611) (lf 87971265249306) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 140203773452463) (lf 3219847)) (node (node (lf 87421577519247) (lf 120958896275516) (lf 87421577519247) (lf 87421577519247)) (lf 9445602263833815416992) (lf 17114833147) (lf 123159664394326))) (node (node (node (lf 81373256810629) (lf 114358336749576) (lf 81373256810629) (lf 81373256810629)) (lf 892973) (lf 1810525) (lf 3260685)) (node (node (lf 46732801155093) (lf 96766553096206) (lf 46732801155093) (lf 46732801155093)) (lf 4094074901) (lf 61029942616135) (lf 3342667)) (node (node (lf 18143888187405) (lf 130852219371546) (lf 18143888187405) (lf 18143888187405)) (lf 9298023808194401697948) (lf 70926084186217) (lf 94565516730412)) (node (node (lf 53330676293657) (lf 130855843250256) (lf 53330676293657) (lf 53330676293657)) (lf 114362699792520) (lf 141304224653501) (lf 774704905331245084))) (node (node (node (lf 13355901063) (lf 8781650052977196253192) (lf 13355901063) (lf 13355901063)) (lf 129754989985965) (lf 105784551419033653416149022) (lf 3440927)) (node (node (lf 10268893331) (lf 8191246159524894654478) (lf 10268893331) (lf 10268893331)) (lf 104465954029718) (lf 57731273498665) (lf 3162463)) (node (node (lf 121506572230805) (lf 129753110380576) (lf 121506572230805) (lf 121506572230805)) (lf 17114325179) (lf 2056403) (lf 98966650126366)) (node (node (lf 1008911880453062808) (lf 140752387571806) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6376005711) (lf 1153061709118554334) (lf 9297996777246626889772))) (node (node (node (lf 1155085) (lf 87970325725196) (lf 1155085) (lf 1155085)) (lf 61027123585039) (lf 70925010329633) (lf 3326251)) (node (node (lf 88520954912905) (lf 103364025614356) (lf 88520954912905) (lf 88520954912905)) (lf 16711622825) (lf 876643) (lf 3211631)) (node (node (lf 18144022421519) (lf 127555160834096) (lf 18144022421519) (lf 18144022421519)) (lf 141300197744829) (lf 16443416757) (lf 126455380754476)) (node (node (lf 8486285992611741450374) (lf 129757136912476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101206729) (lf 70926889590849) (lf 109964048597056)))) (node (node (node (node (lf 1335431) (lf 8707502788712033533960) (lf 1335431) (lf 1335431)) (lf 1044936280432255112) (lf 122609976533143) (lf 3260675)) (node (node (lf 5570207763) (lf 120955675049996) (lf 5570207763) (lf 5570207763)) (lf 11215908654132681343016) (lf 1876069) (lf 3375425)) (node (node (lf 102265185853586) (lf 103364428267546) (lf 102265185853586) (lf 102265185853586)) (lf 35738221912093) (lf 139654017630382) (lf 3383707)) (node (node (lf 122608365592719) (lf 140750105870396) (lf 122608365592719) (lf 122608365592719)) (lf 12027664488512300269574) (lf 2072701) (lf 136354475212896))) (node (node (node (lf 2617319431) (lf 127552476479496) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 12839366271999406669852) (lf 3211535)) (node (node (lf 86321931657349) (lf 103363622961166) (lf 86321931657349) (lf 86321931657349)) (lf 103366442524820) (lf 128108608643271) (lf 3293521)) (node (node (lf 51129505521677) (lf 103364830920736) (lf 51129505521677) (lf 51129505521677)) (lf 4362592303) (lf 70926084186161) (lf 98966247473176)) (node (node (lf 88521357631641) (lf 1900648) (lf 88521357631641) (lf 88521357631641)) (lf 876623) (lf 9445872510601273245884) (lf 7084387479601361141788))) (node (node (node (lf 1188963496369373188) (lf 8781289767206029213708) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1062952877965025420) (lf 140202699579551) (lf 3277089)) (node (node (lf 10671546515) (lf 129751902421006) (lf 10671546515) (lf 10671546515)) (lf 4362543129) (lf 62129454227497) (lf 3457381)) (node (node (lf 103914654638229) (lf 103365904662576) (lf 103914654638229) (lf 103914654638229)) (lf 1581121) (lf 8121131061) (lf 139648580960286)) (node (node (lf 1315106069726691332) (lf 130857722298476) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 7449731143) (lf 1148555359906676926) (lf 1026930677746794540))) (node (node (node (lf 1206988891270258692) (lf 96766418878476) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 105015240155279) (lf 70925010214945) (lf 3309873)) (node (node (lf 720660063086346376) (lf 114359142055956) (lf 720660063086346376) (lf 720660063086346376)) (lf 11585104751533025091610) (lf 13429734148749317144620) (lf 3482023)) (node (node (lf 52228882915343) (lf 8560280138883256778800) (lf 52228882915343) (lf 52228882915343)) (lf 106115557171377) (lf 141303956185273) (lf 139649520484396)) (node (node (lf 7046832169) (lf 129757271130206) (lf 7046832169) (lf 7046832169)) (lf 5839151123) (lf 70926621089857) (lf 1116998268758130752)))) (node (node (node (node (lf 1409359877) (lf 87970057289736) (lf 1409359877) (lf 1409359877)) (lf 1342130966965370924) (lf 6376104027) (lf 3383707)) (node (node (lf 10403094675) (lf 140746884644876) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 7852630117) (lf 3211591)) (node (node (lf 33537319477275) (lf 122056126218266) (lf 33537319477275) (lf 33537319477275)) (lf 106115557187741) (lf 62129856946257) (lf 11543273516)) (node (node (lf 8191210140077751713934) (lf 127556637229126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 117661167575174) (lf 70926889361469) (lf 16912449648))) (node (node (node (lf 4764852231) (lf 120955406614536) (lf 4764852231) (lf 4764852231)) (lf 59927477755949) (lf 15101304989) (lf 3391763)) (node (node (lf 7822230220957885309074) (lf 1163278) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 134153036538004) (lf 131407143297191) (lf 3424599)) (node (node (lf 51131384569877) (lf 122056528871456) (lf 51131384569877) (lf 51131384569877)) (lf 4228341791) (lf 62129454063665) (lf 98966515908636)) (node (node (lf 123708011454623) (lf 122060555403356) (lf 123708011454623) (lf 123708011454623)) (lf 1486246157188972610) (lf 14093889002893577404478) (lf 8486276979910565527582))) (node (node (node (lf 92919001325703) (lf 81373255860236) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 1144037465621446814) (lf 3309861)) (node (node (lf 1253401) (lf 6936669407425293664276) (lf 1253401) (lf 1253401)) (lf 12953526453) (lf 1117020816129425576) (lf 3309929)) (node (node (lf 103914386137229) (lf 1441840) (lf 103914386137229) (lf 103914386137229)) (lf 35738221944865) (lf 7852433461) (lf 136350717116456)) (node (node (lf 6912598055) (lf 120960238452816) (lf 6912598055) (lf 6912598055)) (lf 7449731087) (lf 70927023841377) (lf 1144024268058640428))) (node (node (node (lf 1216014782356905990) (lf 103363488743436) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 131404458745999) (lf 123710025113761) (lf 3359031)) (node (node (lf 1269787) (lf 127553281785876) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 138554371768492) (lf 3473779)) (node (node (lf 88521357615255) (lf 108864268189756) (lf 88521357615255) (lf 88521357615255)) (lf 141300197728433) (lf 136905574121656) (lf 12885819456)) (node (node (lf 89464347826477860678582280) (lf 140753058660456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117661972979858) (lf 141304359002361) (lf 1117018065336205412))))))
set_option maxRecDepth 524288 in
private def p18845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72c00a80a306e20e0c0438b1184e60b3a379c6d10de52c3e2dd850c88f711ec54a4b0d84f6144a585c49d09f92c0e0778b0296130e0c58241c98c4618dc02b807f01be05a40e44b0580862c12583c37104f20aaa582c045059d2c0e05e801500c92c0600e8b008c4f1a543134b0187d22bfe359862b00e101b6105806b80d6003c0364afd876a1a3e2d08438852300e454d421f843e0a44347421f876a087a57dc04b04fa022a57cc2e101752bde10682ce95eb19b4326468585821a6c34246478e1e191a579c4e509c6124c26344e1875e1382576c19315d92bc6311862b8e1e18aa577c365132d2bb656a811095d706045594ae98b4213e2573c01d03fa01cc52d829c9533007454c4ae594b60a6a571c04115c300ac0324adf8b3e27ba2f2c7850efa17943c04add88ea10e256dc35f05351b6e38586da8cf31a5433c45b58c1216d42b0860a95b312042e286088df71bec2a24ad785ea1a3e1da868e95ab005404446518daa1942569c25902d20232347c31b021228a434746e38d8e1aca02ec6e30e1e1aca02dc05d0002016a568c0df039906d6317865703692b3e04a810a8d7f1c2c35f4acd83c20a0a322c6450e1a194a565c6b90cb31a5432c4ac98062015a563c18d0b51087e10f82f50cd6192c08445a9890216a22e6c5cd08b92b162e285148ceb164417d46678cea1c3c333821c9587119c21c421f876e087a560ca570dc12afe0778066957b096410e46f18082022a348c6f10d2118ce34a8632957711dc1f645c38b86145232bc6f10cad1996332870d0ce51b1e38786c6957305143a3421f85ea087a55bc5c508f211723dfc01d0f7d2ad602080889567027c0884ab1803a01ca556c6770d6d1efe1db8aa68f7b1ef41cd87be955712e42894a9980e218a4315870d0e1e19143118107000e01621f1ca99079e0f4c1f18477155626d20aec15d039d2aae555804d117d2aae49d8aa9117d0f8e1f189bc9537007402c43e387c62a661e689988c971bc43254a7782522a621f1c3e314ed2a6612480750c521c3432282f5021129de53b8a978792222a53bca9907a6118c54d88bf0b8a11740c689b30dd311cc49d45a98b8a11721f1c3d307c622fa28cc5a90b5a154a1f1c463076a2a6454b83e3076e2a6c2e2845d08b206340c98ab102d2246c4dc811d0dd22ab455589b70a3209ec53b895e95632aac4a08aad0a32096413d8931155f07dc5304aad87361e2a555c4b90a2129de1208a1e8dd31b84374870d0da219143188a76955306340444aa7954201ca552c5a10492050427c8a2300e92a8e27c8a890d950dd61ba8387059d2a8651184f8953f0dec1674a9d93d611cc4a54a5f803a07f452f4a97953a2a5c1f1878a953b0f1c4d9847113792a5e1e78a97136919de3688676952f0f1c1e683d308c62a5c54d85c508ba14441cd88bb13360634239893895370f444dd4a99879e26d254bc3c707a20f4c231845b08b217144e288c908e606344a24a95831a116a549c023025e01c2548c18703160b3a547c1dd14212a3623983ec9517008c03b8a2309ed2a2636886e8950f036420c47f7869e1fda357c6af077d2a1603983e7150718cc34a86b885f30d3417c4a8180e618b402c86258e0a189253fc70f0dc529f61788a3c85df0bbc2bd4a7b884e05dc0834a79812a041a53bc0710006041a53ac10714e728a43144a718d421c1431c4a6f8d9e1c34358467d8e1619f238bc0af05611a1e38b86868cf70d44140461d82562382207c61d0cf60ac21f9c0cd07e6103a536c19d056129ae17786ba946b0d4c28948e98ad20af246fc58f0b9d2376093890c833b2034384419983320b2c0ce4865824e2192407c62b0e1e195237cc8df025623ca30fc61f0df21512406c7130cf51fde2c985d28cff187c33f82c08cc71a6438586628dbf039c1608a350c851aee2b0857a8d2f04dc46e456d8ada0af21b3c69706cd16de1a985d504ea0b3a2d9c12b023a23a2164c23509d613e2143c7170d750a1614282c9050d12ae2db85470b65129619b836b058228d434b438f83ce125426040fd894a152425540f781fa0b1c07b438b871e0b0c1c546718fee20342f0880e870b0e141b982ce8c33186436f458185d61602138c271058219c4385868288130bbc2c04217842e0b2c2ea4407880e152c2044a698a8e153c20242178832153c2e7421384260b1410b457f85de15fa533c2f10b012996178857e8ac7158c2bc4a638832153c2e94a61804a08e452fc07314bb0a6452dc62b0e1e19d252cc089011601a403380dd06a20bb40f14a578e1a1992484c0e3121129560a085a100ea294e21c8a518c5e1b2637886c8949f05ac526c03f07b201fa525c02103f60162336c6190cd9197e368865e9493289c10e4a478e1e199a522c2630101289e51386668c2b009430a4a4383ea290601c8058947f13b412f821c947b15842be4013802e004c51dc20b00d1197617682108c2b075c32e86150c5a01ca34ec70d0d3928e629084f6946f13ac27b4a358e2e19fa519c6650e1a18a2518c03f010128be1db821c945b18a431ac70d0c6928ae07682ce94531c343224a278e1e18da512c26b0439288e37486d10c612886382865c943f127427b4a1d87e6103250dc0b3016e00620f1c1e3059d28662658800942f078c2604a1581aa1062509c20904060b3a508c48f0965) (ReplayFast.packedGroup 6 0x12745fd4c3f809a022a537ca6f089930f629c86a898770f4c1f48c0b010130e62c785d29587107c5614beb82ee109c5f5807e986f009461ac24700e530ce000807098630f4429283e88d4b0e443524c2f8b8a145a616c0391642149461544d989b218643514c2b8d421aa257fc13715fe3012614c3550bad309e238852907c9309631f86e109f11b6e36d86bf0966150c2064c2383be08721a6c34d15652c4e0a48b12984301241c2447988f22d625cec01f1739307e60e8a831809307600e8c1b826e01c260cc62707cd305e5aa86208203291c31584eb046a1a0c03a8101044130560a1818515652dc61168b7098271acc608c62b181f08b40394ad195a2015a606c3890559302e31e86b898131ac431a8b00980f02542128b44980708bc6014c0588e60f9a601c53109d6127427b81d7180319843754bf98a622fe2352cb2109ce1a925ffc6b107c92fe60108ba10d52189e31386b89727026c30b4615845a18525bfc0390ceb00745bf44d38cea045a265c6310c52197c34e839909a6132c0eb4291879a00745fc8b9305211a8635086b4852300e4311869f0732134c1484bfd95121adc1f44bfb89ee288c0394bf9803a2fde3548bf5950601ca5f9c4250d052fc60c68a748ce718d43394bef8c6a29325f6c6ef0a152fae31e86ae97d3064c5594be7978a0a7c0688ae2867b13ac5a04271867a09c25f2c1f1054d2e261eb8b8897c71a340cac19501112f86275863e97bf29a417d46a58d421a925eec4eb0d052f6e2e2851097b32ad41a886f097af113c205839e97ab13ac114821c97a713ac10e4ba3822a2e8c08846f7808e0e8437b839e948b0f7c522457185a615c25dcc26b1461164e04a8bb8869f164c1a785d0869b0d3408a4bd183262ad25e7c039003e2c845ae8b9c979b05ac5804bcb81220bcc08a400d8c9600325e2c0410d1a1bfc5e24bc9831e064437f8bc7859e2f160798ae29787037420e4a3989ce28e257bc20515ed2f062138bbf87b618fa346c0890d1a022a5dec27d04fe0b3a588c195032e0b3a346c35116210ff61fe841a8827027c08a43ff88260ffa2a2c2f70d1a15125ddc2c303352ee60b68bb7884e041a5bfc12f16fe2e725dac4ed04392ece024804b059d2c861eb8b20943b1a14360840d143a108421b46458c8a06c25d8c42502d62d4c0834baf89d608d41108a3300e92eb634286c08c7706c432b863a975701441674ba987ba05cc03f4ba7807e0f640b5811d174b01fc516807097470d3433a4ba183f629025cfc03300ad2e760718056973708e40394b9982ee1bb22b7c0bb0ade02f25cbc18d15692e5657d8a9115692e4e3158072972302ec05e856f05712e3e1cc8b8d84b212b42894b8b845a28962768a24971313b43414b7d87ba2962538c23903ea2df414840c3873229c451840bf8186004405f4b8795622bc454d4b8595e201ca5c1ca7504f62bec0c581871522284c1c182aa97030d2c33a4a79824629e25bfcaf100e12df65788ab096f718a45bcc63516d51906336864094bb297403b4b77948e28fa5bac6ff00c916ae2d5855296e72dac31b862b00e92dc63078b6f8c5201da5b6c60d0c16163c2eb4b6b84ba28c2517ca2f14b12da61ef826b14b12d9e12c829896cb01dc5b1ca3304392d860448049059d2cfe1ef8b3e877f192c1df4a2b81ea28aa319c63300e12d7e34e839896bb1a743104b5b8cda08725acc5c508b12d5e04a8127020d036e06b80db00312d5631a807e96a7192c31d807e949329240424b51802a019a5a7c55109510e7625c839c969b166c29b84f896970d5c5684b4984ba2d2431b80809693291c5a3c4eb04ba08725a2c4eb0c37186c3574b41968208725a1cb0500c92d0633786ae967f00cc5224b3d84aa0ab259dc38903992ce636886d889af135c02c4b3782862aca59ac54f08352cce10582aa966310940844b2f87120aaa596c13d004601da595c4f9077a10e238dc1430e352c965148425164a041a594c2c10e312c9e514842502162c96005863e964710945674b21895e0e62584c37116112c7e00e807095c303bc5704b1d84f6022a58dca1305552c660c482ce962f109c3764b01806601fa575c241156129ee07480f1059d29d613d808c94b300cc0404a19809a023a38dc09f017907be25d81ee8e271174387c593069e0bea386c26314611c2e0bb8a7b0e0b001c03f470389ce098c286470189720e8237fc201040e0b3a37ec04d01111bee01986290c6a020237bc04114b11bb60118a748dab0f3458046a9879a0fa22d9c1230b650e661c88398899b133450c439787220e5a34dc14315d51a3634d868c8d2b1c2c35442c18e160b0230dc6950c3519be34a866e8cc31a54330463d8d2a18f2341c70f0d05184638786108cb71c3c32d442d8daa10b236bc6f70dad1b4638986fa81371c4c04d46898e261a22367c6d10e351a4e36886928c271c1430946a18e0a1a8231fc70d0c7d183e386860e8d871c3437646ad8e1a1b3a2a2c7030a891aae38085448d531bf42a246a78dfe1512216c6c308590efe35583be8d4b1aa41df46838d4e0efa340c6ad077d18fe35283be85831a0c16046178d020b0204dc63f0135003630b800c8c231844006461b8c360032309c6130019183e307800c962b05140884a3187b228c2543c3fd150d29d6091809514ea01da589c1810222)) (q (ReplayFast.packedGroup 6 0x64c0444d1585fa0d2c0454d1380822afa62fc46d18bd34463158d0f8d6631ba686c66f0d71342e6298070990701cc1e88c829a1306340464d07813e045a682c32d028e0bf2681c5470a9a129a5b0ca9116c1340606e82ce99ff0cb40868332842b0a9c15482e704292c3e1ed8b0e81af010437f806301ad33f61bb82ac99f703ac5714cf98b761e82646cce10d61306606880f881ab036406a4b27825a2c9a252c24918310b5616a84a496e300945b84beb87ba2faa5d8c1211761157646f855c861704ac646430586160c1267bc3cd18092e662138b9897f7091c5fd4c2787a2309a381c5210e0533d61d58a3a821710940854c5180563142632c3d918c92c8e0c285a8951f049c59144cf899e2a3a3d3c4ed04411e163d287850bde1e9a679c37d055933c6118807299430d9414d4415845a2d0206ac0d5082a328251aca350a21333e1d5806d0416333c1f8418383060dc40e5464188e20faa0a7c14f156502c632080b099df0f341cc4ced830a051c0884abf80562afa675ccb1150632ea581c02b160533a63598a4704ba2f520e4c033039102d605a80188f530f3c23283e68e230f3c3d4461f80662ea22d2c61f0e2216922c9c11b0b252fa60a58be890fb21f43544c038042300a673cb8f0c4133961e8851f07d1338e12c8be499c30e4420f83d50c7d300e0fd8c0299bf07ec0108c9898130f4c6048c04889f05cc1ee8469083e113a66ec3d31809336e1ee807e99b3107c5df4cd78a621aa266ac0411639334e11c807699a3035407c455d8baa1fdc1a483308633157415842dd85ba0c620cfc0dd033d28f65198bd28c0b18141758a3c8ae7155c2b94ccf838a0ab2666c58705ed332e1a985d499930cbc1a582fc998f0f4c5aacb55163d301e0138c06991b10946468a7300e924ae0b9892a8adb0b842b64a2f874a1c0201dc03b007a0b02064c6290c6a18c43368a2e8133032404c42b985ca159415c4b8f87b22e3a04cc0c701320ed403f4cc584b20aaa661ccc3121e04ac4a44cc3823a04dc494494b845a2a12469c05d09f1086610c861a915b252c456816d11a5252e0bb816b1295303e0128c0e998300940384cbf846a01da5b9c22716e532f60c08ad51629299e14e8a5b00e918f6533840900d5113e31e844e997704dc03a4c938052324a65cc29905aa0a6a65bc23d028201d25cdc025173532d60fa82390539026604c80c7020d00d601a80548ce7322c33982989967097414c4cb188e60faa084c42505ea04225aec03916ba1aa2657c9c312022d5c49142e385c60ada207c6170aba103a530c1f114c132b628586f5043932ae0238068964f0bd42768b268dc71b8c21c4ca99342275c653c27b187d329601d816f00fd305e60b80569947319c4e54ca18ade101405e4c9f80422e8264ec3d707311bd633786f499370e9c369c047074118f6369863d00fd32661e9803307d22d763138058948300e45208b5d164105761be815c87770ee400583bb02160bd4326c64d0cda088264bc15b049601e2085c2f5025a042a64ac0a302fe0442649c15b00f132460268700991f05345f44c8d8256041a645c25d010132266298c4c990b06e437e4c6f88ca317e1e783ea87c70fa41f183ec98470f441e789cc983316842738aa0864b0c942554bd782e22c025d5c3d10a3e0faa3f6c53f07d91c661ec87ec8b831c642e04b8f807e18d434e8b8f01012b4e275823305ea1a043368c4e94230d7c14e4959884a0484083468f827211a420f868e821328a452b810915a6086a442c3eb10fb017427b4875883e1ab431a8469175205cc0188bd68fdb1a7431a803f18be01fc3eec40b18dd1f5e6118a10873300e41cc47d581120734024804b06e918ce21c86330d991f3e0c686fc8f9b16bc27f427184e208822b9c2d30ae5013e0278baa8f93306402b47c7809a0e7a3d6c3d10a5a0fa23d5ca5704351ea623683e68acf0f6462f455587a60f9a21ec24300ed0c662aa8572862f10f42b385b086270d542ea430f918e1274462430b862e0c6418787ec86030c4c18287a906021eb2182c313060a0c2c3e444d58fb61f5c26a87dc86271eac3e383130f991f2e3e58c8511091f2e3e58235046621d23e5c95910f90c5611583150faa1f2c18087ce862b0c543e6830d0f910c5618383150f8d033e06980cf0031321e1e98080990b09044ac470b945218d41ee870a990718ac35983e892b308e41218958910b08ec11b888481af035c00c44a5851e076c2524085807e0f640424c8187a60fa22b8c5570ae131fe343871098fb008463dc03300b131e602783a098ef14fc3544c7589ce0f4431f4c738a720faa5aac03316aa18a2638c2410a4213e2637c16908b531b612c8ac498d71c140834c69825610940834c67883e0f3c3414c65807e0e62631c11d048201d232ec06700d2078432e4aa1954201da630c37d055105260a4811098bf00fc1cb4b7594562dd25abc42516ad31760788383039d316e077802b06e20df41c18b91160a02745ba4c598302022262bc1811569315604382731455314e54183ea98a303cc15980ba989f13ac1104c4d804604f40384c4b80720e5a0ffc2d503fd31260f88a9a8cc717542e782c30a8e15f21b5c01903ca0b3a0ffc1ff0cc60daa2dfc3430b7d311e13f8c4583160232621c3a9008e1c02620c60b0c1215842bf4bfb804a) (ReplayFast.packedGroup 6 0x11540208d29003613c406b820b0c9a0524515827304aa375a0a4c04118f223dc6938b970416019400888f90a3e139c4de8aa11afa26144bf8983072205245e0891491ef23dc4c68aa113611936105838916791156445845501ae368c00dc01b13722e5c6e18c5716ca21a442f888f10fe109c09282f509da08ac3268ace96cb370c5cb8d2701ae1bc412c8c5711f208b45b28937930a24544bf84ed1825006e00d89b881f30abc0ec401b9116082c020801b00ca03e412c80d708aa2f8c6ef8dcb11ca24d449b8b6589da04ec5b24be381ae1154105801b09c62f8a00dc88b0036115622a89a68037082c00d8ddf1276372e1e880d71b9618ac3598c051bc30f1c4d94dcb80e62a4c6e54ddf849a33f206bc025004e217a00dc01b01ad304e1c88bc081af304c37e83a91832035a609c88b17c72f8c6ef8c130e2226d26efc4ed17c6010449f88e5127208b41c88bc11a3624326abc24b1aad075e11781d69bbb080410380411a522d82153c24b054d11de23b83e49bb737440b381109ba709645da4cff99fe058222ac3ab08a92db60c08b6c91c7048c6e946f98df204a40a088e299f716ec3cc4bc799f62f1a04ec09d1721142637985089bb303440cd4dd78082021c0dd82a29b73045c088814705f528ee2a884c081d703ac03344558de209cc1e18ab519aa28ec105806b07e203446dc8af309261f1c2a5845508312a2e12384e70a362a2a6eaca331525374e03b8a3394662ed26e8c11702220c7c19082ac8ddb314c03940f98082021c15580d105d203e22b5c41f0dd9129e2b584050aa2129a4acc47f03951c160b5870512b1373e02383a7073d373616682c501f124de11889368f6b0abc3da41e986d607a41674dc7854a0b146e34dcb846223c26e4c047074e2afa53eca7d0c0a073a6e3c2c30515020616d8033010137161db82209b87082c1268cf29b83167c5614c69849a1f32040c1f3010201fc06383410dbd305e1ee8c16835b0ea41cf4091812231a20d2c1a5035a305a671cc7b19c629626dfc4391b7b0bcc2cb83309b7705cc5264db985e203e26b2c4ad1ac936d615c84de84eb09d46da4ab3829a2aca6dbc47d07e132ae1d38caa9b6b09e41674db3946214146324db194260a9a6d7c1fb03ad0dde1bb82aa9b2f01cc31586b30c5218d41e98d97160206a42aa4dad9a4236ae34e86289b530f4c35986b10d6a18ac31a8625163e2c040d18b9e9b4f14d455d45eb8b7217942f385eb0f2d36961c48b3296db051c0e3457f96da31042bf85470bad1f863e887e50bce1f826d1c2351905368635b8ce498f30eac55a806d037a0fc2531c4b9073a31e42888a3514c523a619888e906552cae2cd8b2a9b3f114c288404f809e105c1d14c818a62320260bc033182d10d620f84349b3b0cbc12a4d9b8976145a252c51d09492a8628e84e715413666077806c9543167409d8aa096571474595415d81be05726cbcab115e22e7a6cac6b314fe363a6c9cb250c51364664a8a129b1f139c28f84f89b1b139c28f84f69b172d8c0394d89890e0fc251eca3d00e52dbe1d583f089c70ea465544a582821292249c4e509c6124c25447ab85ea04a43d58b6e998b07c4662407d84b205a403e4d87826e2b762cd8adc9b0b048c0384c838a3e320a5e0c12317822dba5b3c1f116cd360e17a87aa9b03089c1c74d7f84b234e26bec13d1af7166c5504ca18a6e3282285c1eb098910b61e8850a812f025c04a842c9af30dec30540a181421012389c713022d142e273850a9ae70f3c6b942df8112005405d82df038d35de2a78d75883611826b9c41f1ace31ba6b8c0fd0f3534961d086fd097a062c0c38af71a491bbe34186ee87db11c41f64149830205226b7c4e719b10fee1fd8a15017535b627383d70c7d35ae27383d70d0535a61a485d48d5711941f28c670d6510b621686aa9acf2f743594d6584b2145a084c12d0211358e2758ce09ac30bd43d34d5f8216264a0bac17508a13576275822909f12ce61fa8b389ab716ec2fe4b2b89ce13e236cc23f0b42172e09c8b2a8b2b172c2ca44138296104a267c6d10db2133a6acc42518e9355e0af8078817b00ac075809d017935562a08ca09aa713ac68f4d51829a04526a7c0d1059d2b6e11f8ada9a7313ac117821c8ae71adc3798d38833b06742b94d4d8a62147c4be4d4b884a2b4a6a4c52d0a7e282a6a3c46d153935161a582829a7313b469c4ad583262b5408b4a37845228da6a1c259187d309627385211849350667086c50d1d34fe2128cb118ea1ac269eccb1164a1ac2551c68f0b422a8a69dc2f70d12185a69cc25f0a1534de1b2829c9a6b11d41b081b29223010402683b28d2f09dc0468347055116ce2d98697025e04f448846978b661a5c471416382ce341c0b14d3394a201da0cac049032934c61be83328d1b012c3464d2f84ee0232696c04d0dfa061c3464d2b87f61012694c2770316021a06bc0d700d5349e61f827704e6035c1d48d25945601aa691c38304120ab25fac0ef15c50e3e5fa83e883c7035c61f827719f62f1206bcc3f04ee1bf4020820701ae018c1d0839f01ba078a06bc207041630fc13b82730dfa335402086f71a020e8c1c780d69a430f5c6254d1f884e18fa5dfc41f09da2efa68ec03916412f8e0208be2947701040158a3a9a3702240c7868c9a3314542dc84509a2f))) (q (q (ReplayFast.packedGroup 6 0x28ce51f825f0ccb199414c4a2184a21dc2030c25d0ef1017e030805f003126c629f8aae931309746458985944e34e24a3c53916b90c361868c4e90fb0074298838e834b0f4c00e8da910fa0f9c0d28b1e81f3009c07c44f38d8e0f4c2398121084a32c434184f30871250e3588baa92832f7431b48e797de18a2258ccdd026e12c243ec01d07a618a431686350c4a338a373c62b0d661c42372c23301ad1a8e04a8bb08d23048469e464385c6222a306c00918e9110611787a685b7013468b42878c1a18242bb85c9059d026e099888c81270a1c1e5809b1286269c1438093005a355c1e4809b127a0b6c49b893485b70f2449e851f07221b845448d590d6e31bc49f8be912190a1e00d809b1042026c04980a905b60a1c4d342db813621c2143c22d01cf007401c83d707222a04039838f0c5218b4315869d0c4a1acc6778d2100ae0f9c28180cb05b618fc07383f50882190c143840c8a13007464145059ab21ac2270c6b30c56303a258c6b30c563302171cce50d6618ac61b42d5804a01ca04dc09b05c502c600d88388137026c16a8093005a0f2c6ab83c907ae0e444d380b1185a261c1f289c081370b54049802d0796355c1e480a907ae0e4400d89a7013602c64e180b1180a13b45f48ca30d65026e01080390a3e33945ae86b30d621ad40f981f90d3a1ab43128d2100ae0384258809b130512c667286b10d3a33bc25680210a3e2d740f884e7072a091427084b08163262449189c301623012258c51f10f90b564d3888b003a13b41168bf700e618c4314866d0d3a33bc282821c857f142435141e3805a355a049c1e30962024c1e58942812712c400d8821134e12c40f18093057e2502049c8e700720f5c1c882d5045e0f24049893d180e1ed4486894702a20dfc03c82ad001e082468d42d58446092c1e48093804200e41c88935127a0abc09f87b50b42363c37086e50dce295c3078a210d2234e404982d48f5f319c68744b1934e078c4c287af0962006c1e5883889630f5c01c89b1004223ec60286b30d621ad434e86ad0c4a33bc690805709620394070809b87ae0e445c48611084a026a4d8c03907ae2e7431286b5180a238e1e589c28f5f006c0f189a7130a1ebc40c851f07ae0e4401c86a90d621ad434e86ad0c4a33bc69084b100422d7402b81f901c223ec69f809b0c250f9611783e48f5f006c28f83d71362238c4198a33026608bc12587ae91c7147c4d883d70722006c52081511066238c2398bfe9483147c4d883d7003628ca1f2c51f08e60f92519c51f106620a4239822f07cb16846ca83e4936300e43548627173926161e481e289c3125c27049378b4208cc6c748e39066356440d42d583a60b5418e47139a2e064c00a8712910b1a7c3158cbe8fb3064c22d47b5984e0174595476f812a2dc235ec2f3175d1a96179811683c70b8c44581e3127516f604a82f50c2619a43d341758456358204dc3f701361af430b840d0b7a11a420f81748ad3064c08844d985e6064c68344c5813e354221ec42502422b7220ac03907ae1a921aec1fb14810b8e00d8830857f12bc28d81fb093a136464e42738ad20afa0f1cb7f11f106ee1ae8b2882932b2c0d84131845e13ac24e85311109006e00d8cd51375035e21283bb15a502c659386b08037006c06b83c50161035e06b801b03c62662075c0250879035e445801b0056078c0208cd501ae1bc455a8cf504b209cc13b8bc517ce13145e4819501d612bc0a440eb87ae0e4449084151391035e00d80b18082022c01581e3008209cc13b8bc704161bfc1d680ea803701040588d29003600a46ee813100c9006e02080b11a522e5c00d86f1156a315c12c827302d2061c51586ff00d60e9c06b899d11ea221c48c822d084e29e42768af50439035e44583d707221bc412c80b118ae2e5c06b88fd082a238206bc0b100361bc412c80d718ae08b45198077165a0f04091891c803723e400d888b008202c45cb81bb187e021c0b48181133a2464151c22d162d06ee12c8027016208b462b88e2829308b43b7401b803602c41ca83ad18ae052406b8041130a222c1518087037623e2151c4af072a01046948cd504e628ac262806b053e08b43ec41bb808202c46948b97030e1bfc035822d145606ec0db827313720a8c12682e3126e04ec3da498589e2146c24e80fd0ff9105621384ed082923de3598a471a71052600d89b68163052405886a1879626e20a4c01b016226dc24e851b079635c2058c149016214961e189b888ab0f044d94149911608b40a4888b01ae30fc12c8a3300e505264d383d10036052444888870a4a12bc37882591ba6291c2768bec8293269c00d8041011609640a4845511ea375449c44558a4a1152326c4ed195911561e8838f00021aa43508b208293224447f8dd5128102c600d888b136e24ec47c849d025e2a2a00dc0410416006c0148065016234a4098ca2b04e61bc2058c01b079602c411789b88163006c1e589b90416006c020802900ca02c41258ab519fa3062058c20b0082006c014806501be052468b86f104b224ec47c89811236009c5da8131055e02540584149808200a467a89a7136a147c27383c91276260455189b28037222c00d823508aa035c0a4864d11f22e5c02089b511c609640438169162e246a471c8e3123519361be80411a52060462a8b6c8293) (ReplayFast.packedGroup 6 0xe62061c03f07b2030a0dacc1d026e06d23e1c3d319d231ca279c3d302d62ec403f800b0c6e18d435884f28f83097c5ea45c98b920d4422e441d8dfa0224024841c8f7b22b4487892b11511eee01080548f6f1edc4bb81f510951ede0fb81fb104d1e1624e89c08e0b12744c94549893a26da23ac0211b5d11be23a846f13d510162a88549080919f662082aa863319f418c47038cde1baa0ebc1d7180228da380c3d3062a3372227c3dd026e113a34bcc7512850a0e01c82828cf700fc60346718b0e168c63f82f68c8b0b84167463d8c7a264c2cd898e8c7b167456f45718aae29b42b845e78e22302c5d445b7845a2ac21a2c021148505b60b683448b2714e46a445918a7235322bec1a11a8d15ae1c88b888a7b0f7c38143fd844a28fa1a6c09f0699036606c83fc8a4f009c307444f90ea113c3148c3289ab060437e44c1807e1714061c5150a22096425680c288db0e941f8442d87ba18d431f800917510e7e0e08b9086972bec6238b60868b164c236811b01c61912199c51f08590cc61c88d6c865f096438785148657305448a43158d661c1435843018c9e05f217ec1f518f90b9e1f48627173d0b2e58e804904f61a5c6d842bb803a365a14fcb1d15f63082144c1f5128d0a0e1e687c88503149c5194217946a0a020e3c4e718e1070e29e8d36838300445a841bd85c22a42088c2950eb104063b8877509ea1db2069c32b0666164417e404387860f144dc888b048e034c4af81c3090e26f41e189b9078226cc2cd847f136a107c08889b70a5e0f1444583ef0c7a118c08088f901de2afc035804316120a7c10385b70fc1040609e8a531659034e0e1847f136a0f0406983d5078a222c1e189b907de09040de8c57156a010455f8169020106f64dc8241117e00fc5a44111878626e406981c307de11fc24383c1078a26f44da888b1366107c1ea81c712be3664036801b0416333c47c81c1037a22fc0df822302222e6448d41c78b360e4412c82410a6e30944dd8a6100d603bc07a88f9172a04f45b988be81a7034c4cc41c5883615442614085810a1f742b341c381a60f0c1e083c50386222c00d89b9117e26cc4cc81c5083e10944da891b182a061447c845b027a008c20588850acd07161c8801b117e0f6412c84eb046a2d020e1c95f07e20eac1e183c5111609644dc89b70a662aba0dfc011002a01a20cfcb650505040644588f9136626d42b5891a81a70e9c1f8819f01a6326c0f583a7008e0e7c6e483c30782121c23f81c50202070c1a281be8203326c1d38047073e121c23f821707820f0c6e481eb033e071403580d302020a2431e89bd038e201c40085e90fe10ade44582a1846a26e20e3c1c70bce17dc40241c78fe6178c3f74101833e088c16582c306a20d2c08081c6838b088c07a81c1038a28ac50a83530696152c2a7857d0b620cc415d8301132e0a2e3c2828b0ce20adc5e0428b8bc617a42ee87f8833f067c1e283c3074e0a2c17341bf837e0a82173c06b053e094215bc5f70bce17bc408428b833e326c0f583a7008e0e7c6e483c307820f1407a828b07e2121c23f81c5145628541a5854b0a9e0af42d88d9c833f0e9c0cf82b705960b0c1a2835106960a2c080c3a7008e0e7c6e483c307820f1403381cd0022121c23f8117083205942a5854f057a040215bc19f01a60e9c023839f19360f0c15b806b07e2121c0e1847f051203f431e82e70fbe085e2878216851307ac10584b905110b9e3ed84c109aa27fa15bc3a7051707041f8419f81a6326c0f583a7008e0e7c6e4828b033e05a415b8a2b0543011c03581c705420b9c144870104210ade1e083c305860d141a9834b062a0adc0e581c70602121c23f8a15132e12ac2a5857d065e1f7c260c5e30bd21f4a197c7d10fc617843f2428b85160d441a58112851732540698c9b03d60e9c1678a2b00d6081c140419f81a6372464d84ad074e011c1cf828b07e211fc0cf831585860db41a588e88517034c64d84ad074e011c1cf8315199e0a2c13c83f108fe067e0cf87bc851707ac14584c105960d141a8855112b2106218acc9b1b920e9c0f58285050219ec28782c3068a0d2c3e087bb1b121f0c15b83010bd2265a069cc9b03d60e9c023839f1b920f0c1e083c5172e315c55a801b16ca061c20c854b0a9e0b3c515806b05ce0b846c483f10b62321412882fd062a0cbc3e58881122e034c39e408181022e7a3d9c02314f229cc6c247b18482097451e416382c6044a382c6470c6a1c1236cc15115d9133e68b819315aa012c6a2808c892b064c22e431188e614e465886b30d8e29fc36c4309848232ec318862f15121b245a683bd1b0d0ba60f38495098507160e282e919a10c1624784ce860708e4121895486030c0418283090f620c0c3d9430986220c243db40d382560c1442e812311e5034606880d301112176182888310ba049c43349e596fe27cc23289e49783176c3c14baf8bd61e625bfc46708d6277a5bbc9fb13c211c44f54b718a6a265a5b2c08b06a2022259ec12b00e1069600e81a50446365a595c3cd183d2ca60198cda8cdf19bc1104b21985633ba080c5b1065900163158c35000a040257ac531004a091c5fd83b7071d2a3e02683a0801b00345474add8f5a2ddc3594acb87a62962551c4cb17ed2a861168b86951702540854a81849a3182520c22d1b15)) (q (ReplayFast.packedGroup 6 0x18a4231871884e71d2c139873e84df139c28f803f079a0e44672842318761aac35986b104de16c431a869d084229341cb80cd091e05f2067c23b019d07be58281ee90eb14e41c7405d80ba1e42439c259046121be1158a2490db08b45fb486b895a2d7a3f0c531143d1f5e5128ac11b1d1efe01f81028a0b14c43cc41d983b21aca211c50519c90c16157802704660e4435986b10cb62f740ec869d03a6108c210849f060a31923cccbfd0f211d5e5dc8c0b19c90cfe27583cd07220f9c35986b1148e2f7463386350d3a08842118a4d0ace033419f46d1804e184235fcb790d611abe5b58c0b0f5119e65a98b308cbb0eb432e466f883e119421c46618f321aca1bbc20906ed170e33086ae8b3b13b421282f50cde19e2065c1f90cda1a743128c4b00ae032c138458d8a6a167446986a885cf09ec2e182cb04962c740248afb14ea0f841734507845e008401c83cd07221acc35886b517ba076434e86250842108c24f8cef060a0162148c22d0521124611585aa860300841e683910d661ac431a869d0ff628c45268cef18962d74136850704de03340fc868319b20c02160c02100720f341c886b30d621ad431a869d0c4a28c45268cef189601640ef8341019a07e416086850c9e1b7425984910d06319c212817c86030b0421283008b0f00e431a869d190e359467744f796221f82247c64f0d7e10321fccc3d16421acc3588a7f148e1a7411484eb1aba28dc5ee87d7189616142ac848f167109c611784eb04e234e2134ca4714fe08bc5da87a70ad61e44134858d1a750fb631387a8872714d42cd84710f7e0faa186c53507d90b9e14f82ab0412284c58885c7091616d20ecc4eb14fe196c52384fb061a0762063c03307a6008464c82e707d230ec0f981f90d661ac453f8a470c6a01fc06383410c2e08bc2758c4f09f213dc2c3855909361b441c9861107f22f722d5c26b0eae28922d3c5a70b55199612f81f5044a1992377c4ed04be1bbc58748699062006c45f41ed8a762aea0bbc17707ba04ac5d24003807e0f645d88003174d079e0f381ed0031219e1a981e890cb14c454648638a662b9a42fccef1b562ac242ec7a912c51bee00e86fa86670c0c1994805826e2012218c431136521164f7896b0a72277a2c9c5a113010cd6422894f01c6241a17bc587066a0bda2c8c5930b2225ea338c3350ce1216e29680b912cd216612f826b11611c5e16887168cf30e4433c482b803620aa37cc7d30df10e36175838c89830f6426045bd845616f216fc0f105bd212e28f8d3e904f008c6be404f858e013a2d8c3911ad50d9e09c8d3486730ce41b3458f86421c3a2b0c5610b1e16c23f8c5b313711d4630e875086071fc4135825f115d08de181887f046e21da408cd330871201e0958914900b05cc5d247ff87b21ec2265cc3709d600942658bfa8ffb109419847fb8c6a1a746d947f98a7e14b450741ad808e06b23f9c985190d028605f80a101751eb63868c0b0f591a2e29d89748c3b1a2c30e88fa8fe325a412e88c8822304443b847e587ba2622281c50315251f6e17687da8077148401d8d8e8fc708a4436467f85860b141638b74816325c405888d68673031c19c867e819f13ac328405f85da033c02f80fa838300ac0e04369866e0da23f0cbb3011d07ae28881eb0a291f7e0128cf0862b0f4c18a83ea8f0b1e144e147dd86be04d453347b1848209743d884eb000208745138c8a8fb707841a846ed87a61bb2257cc5317350afe2dd83db095e0afc68e47d38246246a345c123027a24a2333c4eb045e13da2b8c2d30ae10aee29c82ba8ca3199c14c433f867e0bdc0be86510d15040e013809502051f46273823504d6362c000875717a50d5612383548f5709744d84799948e0ff2332c66507f91e46275823315d11d062988cde86ab00945c28c9e8337066c1aa85148df700e467380588dd7089c51f45658e8e0a543a0435186a2353a15ec56505ca0af2271c20b09c51b0e1c48ad88cf313b41eb86ae8cd309ac0128a408c1b107c2328632820708bc5a281050c2618dc334807f0206313a2e0cb8b144e2da22c4c2590df62ac229ecd7f187d11265588a2314710cee19481ce80770f4437086c30dd619e431a82630a7a2914041829b19720cec3068449007616242e0478f8c6219b41fe458387a218d4131853d148a020c14d8cb90b060cec3068449007617023abca27190d19ee51b805d19ad18061c883d90cf50aee1e98ce907d1020601983d300e60aec0408b86820b291c5ee8611020a313a2d9c229046a21da1c6c3490c020e3204dc12f10de026c42f457d8b6615f44358863023621ca3a8c869111a049c42f4133826623744724133824204cc470457d8afa219442d457d8266048442c444b805201e2097c44b11f604bc49e444b826e04f447242e787a60b9a043c041010d111e2be8948823f112c223893d023e2472225c983122a048449a4447827204b448644438896111c3ab84430ea1111e22284470f2108c611887aa8f1327945bb4753827a23ba225c7990f1e112c3a944d193262dc44c6413b827623ea266c4cd0ffe1fec26887fc899b13343c4439f8096022205cc0b912d2147c4ae40b98a7214844d740b5817202d2040c62d0c4a18a431a801d0101070603581c115f20e7a3e5c59b15851f260b98c168a0728b45d443998a06) (q (ReplayFast.packedGroup 6 0x325c1828079130e20dc11185a10fae0fe42b5420d80de04241e58045041902761e58045079a1abc35f855507d211c429c809d141908364b783cd041a16441f486b10d6a18d4312870d05fa214a106c3cd0a02083435f855507d211c429c8a0d10a228242e284b3068908360d087a90582210a0e0c3ad038102762608a08808b1a8403784c90212055401683cd09e20a24077804503c6082c5708b0318b600540188405039e15bc05d84a908c60ae41f384df10d61ac2022c06f0992042414480ef02aa011401683cd041a2e3c35883e907ce14e429a8463018625d40e78349070e2d0c1c0809d15ed0836106806f0992042402283cd07220b7c29c83e90d661e640fc420d80de13240848289008a23045ca820d17e90a26022806f099204240aa802d0512078c03c835907c60fe60f183cd171e030c358870f07d21ea41868413079a0f841c883f50b8a26d21fac4f109a2352c49343e380de13240848155008a0a240f1802d00f20d641e68b8f01861ac438783e70826118c419803f079a0e4448e8021020a07221accb83118220545c182230a020f341c888b709d6141c6a5858d0f52229c19ec8cb1646230a144c2890576257a144c33d00de1324084804505120f341c882df82aa00b44578cbd069613ac48982df17e60634359885c851314e419e83cd07220fa435982890a7213ac3558bf307f10cf602284c907e908161448832817332343d440458172108405c83e300de0e54264810902aa00b410283cb03c601e44c98223067a03bc1058ae11606005402284050ade02ec26384a91b690cf6426859d103a32f440b803f0921081603784c902120f2c05c820512ce1eb44634205879632f419e40b9817201bc264810906b20f8c1e68391138a00b40aa81e31076161c077871b08260d345ef40b986b20f8c03784c9021202e441d8bf517b208341028b6081730d64464803f07c202e41818c3a86b301bc264810902aa00b41ac81e300f2088c2a28593151236822c9c4e70a3e164c27c435987c6151428f806f099204240aa802d0722339421186b70cee09bc1ac8cbd103601e44898bf50de216661118b6684df06841374359915e33941ac86b28a8b0f8c03784c90212139c1e6839119ca1ac43ab88c1197a24744198d1f09e72e5c4df43e380de132408483cd07220f8c27981e30a8a27142b58cbd0b0f262c6a589248ad7078c0d083cd072223244c582c11a961ea44928c15139915161ca805307c2147c1d7878a89e713241f1845900de04241c884f3197a150c21182891225150e144896089e70e44037810909e6108c67286b10c6a0a244598a4d02d22cdc48944f3918233943588635167e258222cc28912e50f8e1e5806f099204240aa842108b232f419e81e31326014c1f08395075e1d0c4f7812d12590cf61f089c310b6248c1f184250679116601c806f099204240aa802d00f2088c2d588d688430f2c50043f9902a20d45f4881a87ef006c46843f58a020f341c8883312c214e41fc4359948e1f0219ec56b0d650c462768bf2860b0f2c4e842e781c62182084c10911150a9e2f389b485130084144410987920422141c9bb130223e42de891a84d322044ba836112ad042644181091115096e29a859b11a632c20b8c9851461052e0b48d18820b08bc0824109936e26e449d89b308e604241e6825b04d20a0c1538981048a04e4173851f0b42052c0b888f885cf16842398cb10d661b1c53f85ca854f07cc4af42839276096c01f84f31235017602e8cb084d324ec23987c284b7014c12d828305ce107c1e6839104d10a0e1418053054e0b9e43488ae8297052c04f8ba30e950a9e00d8bd112c50a0e14183cd072222bc453820b084a08bc2758ad3168222dc12c82a685070f341c8801b12261094134c6f104b208bc19e425b88e60f341888c730d6607e629c83cd0722096a0f9c24b02a2112a0d1c8c70036259a0b7c01b12c214e437882591a7234341f441099276068c0fc810902de20da084c837127611cc1e6839107c200e467b862700421acc35886b50d720a0c34e86250cb2038c07280e1189601640f9810905ce212c13442e7948e09c2084c39111b625ec48580931416078c53a8993045605a409c81090c2206cc1fb8359172507e64f681a392760b9c1fa816f106105c61e683050aa905be67b86b10c6a28c434e8cef03be0f3462586b50c4a1acc3638c0902de05c401f85e708e6008463d8b9f03f2068c50e43f592760b9c1fa883084b7291c53f823b09d628dc6ae8d3917ba313c5f9849b093e166412d84210a890fd601c8cf70d661ad431289b90c4e008402c805703f207cc0708a47072209c421182698a3e09a2173c93b05ce20fc01f89ef0bce0fd46d38ce513e211644f544b38b0e188222cc4c113e5103622e8d0108b10fd601f85e700420f3435886b50c6a1a743128a31194a2f5c6778c4b18f6077c0fc86850dba1b04206854307ea0cc425946a981c61f22173c93b0d5220cc46889ef07c221146d3888505ce27ca422c3e10126008401c828d0d661ad4523862500b2015c0fc81f301c209c2354c83f07c222a431286b5108a1aa2454c34512d5221604989c491070f2c44546658a5a1992440c35f15dd1c6607182828c4f33dc31383448cc319841f545b1848e1f82247c03f004a0f341168aa300e50e5e1e68073150a) (ReplayFast.packedGroup 6 0xe440398a85071e18a43fd86350d3a29342b3844501020334091876e81630f1c08981d5016207245c18039079a032c500852914061214589892d02ba1a740e08c4b084e102c23d89f682bb009431486210fbe015c0ae8992819700e4012828d079a032a0eecb8303b326e417189ba81632e0c14680b100360b8c42341d5822621a401c8025051a0f3446b80cb848e30dc171885f170e18c4314862d03ba032a0e4c02510d907061c8863f0d3a0e6204bcc751b1a363c2c2849b093e025c2934183918e2e5c4e54131948e1baa089c95f001a0f340128131078e044c4dc4131826200345388831173618ac35983cd1366060c4da8b97180a24ea0c1c00d03062e6a0d1cb1711f104c609888be830b14d423b40f9804a086c10e858b077a13bc31984370ab6100c34a86a70e2a1b5c2d184a101f1060e54187a882e3150432041318262257a0b7c1411b8105b64fa8ac513fd055611c80250a8211c4376413182620036006888a82632dec5cd4113848221d2006c3c900190426117873c81870abc139402d883e11943718c6e801b003401680c30226042409881550796006c0f988d9114622e466b849d004e09140ec41558212132408981c08263030c08988c102620f340b788e28263044c08484c904261edc4b083e109920e541d8853f0f89044e06183cd02aa0a340848113127611cc60286b50c4a327c1e581310161044e08484c902aa030c006802d197a05140b883cb03e603f4187816d0e8a044c4524109818600340378109197a22fa0b8c00d079632f4463800d197a20540b88ce5061a1ea419e88c882e3008401c800d197a1ad4312805903e205c445b824b19e505c63598a7f126e141a0aac0c3001a05c40c1893b02aa1a820c1c4c9005a32f40a283cb01fa0c3c3a288af1142231c09f8c77116e060c3594171818600340378109197a0f2c46b800d00de042465e88b3001a01bc0848145197a00b41e6853911420fa4359817103070bfc0fc4171916e04fc3a340c38d4201bc061816d0211030e061816d0d41044e09f899281871a8406187571375030e006814503aa00b40e489b30a02068400680ff09d605c412c80b90186068c35840c3801a05141e6830d07ce118c0c181df03e6030c64a870f0dfe044c5978185139d077e41a8b23107907264d980210a02068401f83cd07220b041f384630392291c47c84eb045e1b445e5822083ab1a840b681d503da1a840ef896b034211641808ce483bf07540f686a112d6140400681a105820c343d481de83db075435081ed0eae25a20f6c6a112c213c40068145034203fc411822f0896093c17f833f08e211940efc9751646258a0eac2bb0d41068e31a869d019905b666b81258d6629fc08dc4eb045e1f82082c40b08f100361e4800d005a01bc47d891d012a041449d8109023605b4419812519ae14c435986b70d6229fc32386770c6a293c460801b156a1bc44b0816904b2041c56d842b085208a433d8d5d1942156424c85a482db00e40b68bcf173a26fc4e286210c4a1a7435a8cef03da12b45ed89c6820b003448e802d11f60f341c8810511c6068c00d87bf1181068e006891d020a238c1e6839112c2075415d842709e62302082c00d123a00b447d8833024a068c00f8039079a0e445fc8103020a270446086b3170633944e241a3801a150c419412591c600361e581df00de003449d8109024a248c0aac3cd057104961468701084a0f3460286b3005a0e440d1820517ba02c2006c91b03be0f2c0068029192e0f341c889b91a962602006c26f024e0f841ca800d09920ec43a1815b07c20e5426483b101fa1e1c0aa8704801b0a241c883cd04de00e4092801f024e0254212820d02b6003439e420d87c2083431186b300b20fa41f381f108e230341fa89d8801b0864006412584de007c01c8425079a0e44111824b056204944c942b181ae2602144c26f072220e441b842310762e0c300881484df00b447c420d884a191c5ee8d5e840b007c239871883bf257c48d83cb079a10941c889b903ab14e46b383e883472f74480419d972e22fa0bec3cb120d03365268a3118ca159c1a081df019a05f436d864e824b049404a82f50c261924567409d88ca25b2016c3c90059011655e8d08805b02740ce802d03460fdc022819d005a068c0e0c3e1072a0ec41e589c30a621e2a0d1c3cb03c626040aac3cd0a0a26e2016c19d013a0114016806f07c20e54084828902aa325c0e083b1118a261c3a18cbd025a24820cec1a312c20f2c4e1828919ae1adc30c86770d66196c29f809d118201140548785047608140ce83051275068e16f809d008a0f2c0d1419d8a7e07dc50881d509b60a742ab82d305620d940ce41a381fa083417e826f03450bf61f083950a7e31dc3598a7f05fa0104016865d0de10c16016815517ea1bc42cc807885fb231c1878a36841b08341f083950762084c0fb875a85bf0274022806f02120f2c4e883cd072223144b28cbd0a7224841f484251acd02761e582df013a0bf4298804501fa1e143cd42fd879602744e142df813a0a2602289c0813b02741e5804505121a82137c53104dd0ae62398130851314c407e826f893a1e6a106c82317f2259a04ec04500de0424106830503822594137809d13a507060aa80ef005a0f841ca8c9703810836037810902aa01ec022802d041a))))) (q (q (q (ReplayFast.packedGroup 6 0x182a0e1c0e311e9069601981c880a301440d2416d953a119422340c5930e270409f88fe809f0f2c02740ab85fe00cc010822d156218c4314862d0192197c307862504b2099c1328be5045a008430a81d30f7602ac16880c5081d013e02789a681eb167c1b3836102d21a9418d404f878e26cc02780f5106103e657f881e81eb03e4445816d03f6070c07a81fb009e132410988b30a7e1d720e1c16d03f61324445802503f2013c0e1803318f62e1c31082230c6a2b2c12c8513097e08520e1c0f9117d05b644581f902da11940e189b682db03e444581f903b211c40b684b90a2208344da416d804a23541e9816d04b22964608863683b307e407c888b0386235401283d31295070e0bf8aaa81f3222c0fc804f01f2070c0ec8ca7041220920ecc41f08ca0764027884283b30f3c02684b90a220e8c2dc840b14de0f9a0e1c1f9111603e423281d881f3222c0fc804f0386329c4208c3f04b203e4239847110422b1c42440f9804a20945cd823901f1070e0e181f903ba11cc23889b5040212e4288820d8b8a26f2100c94d031a16a44ff41dd83f2222c0ecc17f187d070e0fc888b194e30fc12c89b112bd06f60958425153105fe12c8025045a2ac407cca850c620edc5ad40f580662a8205ec033100902760198a4a81030fb4525404f934e0f2c4458081009e07e46218091136e2e6c31586b30c6219dc11c89b10a7e07dc12c8c5f038605fc4da4081809e02045cb893a8103222c0fc804f010202f404e8c43078e270205ec04f0123006c4af4081911607e4040804f0122027462189b6813b350c4d84091804a010400d8afb011602245b28931122628ac12c8169025608b40ee823100ee2fd401589570c5206f40ab8a29012202ea040c20d009e0f1c00d81d909e202040c9808d04b202f4621809d112227044b28b9b047211cc09b86310c5e19dc32f866d0d92355407c821b09b223fa04ec95f0a7e07dc11289b1013a0a6444683b7040102f61e384f1133602f4443895b08e604dc65d89b10c6218bc33b865f0cda1b246aa80f90436136447a4081841a013c1e38041003607e462180811122272407a89c081030f1c07f84f1042e14fc0fb8081004a2e6c11c86310c5e18ac3ee86770cda1b24359829d0386317c4df8473026e33ac1da83b70c6610dc2ad8671044102061e3821703ee14fc446888f08e60f3c20f8c6f0d6e1ac433b86ad0101085e4b1896101ea21da106c04f18ae24ea104c53f1a222e6a027c04f134d081632a86530c8e18d4635420388e60c5448d4201955a32c2027c3cb078e013a0aac2390dd9013e02788be81eb00941e78afe809f26cc02784b11115013e027893a817b08b4112887880db09a43b2404f8796269c1e388bf111601b40fc8c43009e26dc3d5895e809f310c1268a8119e6077c37f804f049a33cc1be80bd08121e2424487970efa1e542fb89bc80db07e4445806d117e03d411b8c43136626dc01280730c52260448d895f02821c2c4d88155136a09640bfcac5137903d6621804701ea260c48e89c1004a1f7c09486290e1626fc101817e81eb26dc102802b01de2b8433f82010412009407a420987a608b41048025150908261c4846308ca079c0e68b191369081601286f900e218a4514898111f22a2c48d41898a7e1a2a036c88b03f201b411b88bf13660624591895f02aa26f20c4c2d5188618ac35989b712be26d429f8c6e80db310c03688bf004a26dc0bfc9b301eb26044de824308e214ec376406d964601b4111802500e618ac35989b301471ea44da404f809e062420b850f08c101b60ef8c43181a1bfc0bf80a300da340c6dc40bd849a077c67987cd01ea129c2b681570179080e4398ac483f307644cc41ef844a32ca0f6c3cf07a6233a0f3c2790b8e0dcc33e41df84f20dc415441dd90ee23ac48982a312c503d61be824d18d216bc6818d051a6101b626984fe8027082c009806d160e03b407a8a2b04ea07ba0ecc00d134d075618c81d28393097411286728383027c00c41a5842e144a0cfc5c508fa11720c2c22510ed05763e889ba829f079c263414b844e2b72091c53f13f904160cf808a819b050409e812b13220cac477408f88ca10d2040c225053209640a5808e801b0204006409d844a1942040c0810522020424788690102123c1e68081004a041457f893b019a009441288b3045a2e5c04e8a848227310460641059bc2020457a89b881cf05a421287b2819b009429f8d808103020400640b18c5232ea040c081136d025e23885350dd902060588113012e069404040978226025c058822d136600941e68073106218a431586350d6628c412c80cd19ba24ea066cda5137a11c454240cb83e21bea05cc203041213da058c097022602c44d98b2b10d102c649d80b110d222fc4d980b9170626ea05cc3e1072a014c1d78039004a0f341c88501045a13b4542876701ce02e4231824d015226d438982828163077445f4097845a02c408983c712760094039862b0d6618a431a8631151210bc1e68391137206144de80cb007e2e9c6dd8a4d123626d40b4814f156e23e404b89ba819700941e680730c561acc4dc8185137a18a434e80cb03b221a44da81051895032e3738072816326dc06580b0810308b404040cb804a08b41e68a8500e618a431a8a4d0d3a159c22283971369020601f8025079a) (ReplayFast.packedGroup 6 0x21c5cb804f117e0a140304171847a2b9403a413192be00044d381f9035a0f244e184710a8217640b888c7030632f40208b97083e248c24482150e66056c3dc812702f62d9448089d703b20de409841718792270c2a0807b07a600340b889a10d6e080433b824f03dd08562ec87890912098a0fcc9a7000206b40fc85410792176445f8041172e1e24244826302b6324c5b282151012166c4d942158bb229f41928c390429098e2ec863d095620220fcc541079201ec0fc8201188603f42a4879a84030c0c10041f9801a01ec4cd8471043906b64af89b91116269c00082410a8228820cecaf5133d000600089bc824700344664001833a013c0008b97050a269c0fc81ad12be0c0c0918778833b098c0ce800084c7257c4d382bb137106b624081ac83770de41b682ce835b0ea40d686d3082e104425b84bd06ea169c1434147828e072a098c0ef04d9000604183cb000103060128cd28003222c4d38001018204c40c3c00d133104c602083a91a49030604183c70002269c041895f009e04c406084071846048c3c68c57004a1d443a38d0b02ca16bc218879e82631e2424487f90f2900064af8083009e22fc00089ba824714b409140c1808200ac0778d1315c60eb461f86fd16ca07840c3864506ea15fc64280bf0182101450b83a28003098c27682270262362c31b8000827706ec09d8982837705043a941298376260c094891c83770504403418b91ce01d2041c18b12bd00f61ee8469083e1a3c01e86c509ce10b201ec173083e1a3c09c86c50d9a18d4356842d0cb22ea4652808308a213a40d9803d0b7e0d0c0dd426f89ae13ea136c157039d09a6499882501c623b212ecbe10c51093e0fb824e8317062c4dc424f9886274211bc0e311f108a649d8c631235062e0c583c9134e14e42d98a208317062c4dc4001800229120c5c18b136508763e188ba831726d420f89a70a720f3c0c5421782fe310c464419983321d32106c00d110d07763978696831731bc0c586b2817b0f7400e80bc83af2f0c20e418b8e4a2f720c4c2271965030654383fb0181033e12c81f5019d00ee35b803b0d6105fe01483a90ded00ee01d86770de608720aac49d03ee14cc01281d6825b0f7c5e640cd809e26ea043c3c7010e27840278155010e04b465e888f139a26fc294817f132203340c48963196e2a0c0c54189997a223c00d84d5106a1b544ce417f939a14a465e888f031208340c5412d810e26ac027808702fe264461189cd03ba26fc48f859f084a04b421c8b270d89062e6118171137d05fe04383cb1132021c027817f0a82308c0ee89bf123e322409588fd02ae1d1a0bfc17f010e06264b1824d045a1dc20bfc08702aa013c2948979140e006c540847102fe213a0bdc52b07b61bba0bccd2d049a348a043c9a702f205542ec804f0a5205ec2ea8d6911be332c043818b1432198c1d78801100617bc3f7417b842e05e2043c5d51996062c043417982f605e402783cb079e150423584af113905e602789e302aa013c2358179079e25a44c5801b079608ac41d889300422a120bcc04f079617644b48893049a0df45408ccb045a1d943bb85e90ee105560aa89ab02aa05e411485bb07b608dc295885909da06241fe423782f205544ae422982aa05ea100c2850ef105561e58155113205e40aa804f13f2258c3c78b9a82ab05e4027846b079e055410085290cc108060bc887b009e05e40aa85bb079e22bc2948200841b04c43594155879e11ac106846b12e6150444e802502a9083645a88570a8212ba0bcc3cb02f10826019849082f7013c4f14179878e05e4444817902f62782100c4ed04d62e2c0c4c6f50a1905ee0bc89a902f606244c6417982f2013c10482011132085c44e420982f2013c0bd8201041227e429483d103ba26fc066820c8413082410bc52919f108062ec8d690b9e237c6658b330a8e080417782aa841327144c581898fbe29440b7417b82f217646e1818882f305e4027820882f3013c0bc835706fa077461182370a520fac35b86cf045221fc446888f0b3e356a0bcc00d009e07746118217046e14a41f586b30d6e1ac436386cf0c6a1ab4114887f111a204c42a888f0b3e107c01985bb1652023c2fd85fd190e11340bd817907e60b641368bac846f27344c589c51076224c2cf81410042183210bc04f1846077410b83eb0d6218d411b881310aa224c11cc03304d6321a11bc04f03ba308c10b822989c20faa10bc24d009e176429489cd138a232441d8893004200cc0bb8925028e1574055822d0e5a17a4398420d804a342a104c889105e22f42e089ae83130624104837d009e237c11b420986fa09340c4804f04b9062611c804f041208046b48189041908262c0804f0472062411482170912082210bc189050a077412788590fd617cc10b4239809e09341be84ff1a06173c2b1828a8313062411c425d94d6371c35d424f93ce119c4f44239935a148c4d742378f1212245d741898a820624294897c845317542e782c30a8e15ea0f6c3cd03d908862af8716843b14842c1421b859a1a32052c0a507fd08660c68d74842f1f9c2ef87e88403080410b85f10bee1e8a10bc7810bda1e0a10ac5e50bd62ebc2fc87a4841b1e743d085db0f3d082640588090bc21fd2100c79f0f3a17bc3bf41dd88e211ac4df41d995f62d820e4c5c50902)) (q (ReplayFast.packedGroup 6 0x1a8c48d407988e62eac359807914fe1ac431a851f0f2208e445b407988e6092c5d586b10c6a147c1178239114e10940ee405d8d420f8428f805d012601e404786b307a201fa047ca7f148e24dc29e897e80f3147c27383d104961b640a88079001e022c12c808f127e08bc38f87ae811f23dc658405d812e147c1e8808f1156017445b40978496054404b809d806608bc2d540978a3e0f444558cb1045e1acc3da8a7f148e232c6c787a706fe36f2047c03304d6147c1e88c870c6a1ac403fccb1127500860108830804f16841178027055e04fc33786cb1512197c33686930f22074c69c831d0a6a076c13381fe804326ec04e8045014601fc45f8021012e023c1e980ab93021b9448d409780660df412582a904b21fca047c00d0156051401983d309d608bc04b897f0b42023c04f8b1502d2104c1978a48811f25fc04788f4812f02ac0a284b9012e26042d088f9011f0abc09f82728043011403f80a3117e1d0401983d30042248404786e5130d023e0ad81e311fe049c38e810280430f8402780fd008a01fc05188bf0e8200cc1e98021085e051405c89c9083e023c4c385a1015a027c58a816917462ca43938940815b261c47f80c50185023e20f822f09d6092c0f1876d0e3e1cf447f8be1168a1ebc05686c509ea023a05ccb2313aa14d406340ab828a0df412582ad03be3642051c0a3137624ec022807f117e02ac01982a681570034055899907a612e4275822f04b626f4617825911ee3372055c741136d028e4dd809d87c2027204bc4130e1e1442040c6e5116d01fe1f0807f1076013c53a8b1d194e20e4018882d07220f3404088350326206c6038d4b1032078c414408187c2013c41c822f163a003c653882d07220f34040881f09d6350467088290dc2092c3f082cb106d020665e8c971036352c415407f87c201fc49d800d012e028c4d1808114ea09ec57d822f180605a40c981971622267c48c80b902420ddc155897f06ae168456b80d68147329c4dd4097927600341f080a3134626740408a75163a09ec1e7822f180613ac024825b133e2694165829f04960aac04b81911425028e49d8473194e10844e6841f187e0964611842f07c208bc2758b4109161c8a03fccbd00fe2fc43e78aa91346003c1c883cd192e161c210407f87c201fc210809d809e26e2040c9a3009e32a203fc07f197a020458e800f192e025c1c883cd1706300c4908d4b130d025e4ce891912fe08bc1e780d68103268c6118925072200e42c38c0703c6240a03fccbd072a329c61f86fd1846249412c8169079632a41178d3901ae19ac4c5864b03c62d5c48140459116011404e8829028203ac318866d00fe20ec040886f10290206012807f10760f44006882d010203e203fc14101d618bc36486310cda2a24012824307c2013c41c85a10cde20d403f8815012e003441e882d09d634e42d88259106e12e4617409d808a027405180ab03b21f7a055c5c1116d028e04e800d045a2ac4318866d1332374c61f409d808a0f8405580cd013a26ec4dc800d048e30dc314862b0c6a1acc4cc8393117e028c565409d81ca264c04e8af10fbd03961238c370c622a2407280c990fa26da055c04507c202ac49d80cd137609ec06489b904f6307431786c9026e11cc00680e704f225fa073cc1d0c561acc31786c9026e11cc0268a190972145c1d18c1f0e22115c57e89908193307431586b3001a098c4d089d1143207ec0b48711037a09b2055c00d003a0f840d0824f194e013c5c1819d1341011602288308103135437e881b02d204ac59e84ed1b2501fe0068214808b011403f85c1117d01fe02283e100fe02ac0278c1d0c561acc006808119ba22ea040c081056e26e460e862b0d6618c433683931a72028e12c80a2815707e40da4081983a18ac3598201030501fe0068999008a0f84040804f049a23244a2837d00660f4c17f80ab045a1cb455880c9066e18a4316825904ca18d431282a500fe07c43dd82d7067103961db83d30b622312040c2b7010226e4558862b0d6618c433683931a7209644dd80a3937a12e461780a281032ac4316862501020276463809d13a1020660189b6808b02041e88c1f01ca0934073893b001a13b41168ab10e3e18c43148bbf0cda01144ce40e78b6e18ac35981ef02f224ea072c2b70a1226e2040c17b137626e40c3827b0102307431586b30c5e195c318866d0cbe04dc239807b003a0bfc11e8a19015205a40d981b101ca03846d382471a7209c41b481db0d32075430a4081801a0f84040804f049a039c4a28157035a2494095822d0e79020649d800d1952097458e8ca717e22e0c018899d0102267a12ec00d035a039c4d1892502ae1f3c61b842502561c74611825c84f32bf460f426d9246064c4e5426390ca26da127c9a3128a262c02684d5011621cc492423d88e628640b4823703610856653882c81cf00344818945035a039a100cc1d0c561acc1f0804f136e219466e88c683f330743148635026e23241e98cc7179a05a4559892483df30c44db41b59076240c464847301c606d41ab8c4d0c5a18943148635004600cc5658cc500a9039e00689a3124a039c37e41d98c5218d45b488be835b13540c08a751345060e4eb88c91902274a0bdc3e1019904c65f08629197d021e006899c80c305a4524400192be00044d385410262) (ReplayFast.packedGroup 6 0x26dc04889bc80070f040678003133226dc47c89b3007e008c28189b5010e020e04189bc812313ac11a80b880070684097806f04162dbc1d581bf00d6118c06f89991366024400181691bb6246a067c3c51115033611f835f0b420c6a065c831000226e462180fd074e310c2a48786810713ac11a859b0a5e2a9a031c01d167a2bac48940118c521a743158011171a3192027c47f07e20e240668083011e02b2021c3d90196013a013c4871b120e240f38043004e2cbc0768063090e0e2459d81e70086009c28982e901b503361c48bdb09ba0722064c54b169d031e1d280ab1b12298a009c3ab0025014625c8051145d0316318866d168d030e00e85a104de2a9205cc52f104d02b61e085c508fa2d6422e85b501ba2cd2047c47d07e2171423e808f0a21028e04f814d18a2028a055c3a509720e746cf83f0814700ac64d8dcf097e03541a682ce80fb11f42e28ac500fa117204ec49d045e11d204bc3a71b9e32ac1f8841708a6081c13a8514812318ec52640878b8a11f422e83f103d62d641d3851101ba0712042c5c508fa182203cca2d186d01864c884a5139d013e1c48c0d0556088c2c4404585b6011201ec05304d100ee162821a805b04e407a40298286072a013c04300f1004631b869f010900361e1804e800300044d3400987660fc2000c3e10002013c4dd8009029600b2004c00107960044004801b07a200a443b852d04be003444383a9151e12b40134029805200b40a58001079600b404b8890805b257c008801b0013002445f4027830a009a004c02900ba0022014c3e1019a0002013c3e10002013c32688928013220c000c9b90022061c0138c43137600040a580090022024445f402780022bd44db40098012061c0088001004e310c0ae40278002009403986311512046c4db400985420006000803d0076222c00480110052138c04e4009911600ec0008011003600a427181ed010e00240d08173001a08bc1e4899b005a25fc12581f30331002600680110052138c49d80a30a6a325c1e4828d0992014c4cd897f134a107c1228da504b213ac01386e5168223d448c800900c22cda051c0110052138c4cc83c9072235cc4d94087802200a4271808680f31bfc15540478f96265a01dc001111600f41e4803b07c2122c0b680fd0a921e4a01dc3c9002200a464b89b5136626dc4c080790a62343a000c0a3152e02ac1f08011000226cc374803b0082257c29c893b001a011c014817f17b22f4455a8919032a05a40908af700ca2a3406f8148808f003429c8011110e310c1d48893151e0f445d584ad0ae500ee1f0801100021ba405c8539007602b402383a9074212b43e1821707a215cc5d5403b8022215410683d3188608ec639803b112502e61f0801100021ba4006895b008e310c1d483a112d212b45d586b70de60cca056c00d043902ae0518a97136626dc1f0801100021ba44af81250fd9028e44580a3002200a427181868147222c54b89b3014602ac4db80110a6226040f9801100a624ec101886881571ba44db801100a614c403c86b301560faa03cc5310b4229fc03c40a3802200a464b89b3130226dc29880a30d66004402983e901570f4c43440a38b4229fc2a4824509f9020e1be86c30392020c2d68a64813b006c091408381060df436184810675024e600866681070e242e28481022500ee3da803a802320c404981870022027404140938022020c29c81f5012622fa04ecc3f0a72033a04bc1f7044a0a02041c0831061024e1e981a4811f0e6c5ac4083937200441f0804f0cca26ea040c277188901fe17a82331b8900464af883100fe00441e489b280ff00344cc807f194e00344cc88bf00fe222c1f0804f1372020411a83d3019102061178ab10c5218d45658259155501fe00889bb13660f1c32189b8808b33b402240118022257a01ec3e1010500b609c802d007901e61228b0a80bb13b4334401983a20062022c18d011200540ca8ad51b721c3c2a78218805b166c29a802c8043092452a401190620084022805d002201e41e8807f0102260421284ed02ea08ac33683bb0d01020665e83cb124501fe0088079197a0f440554079997a0f2c64b824b02b6003c4dc84ed0116096428f8079045e34e43368a570d6e1b8427c8433175501e6276808b04b22aa41e8807f084a08bc03c407f923e08bc20f80798e562d02008c079010200441e588c7124601fc4c9408180f200441e8809d0102229a03cc0110796092c0ad81e31372042404e88a7024e2282008c3cb002201e44638209132501e6047809d0a3e22dc49b813f1512228435b8c1518de01e2047c51f157100460a283cb192e0044676811505e626e428f807918de1acc523844080f30274461405d8042011402e807912760f8404983d1085e025c08f83cb0146109404789a113261bf427682f502d20be439083bf1661028e48a892307a20f9204bc47307c2024c1e881e30266246c04783cb1342240437e84ed01c605a40d88b250ca5023e1e884e70a3e1a440b486fd133101e603c893a80ff10941e884ed047218dc32386830016042a03cc045004201741e88079117e00cc03f812d176218dc005831080ff124448a407980ba01e423983d1049601fc1e5815f118e248c019812d084a05ac0908637040a06cc33c86c706ae36fa03fc05d00f222fc0be803307a2))) (q (q (ReplayFast.packedGroup 6 0x540068001078a1fc40018001078a024c00b8091001a00540078005191e0e2c129806c800b000c00083c50782003400a800f007a094c0028aec807b000c0078015001a00045e880910782024c00b83c5007a03dc39a403d9062038c01e83350132025c17340178006028c13f8193015602b406c8117002e323c17d854f032a106a00bc003001e005400680ab00de028c05680d90ad200041e0816700f6064c08b832117a203dc00b81950836032439a8101066902b6001806f0002003400a8193001e1f6423083ef15aa2bb42c7807b0ecd02ae000800f078a21c2051c0030326023204bc309120901ee4a782350fc5005e1918b80802b000400180ab0146012400a8193012e0f1403d8a13002e37441e1825480f7000c0c9808d04f6028c00a8117009201344888db7069e35dc00180a3009201340c9808d04f601ec20d855112220f0c2a584a3002a15a408b809705f60c7c191850b0ba215e4266828b13fd01ee00181930fb2118423e807a8157000c56a8aed021e000c2b481530326045c387843f08b9005e00180a30096012404b82cf009a005c1658a13055a0bac57940a39a2e000a00bc0030036064c0078015009a01241d78097142637441f7801681270b6c001408f86de2a7a02fc2410891015e418849d0126027201ac28f06c6185c0708034808b2d941b5808a806306040a3400988fa023c0044017832612543878162801f000c000819508fe1f3c0078031031a117422d8b3500f5003e00084811a121724240818d032a0e7c3ea8d091552003c00a81e914f60bc40228aa9002e0054007805f032a1f3c0188b97083615440a783c31b120ecc06484de808b120454a40318002342423f8aa9002a311c022818d078a0964563800d01aa0124025803117e22e5c41887f11116007402b8927156208c431689970c4a06ec568405780ae257c29b89b880af007402b8961122604ac4b384eb1af5015e00e8ab10c6218b433b862505362d2c02b40999212254a02ec37902ae29ec02e8487039d01761bc815714f60acc5b681cf017e0174534808b062e332204bc1971a5d02460c9819e80f717440cb807a8107107c198407f80a603da03ecc290bae01ee1a9808c80f312d45ed407589d61c0c3c8400b80160ee408340718ebe0a4c3b9405d802a003c05d404f84f62b12019c2410065000e00188be808f01345b286fd00760e943e380dd08323404509854b0aee124a01fc57709c9000e05c8003111500b6273802c80070174001403380ea288c0e3402d8a3a2c3a011c04713210086273851b057d00463128a4a8007000c4dd400586422b540b0400380020f0c0008005000602a44dc8011034237241e280c71062222c4db8033003a008460a891b01aa26cc59e812b0c5218b431a8a290c4a008c4af82410a6607f45738a5f00aa0cdc130809905ae1b7a011c0030022008400083c5111603544d989b9000a3724418801d018e26dc0278082804326e4001800100220f1444580051b9220c400e8033136a0f7406a89b302ee246c00083c5111637244188b3702d201e458040119372000449d80230172222c008883100660074010891b023a05ac0388b550c5218bc1da86350d9203544d98d8700fa26f2010c9b9004602e44458011106224ec000800500060f044d980ab026e26dc010802d130100460008005000600444af8241007e0314114403f80060014000801112be310c4db853312760f0405189b3130204dc184835f137a31b40b84023927600044da80b91116008c41880bd08a9008e49d80b9111626d40008005074e373c205844f08a900460158096800b00042928999007e0e44011891b0026001400084eb046a2fac1e089b5136611fc095801100e9010e0778830804701444cc800507b2004c06a8003072230544da89b3083e2f843148c36800b000429280230026266449d800502d6246a011c00d137224ec0118998805b1af426240238026000c00083c1136601ec4c085a104922604009800300020f044d981370046027c0068043197605a4318862f1a0e1a4c32b82f3005a0c6c4de8357015901ee5598169046a010a011c02300a31494000402380f6008c3de8013133200161ec8a4d0c6e001448d4023804624ea021c18b026e26ca011c01300020f040118981026a092403a86290c5e18d436489b502e61a3c52689dc8047000c00083c1002626cc4cc81370045009e11a8be10161008e278806f156605a415b818a8043307431686250c622a2409b801d0066092406183b7077a2d5401081a9004d007e03f86e4800700344dc88f9003e000c00980230086257c57586310cee01444db853303fa0622028c95f000201ec3ff80511331010e000847f0782013c4d983f1137a31340088999074a02444db40238006004c01986751275007e47c80030066007c4da83dd0172222c06a89b3189a04f4314862d0c5e18d431286c916fa1f2c12c89bd01963124597401f8006007c0118033127626d44db82370c3e18e4312802783f60152011c8f9000600cc01189b50172222c06a89b3189a04f431786c90f9626f40138001018e010c4cc40d587820002065c7b112bd02e61e28000804f1f944af40238006007c49d86a91369000e41889b90006032c00989990ffe257a009c0cf0001000e4dc80cb0002000c1e080cf11f226cc49d8013004e) (ReplayFast.packedGroup 6 0xb8417285ef00e101663b885dd0bc617a43ba87730c0a1d9201cc05900b600e40e140e58482218a071c4b7012d038614a877081bb222c48d81a31369036e0f281c11b9903663b58735035e1d92067c02b00c901f648d8a77130101d617a85a100ea087c37240238082035c0114069815601f416740498092033a025c0410095019e020802b009a012c03487db00cd014e02980fa80af014c02b401b80a6006a033c067106101a6034883080cb0194418406b80d620c206bc0f3106103461d58830805700ac4184041808220c2067c00f02c5032e52f807a8193089403d40c78bfe1582062c30705ed011602285cc80cf01040334069808201a2032c04100c902f600780bc81870c4c665804e81130e9404440938e9215c439f40318126117a001c031000500460088105000502fe68a8002817b075c00140638022018a058c34b000502b60088acc814f00441c640a398b2000a04ec7d9000502660688002812f2a3c001409596ca000a049cb11000502463e38002811b2ef4001408b9432000a044cc910005021e623800281031bf4001407d95f6000a03dc01112bd01b613e800280c3004412b405d8022084202bc011041d01060208002809f0234001404d8112000a025c08b000501260c98002808b065c001403b8302000a017c04d000500b617883508047011400140218006012c0f0808a80370044109401980220942004c087001100561e18000802300041e18001002a004448d40158006012400a803b01022d8407888f9000626e400980110fa602b400189b9009201b4009802100221f4c00d8831003a32fc01186290032268a011c9b90092008401183db09ce02544cc40238006139c00980110fa6026461f40158092003c00a89b48043003c4da401580060084024803b010226e40098b61003620c400e8011002a348c1e082230c3a01dc314801913320e940308742803300441c883d51aa6246a00ac3c100060084024803b0102003c036801316c20e0c163806f0022006c0278015039e008c2bf8c0d012e0ca40178609003201f2011c9b90026004430e89b3137a000c20f8013003620c4233859b046a024200ac0031372004c024802100221874036800f003620c400e8487004632140dc808d04b232fc01689c7002a2752016c6310de600b44dd40239372004c01080110c3a008a027c9b900260084008861d00de0594011c0fd0a921d12010c003009200ec04089b9001e01b40098b61003620c400e801100ae027402e807b048e04a41d980771b1218bc02786c90126008c010816f002901ee00180490782020401d801300de01ec691405780060124696809d000601240408d2d187e09644dc8013045e00ec00d8831003a004402e812900ee015c31440238046260a030c003190a11b202bc0111236360c4c0404f8006006c4188013003a273403089be80930f044d980030022004c1e08cc31372006c418801d00ae243c21280a307220124046827b01622512024c00300ae029c00880bd128a01240278046817b000c02b801b106226e400880130782330c487842501460e4400e80b187ae04c2051c0031272028c61f84e70133096404c40578006004400983c1198626e402b8999015b329c61f82591376139c04c40578006006c4188013183a18a405389b90022246c2128331137609ec0248ac500ad029e00989b900220f0466189b3137a000c009801b1062007465f80110c5e1b2449d843d1235028e0018939194e2512024c003007609ec036808d1622012204ec48302b23172005ca290016347a04cc003003620c4009801d046a2d8c65f4095800602540098427003620c401c8391003a186a049c9c913a227543e589c081030204001407b80ba095200cc54f0a9a029c00c406d80062c746238b83194e003c01d806d00f6130c2a680bd0ba501ee001827b0a290126001801104f62c7404680490335015e0468047858e2eea008c01100010086001801b1062271c4cd89bf0042271200ac003003620c44fd841f134a10544ed4011878626e400183c1002a006c41880470072015c00889eb07aa0f1444b82350995004602b804700220f1403d40118006015c051801b1062011c01c8c1d002218b203dc0030722005400d8831015a226202bc003008e0e441e080150786006c418807b00ae27d44f683d5083e13ac31f8629183a02c202bc003013202ac049803b00ae09ec1c28b1a80af0f044d98003008e0e4400a801b106226ec4da8bbf0c52307406740478132005405583c300ae26dc4cc8003009a28bc1d2804680af027402b89ba813b000c05183c1003620c465389dd013a197c3188c1d078a225202bc51b0006006c02b40a38782028a05ec487012d02b61ea841f09d6170c04e4047800600ec3e38a8f0832011c51d409980060054056827b011a060404c80ab0786024c01d82cf05960ddc1e282548133000c04c8b1c81630f1444d40ad937a024c00a85d507860f0403d81a108de123405689bb0a3a1e52056c9f719f62802055c0030092063c04440a3878601ea04cc0970782123204bc00312220fc2049c00304ee06440464091803a204203dc9b9000626cc49d818100f629d44dd407b800632f4273888b0006135400a89b51332338411a869b0c522cb447c406d961a000a00bc015000a005a01ec00f1275005e2678002800b)) (q (ReplayFast.packedGroup 6 0x366a007c5771af100062e2800d00f20004303859506de0dec2ba8031059e00ec05285528017000c4cc839100a202e4445804307aa107c0134009800601ec02880b911162bac3148043007a26646b189b4800f001c05c888b000601ec0288aeb0c52010c4dd8999010626d2003c07b00a202e40068007013a222c575862900060144021891b13761ff44cc40078816222c001807b00a22bac4dd8dad1331000e03d8051000e002402780b90016222c12089510006029a005c009017200640078055009e001c01780510086014c05380a3010200ac0088063004605a427383db0c5204ac005400780a2001c32a862b15d6004a003c00700a2004c57586310cee00da004c01b0025001e02180510a6614840038137136e013c05c889c800f02e44458009009e010c0288521000e27e4234803502d20202003c0510a42013c0158aeb0c621a4c3368019012e12f404880b90086001c4ca80cd05e6012400f892e80130024028401b80a201644db400380a2148400c8097097a0244575805f0c62125c33b801b004207c412c803f011634041a38002803b296c00e4001810a000202dc0670001000e001877e80b3000c072404981aa012202bc0d1000101566c4800080a701644fd404f81120002023cdb7000100ee06a8d2a807303540974037800632d201ac003036500ce06a89c2805b03544e0402b80b22812011c059124d0086001829a803b000c14b401b80060a7200cc3a50001004602c889e801b11f400040078002105c047801c80070004001800706be01ea003c0071301002629989b6800f0024003801b0019001e003800d87860042003c0590992000c00482ff0052001c05481a10042015c2bb82b305da008c2b88737035e06ac0d3800d012600643a740238012008402b82ed000e0acc00182ff005202a40d08739035e06ac0d3800d0e921d5400cc47d029a011a008c07b0172032400c81108013001c0338041009a0254003802b009600a400181a10022008c0a6802d00ca002450d402d8082013404a804b004202b4019805c8023012c159802d0022033c010805c802301040268095009602d4004cdd903ca0024008402381aa008c0208095000e00ac02580b9000606841ab80a101ae00b41e1801901a500b6015802c8047001c01582b5006a027c0a680ab004602ea01ac007056a00a42d68547008202e41ab80bf010e0cb2019c009008d00b6020809500d200ea00ec3a5012e12f404880e308221464058400d8f2e1dec02c85710992006a003c52501aa000c0168029000e004c03d8241003a01cc006803501120e9404b8043097a024431481a10172026c1ab807f137600cc29085970e5202c46b789b4806b00b403d80130482000c00e80730c5a189401c81f500f5003601682370005001e05c888b005a26dc001801d000e003460d862d0c4a2e844cc400d81aa00744cd835506ba270c00689c4800f010c016801d000601ec60d86310cda001c4dc8227147e00344dd400780f609044db802d0a66032c12c808b02d207ec00e8003183618b43128007046e0152003c241003a000c60d862d0c4a18c43368a8906b60d7c0038037061600d434482c9199a313a016c0b9078600b2021c0d5136500b60648041009a012c01687db00321d64070807a805b035400181a1005a05842be80190e7900b602c80d5005a101c020804d0006068407f80190ed21cd43b9807b03560b741af873d0e0e1c240b3810d0d0e20343b180c504421dd41938760805b0104026804b0052000c0d0802d01aa0af4203800303420d5c06480190ec21da403d835f0e6a03640d580af0c061cf467f88f0805b3734016403b8082025400880ad01b60192001c003005301644de4003802601bc49d8001000600a4064803b01aa0f0c020804d02d2028c0ab89b91366246c212807c80770104051804d02d20262014c0d5127600040018041009a028c0258487002601bc1ab81cf00861d4401487db0e7500a6000893b00060104051801300de121c1ab81cf008601340b4807b001e0a4c06e400392760004009806f00f60d5c0018029052a0a4c1e180190ee100a624381cf01be007402d80c91709000e06a893b001e00041e18357090e000c0148013007605a408c815700f6089c58f86291452013c030891d00a62eda030c93b00020d5c24380030052246c49d800106ae121c0018013007605a403d82270616014e00380011276004c1e18119163e18b4312807b0006055c113806f00c21dc414a8a9a809f035403d89bf1396247c03a89908077003c04081cd0396013c07880e9016602f405b8867088626d2014c03b0051000e06a893b0002121c0098357018600ec00181cd0276014a061c0d51276000424383c3002601bc1ab8751163e18a45148053039a05a465780d512760004009806f06ae121c3a88053039a05a403d824100de026600780dc80a724ec0098b1f0c5a189400e80df00a606dc564804c80a70264061873b05da014a061c07b06ae1592058c47d082e0a1a053c95300b3032402c406781a2019a02cc05900020f14043c3c3003101c606a80670af9016603880590eed01c63b880d500020f0c03887650bee17c43b980c70ee901c60388001014e1dcc3b385f507de1daa038c0d500021764007807b00b21ddc3fb80c3010e02c41e18c390eea18f41bc832d0eca) (q (ReplayFast.packedGroup 3 0x10c4da893b08d200340604005802e0012001c0050006028a002c009000e00a40008015000a02e4009800f00ae01540238dd900d607c4012807100f60adc00e80768023004c03d81550059003e0028013136e0324028807b0086246c299802503ee04ac52e400d901e00d2005c169000d001612c80048013000c04a400780060132002c0010095000e020800180520004009801b00f5000602880070172222c0218009026e000c03d8aeb0c5e1b24318866d048226641c8800b136a00142e2891b084a009c00f8dc513020bcc0068001097601b428b400d801a171400780790086165c28c843b08020114052840d011a) (ReplayFast.packedGroup 1 0xa000c00a8013000200e4003803300b60042003c003002604dc49d40058016004c001800500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18845 : (runProg 6 (evenMask 217) (s18845,get4 s18845 0) p18845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h98 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5783 u36 36) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z7830 u44 44) u108 108),Z1021,Z1021⟩,Z2117,Z3297⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6985 u44 44) u108 108),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R Z1195 u85 85),Z2471,Z3574⟩,⟨⟨Z628,(R (R Z7254 u34 34) u98 98),Z628,Z628⟩,Z1501,Z2806,Z3840⟩,⟨⟨Z752,(R (R (R (R Z7690 u34 34) u44 44) u98 98) u108 108),Z752,Z752⟩,Z1648,(R (R Z3103 u108 108) u123 123),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z6786 u44 44) u108 108),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u37 Z2281 37),Z3351⟩,⟨⟨(R u65 Z441 65),(R (R Z7043 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1232,(R Z2562 u34 34),Z3645⟩,⟨⟨Z675,(R (R Z7358 u34 34) u98 98),Z675,Z675⟩,Z1534,Z2863,(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z7738 u34 34) u98 98),Z777,Z777⟩,(R (R Z1814 u97 97) u103 103),Z3178,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6864 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1111,Z2383,Z3418⟩,⟨⟨Z510,(R (R Z7131 u34 34) u98 98),Z510,Z510⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2642 u123 123),Z3724⟩,⟨⟨Z691,(R (R Z7449 u34 34) u98 98),Z691,Z691⟩,(R u27 Z1570 27),Z2879,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z816,(R (R Z7755 u34 34) u98 98),Z816,Z816⟩,(R u102 (R u101 Z1933 101) 102),(R Z3234 u59 59),(R Z5218 u120 120)⟩⟩,⟨⟨⟨Z181,(R (R Z6910 u44 44) u108 108),Z181,Z181⟩,Z1154,(R (R Z2434 u103 103) u109 109),Z3496⟩,⟨⟨Z570,(R (R Z7178 u34 34) u98 98),Z570,Z570⟩,(R u91 Z1422 91),(R Z2696 u120 120),Z3810⟩,⟨⟨Z719,(R (R Z7646 u34 34) u98 98),Z719,Z719⟩,Z1622,(R u121 Z2973 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7798 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2011,Z3268,(R Z5503 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5848 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1033,Z7843,Z1033,Z1033⟩,(R (R Z2169 u98 98) u108 108),(R Z3314 u120 120)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z6993 u34 34) u98 98),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,Z1199,(R Z2482 u108 108),Z3591⟩,⟨⟨(R Z642 u5 5),(R (R Z7277 u44 44) u108 108),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1505,Z2827,Z3859⟩,⟨⟨Z757,(R (R Z7694 u34 34) u98 98),Z757,Z757⟩,Z1652,(R u57 Z3117 57),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6829 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1099 21),(R u37 Z2294 37),Z3372⟩,⟨⟨Z459,(R (R Z7061 u44 44) u108 108),Z459,Z459⟩,(R (R Z1251 u72 72) u120 120),(R (R Z2592 u82 82) u98 98),Z3665⟩,⟨⟨Z679,(R (R Z7377 u44 44) u108 108),Z679,Z679⟩,Z1546,Z2867,(R Z4107 u120 120)⟩,⟨⟨Z784,(R (R Z7742 u34 34) u98 98),Z784,Z784⟩,Z1854,Z3188,Z5089⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6868 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1115,Z2398,Z3445⟩,⟨⟨(R u27 Z520 27),(R (R Z7135 u34 34) u98 98),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u91 Z1387 91),Z2647,Z3746⟩,⟨⟨Z701,(R (R Z7468 u44 44) u108 108),Z701,Z701⟩,(R u91 Z1586 91),(R u121 Z2932 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z7759 u34 34) u98 98),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u102 (R u101 Z1940 101) 102),Z3247,Z5432⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6922 u34 34) u98 98),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u21 Z1163 21),Z2439,Z3521⟩,⟨⟨Z592,Z7196,Z592,Z592⟩,(R u91 Z1426 91),(R u37 Z2708 37),Z3816⟩,⟨⟨Z724,(R (R Z7650 u34 34) u98 98),Z724,Z724⟩,Z1628,(R u121 Z2979 121),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7810,(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3273,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5871 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u82 82),Z2207,Z3319⟩,⟨⟨Z406,(R (R Z6997 u34 34) u98 98),Z406,Z406⟩,Z1210,(R u57 Z2499 57),Z3602⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7301,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1511,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3873⟩,⟨⟨Z764,(R (R Z7713 u44 44) u108 108),Z764,Z764⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3138 121),(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),Z88,Z88⟩,(R u21 Z1103 21),Z2341,Z3378⟩,⟨⟨Z480,Z7110,Z480,Z480⟩,(R Z1330 u25 25),Z2613,Z3689⟩,⟨⟨Z683,(R (R Z7424 u34 34) u98 98),Z683,Z683⟩,Z1550,Z2871,Z4367⟩,⟨⟨(R Z799 u8 8),(R (R Z7747 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z1867 u98 98),Z3205,Z5115⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6878,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1144 u82 82) u85 85),Z2406,Z3465⟩,⟨⟨(R u91 Z544 91),(R (R Z7152 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1397 27),Z2652,Z3756⟩,⟨⟨Z705,(R (R Z7472 u44 44) u108 108),Z705,Z705⟩,(R u91 Z1596 91),(R u121 Z2942 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z7763 u34 34) u98 98),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u37 Z1961 37),(R Z3259 u123 123),(R Z5460 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6939 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1173,Z2449,Z3539⟩,⟨⟨Z603,(R (R Z7241 u44 44) u108 108),Z603,Z603⟩,(R u91 Z1430 91),Z2753,Z3823⟩,⟨⟨Z732,(R (R Z7670 u44 44) u108 108),Z732,Z732⟩,Z1640,(R Z3074 u59 59),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨Z989,(R (R Z7821 u44 44) u108 108),Z989,Z989⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),Z3279,(R Z5714 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6754 u34 34) u98 98),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u21 Z1051 21),(R (R Z2219 u108 108) u123 123),Z3326⟩,⟨⟨(R u1 Z417 1),(R (R Z7017 u44 44) u108 108),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1224 u8 8),Z2542,Z3616⟩,⟨⟨Z671,(R (R Z7353 u34 34) u98 98),Z671,Z671⟩,Z1517,(R (R Z2858 u103 103) u117 117),Z3883⟩,⟨⟨Z772,(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),Z772,Z772⟩,(R Z1788 u36 36),Z3166,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6845 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1107 18),(R Z2353 u38 38),Z3385⟩,⟨⟨Z499,Z7122,Z499,Z499⟩,(R (R Z1355 u82 82) u89 89),Z2626,Z3696⟩,⟨⟨Z687,(R (R Z7444 u34 34) u98 98),Z687,Z687⟩,(R u27 Z1559 27),Z2875,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z807,(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),Z807,Z807⟩,(R u37 Z1882 37),Z3211,(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6901,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1148,(R (R Z2429 u103 103) u109 109),Z3475⟩,⟨⟨(R u91 Z554 91),Z7160,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1401 27),(R Z2670 u36 36),Z3786⟩,⟨⟨Z710,Z7640,Z710,Z710⟩,Z1609,(R u57 Z2951 57),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z7767 u34 34) u98 98),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,(R u37 Z1971 37),Z3264,(R Z5468 u36 36)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6973,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1183,Z2464,Z3551⟩,⟨⟨(R Z614 u108 108),(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1494 u85 85) u89 89),(R Z2777 u38 38),Z3833⟩,⟨⟨Z742,Z7680,Z742,Z742⟩,Z1644,(R (R Z3099 u108 108) u123 123),(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨(R u18 Z1003 18),(R (R Z7825 u44 44) u108 108),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u57 Z2083 57),Z3283,Z5750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5784 u36 36) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,(R (R Z7831 u44 44) u108 108),Z1022,Z1022⟩,Z2124,Z3302⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6986,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R Z1196 u85 85),Z2476,Z3575⟩,⟨⟨Z634,(R (R Z7255 u34 34) u98 98),Z634,Z634⟩,Z1502,Z2807,Z3841⟩,⟨⟨Z753,(R (R Z7691 u34 34) u98 98),Z753,Z753⟩,Z1649,(R u57 Z3106 57),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6819 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1095,(R u37 Z2284 37),Z3352⟩,⟨⟨(R u65 Z443 65),Z7047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1248 u72 72),(R Z2588 u98 98),Z3649⟩,⟨⟨Z676,(R (R Z7359 u34 34) u98 98),Z676,Z676⟩,Z1536,Z2864,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z778,(R (R Z7739 u34 34) u98 98),Z778,Z778⟩,(R (R Z1817 u97 97) u103 103),Z3180,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6865 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1112 18),Z2388,Z3432⟩,⟨⟨Z511,(R (R Z7132 u34 34) u98 98),Z511,Z511⟩,(R u91 Z1379 91),(R Z2644 u123 123),Z3739⟩,⟨⟨Z698,(R (R Z7450 u34 34) u98 98),Z698,Z698⟩,(R u27 Z1571 27),(R u57 Z2926 57),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z819,(R (R Z7756 u34 34) u98 98),Z819,Z819⟩,(R u102 (R u101 Z1934 101) 102),Z3239,Z5221⟩⟩,⟨⟨⟨Z183,Z6911,Z183,Z183⟩,Z1158,Z2435,Z3510⟩,⟨⟨Z576,Z7182,Z576,Z576⟩,(R u91 Z1423 91),(R Z2698 u120 120),Z3811⟩,⟨⟨Z721,(R (R Z7647 u34 34) u98 98),Z721,Z721⟩,Z1623,(R u121 Z2974 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7801 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2019,Z3269,(R Z5504 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5849 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1034,Z7849,Z1034,Z1034⟩,Z2170,(R Z3315 u120 120)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R Z1200 u85 85),(R Z2483 u108 108),Z3595⟩,⟨⟨(R Z643 u5 5),Z7287,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1506,Z2829,Z3861⟩,⟨⟨Z758,(R (R Z7695 u34 34) u98 98),Z758,Z758⟩,Z1656,(R u57 Z3123 57),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6832 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u18 Z1100 18) 21),(R u37 Z2296 37),Z3373⟩,⟨⟨Z462,(R (R Z7072 u34 34) u98 98),Z462,Z462⟩,(R (R Z1252 u72 72) u120 120),(R (R Z2593 u82 82) u98 98),Z3666⟩,⟨⟨Z680,(R (R Z7378 u44 44) u108 108),Z680,Z680⟩,Z1547,Z2868,Z4131⟩,⟨⟨Z789,(R (R Z7743 u34 34) u98 98),Z789,Z789⟩,Z1863,Z3195,Z5090⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6870,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1135,Z2401,Z3446⟩,⟨⟨(R u27 Z522 27),(R (R Z7136 u34 34) u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1388 91),Z2648,Z3747⟩,⟨⟨Z702,(R (R Z7469 u44 44) u108 108),Z702,Z702⟩,(R u91 Z1590 91),(R u121 Z2933 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7760 u34 34) u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u102 (R u101 Z1941 101) 102),Z3251,Z5441⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6926,(R Z192 u72 72),(R Z192 u72 72)⟩,(R u21 Z1164 21),Z2443,Z3522⟩,⟨⟨Z593,(R (R Z7228 u34 34) u98 98),Z593,Z593⟩,(R u91 Z1427 91),(R u37 (R u21 Z2710 21) 37),Z3817⟩,⟨⟨Z726,(R (R Z7667 u44 44) u108 108),Z726,Z726⟩,Z1631,(R u121 Z2980 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7818 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2035 u8 8) u38 38),Z3274,(R Z5582 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6721 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1038 u82 82),Z2209,Z3321⟩,⟨⟨(R u1 Z408 1),(R (R Z6999 u34 34) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1212,(R u121 Z2516 121),Z3603⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7333 u34 34) u98 98),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1512,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3875⟩,⟨⟨Z765,(R (R Z7715 u44 44) u108 108),Z765,Z765⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z3144 121),(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6842 u34 34) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1104 21),Z2345,Z3380⟩,⟨⟨Z486,(R (R Z7111 u44 44) u108 108),Z486,Z486⟩,Z1345,(R Z2616 u59 59),Z3690⟩,⟨⟨Z684,(R (R Z7427 u44 44) u108 108),Z684,Z684⟩,Z1552,Z2872,(R Z4659 u120 120)⟩,⟨⟨(R Z801 u8 8),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R Z1868 u98 98) u108 108),Z3208,Z5116⟩⟩,⟨⟨⟨Z141,Z6879,Z141,Z141⟩,(R Z1145 u85 85),Z2414,Z3469⟩,⟨⟨(R u91 Z546 91),(R (R Z7153 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1398 27),Z2654,Z3757⟩,⟨⟨Z707,(R (R Z7473 u44 44) u108 108),Z707,Z707⟩,(R u91 Z1597 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R Z7764 u34 34) u98 98),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,(R u37 Z1962 37),(R Z3260 u123 123),Z5461⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6940,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1180,Z2450,Z3545⟩,⟨⟨Z605,Z7242,Z605,Z605⟩,Z1447,Z2755,Z3824⟩,⟨⟨Z733,(R (R Z7671 u44 44) u108 108),Z733,Z733⟩,Z1641,(R (R Z3075 u44 44) u59 59),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u18 Z992 18),(R (R Z7822 u44 44) u108 108),(R u18 Z992 18),(R u18 Z992 18)⟩,(R u57 Z2067 57),Z3280,(R Z5716 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6769 u34 34) u98 98),Z35,Z35⟩,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z2220 u108 108) u123 123),Z3327⟩,⟨⟨(R Z429 u25 25),(R (R Z7018 u44 44) u108 108),(R Z429 u25 25),(R Z429 u25 25)⟩,(R Z1225 u8 8),(R u18 Z2548 18),Z3620⟩,⟨⟨Z672,(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),Z672,Z672⟩,Z1524,Z2860,Z3891⟩,⟨⟨Z773,(R (R Z7735 u34 34) u98 98),Z773,Z773⟩,Z1799,Z3172,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6846 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1108 18),(R Z2354 u38 38),Z3386⟩,⟨⟨Z506,(R (R Z7128 u34 34) u98 98),Z506,Z506⟩,(R Z1356 u89 89),Z2627,Z3716⟩,⟨⟨Z688,(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),Z688,Z688⟩,(R u27 Z1560 27),Z2876,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z809,(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),Z809,Z809⟩,(R u37 Z1883 37),Z3219,Z5211⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6902,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u21 Z1150 21),(R (R Z2430 u103 103) u109 109),Z3489⟩,⟨⟨(R u91 Z555 91),Z7167,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1402 27),(R Z2673 u36 36),Z3787⟩,⟨⟨Z711,(R (R Z7643 u34 34) u98 98),Z711,Z711⟩,Z1614,(R u57 Z2952 57),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7768 u34 34) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1972 37),Z3265,(R (R Z5469 u36 36) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z6975 u44 44) u108 108),Z300,Z300⟩,Z1184,Z2465,Z3564⟩,⟨⟨(R Z615 u108 108),(R (R Z7251 u34 34) u98 98),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1495 u85 85) u89 89),(R Z2778 u38 38),Z3835⟩,⟨⟨Z744,Z7682,Z744,Z744⟩,Z1645,(R Z3100 u123 123),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u18 Z1005 18),(R (R Z7826 u44 44) u108 108),(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u121 Z2093 121),Z3285,(R Z5774 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5785 u36 36) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,(R (R Z7832 u44 44) u108 108),Z1025,Z1025⟩,(R (R Z2164 u98 98) u108 108),Z3303⟩,⟨⟨(R Z326 u5 5),Z6989,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1197 u85 85),Z2477,Z3579⟩,⟨⟨Z637,(R (R Z7272 u44 44) u108 108),Z637,Z637⟩,Z1503,Z2813,Z3854⟩,⟨⟨Z754,(R (R Z7692 u34 34) u98 98),Z754,Z754⟩,Z1650,(R u57 Z3111 57),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z6822 u44 44) u108 108),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u21 (R u18 Z1096 18) 21),(R u37 Z2285 37),Z3353⟩,⟨⟨(R u65 Z447 65),Z7050,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1249 u120 120),(R (R Z2590 u82 82) u98 98),Z3661⟩,⟨⟨Z677,(R (R Z7360 u34 34) u98 98),Z677,Z677⟩,Z1541,Z2865,(R (R (R Z4035 u8 8) u72 72) u120 120)⟩,⟨⟨Z781,(R (R Z7740 u34 34) u98 98),Z781,Z781⟩,Z1850,Z3181,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6866 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1113 18),Z2389,Z3441⟩,⟨⟨(R u27 Z515 27),(R (R Z7133 u34 34) u98 98),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u91 Z1380 91),(R Z2645 u123 123),Z3742⟩,⟨⟨Z699,(R (R Z7451 u34 34) u98 98),Z699,Z699⟩,(R u91 Z1584 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z822,(R (R Z7757 u34 34) u98 98),Z822,Z822⟩,(R u102 (R u101 Z1935 101) 102),Z3245,(R (R Z5378 u36 36) u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6917,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u21 Z1160 21),Z2437,Z3517⟩,⟨⟨Z582,(R (R Z7192 u34 34) u98 98),Z582,Z582⟩,(R u91 Z1424 91),(R Z2699 u120 120),Z3813⟩,⟨⟨Z722,(R (R Z7648 u34 34) u98 98),Z722,Z722⟩,Z1626,(R u121 Z2976 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7802 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2032 u36 36) u38 38),Z3270,(R Z5505 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z5869 u120 120),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1035,Z7850,Z1035,Z1035⟩,(R (R Z2193 u44 44) u59 59),(R Z3316 u120 120)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z6995 u34 34) u98 98),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,Z1201,(R Z2484 u108 108),Z3596⟩,⟨⟨Z647,(R (R Z7297 u34 34) u98 98),Z647,Z647⟩,Z1507,Z2830,Z3866⟩,⟨⟨Z759,(R (R Z7705 u44 44) u108 108),Z759,Z759⟩,Z1657,(R u57 Z3124 57),(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6839 u34 34) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u18 Z1101 18) 21),Z2299,Z3375⟩,⟨⟨Z466,(R (R Z7075 u44 44) u108 108),Z466,Z466⟩,(R (R Z1253 u72 72) u120 120),Z2594,Z3668⟩,⟨⟨Z681,(R (R Z7380 u44 44) u108 108),Z681,Z681⟩,Z1548,Z2869,Z4327⟩,⟨⟨Z790,(R (R Z7744 u34 34) u98 98),Z790,Z790⟩,(R (R Z1865 u98 98) u108 108),Z3197,Z5091⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6871,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1136,Z2403,Z3447⟩,⟨⟨(R u27 Z531 27),(R (R Z7138 u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1390 91),Z2649,Z3749⟩,⟨⟨Z703,(R (R Z7470 u44 44) u108 108),Z703,Z703⟩,(R u91 Z1591 91),(R u121 Z2939 121),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7761 u34 34) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1959 37),Z3257,Z5443⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6934,(R Z193 u72 72),(R Z193 u72 72)⟩,Z1167,Z2444,Z3524⟩,⟨⟨Z596,(R (R Z7231 u44 44) u108 108),Z596,Z596⟩,(R u91 Z1428 91),(R u37 (R u21 Z2716 21) 37),Z3818⟩,⟨⟨Z728,(R (R Z7668 u44 44) u108 108),Z728,Z728⟩,Z1635,(R u121 Z2981 121),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z7819 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3275,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6738 u34 34) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u82 82),Z2211,Z3322⟩,⟨⟨(R u1 Z411 1),(R (R Z7002 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,(R u121 Z2529 121),Z3613⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7343 u34 34) u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1513,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3876⟩,⟨⟨Z768,(R (R Z7716 u44 44) u108 108),Z768,Z768⟩,Z1765,(R (R Z3155 u109 109) u117 117),(R (R (R Z4885 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6843 u34 34) u98 98),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1105 21),(R Z2350 u38 38),Z3382⟩,⟨⟨Z488,Z7116,Z488,Z488⟩,Z1352,Z2621,Z3691⟩,⟨⟨Z685,(R (R Z7434 u34 34) u98 98),Z685,Z685⟩,(R u27 Z1554 27),Z2873,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1879 37),Z3209,(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6891 u34 34) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R Z1146 u82 82) u85 85),Z2415,Z3470⟩,⟨⟨(R u91 Z548 91),(R (R Z7154 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1399 27),Z2658,Z3763⟩,⟨⟨Z708,(R (R Z7633 u34 34) u98 98),Z708,Z708⟩,(R u91 Z1598 91),(R u57 Z2949 57),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z905 u17 17) 18),(R (R Z7765 u34 34) u98 98),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,(R u37 Z1969 37),(R Z3262 u123 123),Z5462⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6971,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,Z1181,Z2451,Z3546⟩,⟨⟨Z608,(R (R Z7248 u34 34) u98 98),Z608,Z608⟩,(R u21 Z1455 21),Z2764,Z3825⟩,⟨⟨Z734,(R (R Z7672 u44 44) u108 108),Z734,Z734⟩,Z1642,Z3089,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u18 Z1001 18),(R (R Z7823 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u57 Z2076 57),Z3281,(R Z5734 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6776,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z2221 u108 108) u123 123),Z3331⟩,⟨⟨(R u65 Z434 65),(R (R Z7020 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1227 u8 8),(R u18 Z2554 18),Z3642⟩,⟨⟨Z673,(R (R Z7356 u34 34) u98 98),Z673,Z673⟩,Z1526,Z2861,(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z774,(R (R Z7736 u34 34) u98 98),Z774,Z774⟩,(R (R Z1812 u97 97) u103 103),Z3173,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6847 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1109,Z2367,Z3390⟩,⟨⟨Z507,(R (R Z7129 u34 34) u98 98),Z507,Z507⟩,(R (R Z1357 u82 82) u89 89),Z2630,Z3718⟩,⟨⟨Z689,(R (R Z7447 u34 34) u98 98),Z689,Z689⟩,(R u27 Z1564 27),Z2877,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z810,(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),Z810,Z810⟩,(R u37 Z1885 37),Z3231,(R Z5212 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6906,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u21 Z1151 21),(R (R Z2432 u103 103) u109 109),Z3491⟩,⟨⟨(R u91 Z557 91),Z7173,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1404 27),Z2681,Z3792⟩,⟨⟨Z713,(R (R Z7644 u34 34) u98 98),Z713,Z713⟩,Z1618,(R u57 Z2955 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨(R u27 Z945 27),(R (R Z7776 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1973 37),Z3266,(R Z5470 u36 36)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6979,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1193,Z2469,Z3566⟩,⟨⟨(R Z617 u108 108),(R (R Z7252 u34 34) u98 98),(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1499 u85 85) u89 89),(R Z2779 u38 38),Z3837⟩,⟨⟨Z747,Z7683,Z747,Z747⟩,Z1646,(R (R Z3101 u108 108) u123 123),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1008,(R (R Z7828 u44 44) u108 108),Z1008,Z1008⟩,(R u121 Z2106 121),Z3288,(R (R Z5775 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5787 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,Z7835,Z1032,Z1032⟩,(R (R Z2165 u98 98) u108 108),(R Z3311 u120 120)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6992 u34 34) u98 98),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R Z1198 u85 85),Z2481,Z3589⟩,⟨⟨(R Z640 u5 5),(R (R Z7275 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1504,Z2819,Z3858⟩,⟨⟨Z755,(R (R Z7693 u34 34) u98 98),Z755,Z755⟩,Z1651,(R u57 Z3112 57),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z6823,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u21 Z1098 21),(R u37 Z2291 37),Z3359⟩,⟨⟨(R Z455 u89 89),(R (R Z7058 u34 34) u98 98),(R Z455 u89 89),(R Z455 u89 89)⟩,(R (R Z1250 u72 72) u120 120),(R (R Z2591 u82 82) u98 98),Z3663⟩,⟨⟨Z678,(R (R Z7361 u34 34) u98 98),Z678,Z678⟩,Z1545,Z2866,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z783,(R (R (R (R Z7741 u34 34) u44 44) u98 98) u108 108),Z783,Z783⟩,Z1851,Z3186,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6867 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1114 18),Z2392,Z3443⟩,⟨⟨(R u27 Z518 27),(R (R Z7134 u34 34) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1381 91),(R Z2646 u123 123),Z3743⟩,⟨⟨Z700,(R (R Z7452 u34 34) u98 98),Z700,Z700⟩,(R u91 Z1585 91),(R u121 Z2931 121),(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z824 u72 72),(R (R Z7758 u34 34) u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u102 (R u101 Z1939 101) 102),Z3246,Z5431⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6921,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u21 Z1162 21),Z2438,Z3519⟩,⟨⟨(R Z588 u44 44),(R (R Z7195 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1425 91),(R u37 Z2703 37),Z3814⟩,⟨⟨Z723,(R (R Z7649 u34 34) u98 98),Z723,Z723⟩,Z1627,(R u121 Z2978 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7806,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3271,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5870 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u82 82),Z7851,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6996 u34 34) u98 98),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1206,(R u57 Z2490 57),Z3598⟩,⟨⟨Z650,(R (R Z7300 u44 44) u108 108),Z650,Z650⟩,Z1508,Z2850,Z3868⟩,⟨⟨Z761,(R (R Z7712 u44 44) u108 108),Z761,Z761⟩,Z1658,(R u121 Z3132 121),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z6840 u34 34) u98 98),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,(R u21 (R u18 Z1102 18) 21),Z2329,Z3376⟩,⟨⟨Z475,(R (R Z7108 u34 34) u98 98),Z475,Z475⟩,(R u18 Z1324 18),Z2600,Z3670⟩,⟨⟨Z682,(R (R Z7381 u44 44) u108 108),Z682,Z682⟩,Z1549,Z2870,(R Z4355 u120 120)⟩,⟨⟨Z796,(R (R Z7746 u34 34) u98 98),Z796,Z796⟩,(R (R Z1866 u98 98) u108 108),Z3199,(R Z5098 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6876,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1143 u82 82) u85 85),Z2404,Z3463⟩,⟨⟨(R u91 Z541 91),Z7140,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2651,Z3750⟩,⟨⟨Z704,(R (R Z7471 u44 44) u108 108),Z704,Z704⟩,(R u91 Z1592 91),(R u121 Z2940 121),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z7762 u34 34) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1960 37),(R Z3258 u123 123),Z5452⟩⟩,⟨⟨⟨Z247,(R (R Z6936 u34 34) u98 98),Z247,Z247⟩,Z1168,Z2445,Z3525⟩,⟨⟨Z602,(R (R Z7238 u34 34) u98 98),Z602,Z602⟩,(R u91 Z1429 91),(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨⟨Z729,(R (R Z7669 u44 44) u108 108),Z729,Z729⟩,Z1636,(R u121 Z2982 121),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7820 u44 44) u108 108),Z985,Z985⟩,(R u102 Z2048 102),Z3277,(R (R Z5713 u36 36) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6745,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u82 82),Z2214,Z3323⟩,⟨⟨(R u1 Z415 1),(R (R Z7016 u44 44) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1222 u8 8),Z2541,Z3614⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7346 u44 44) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1514,(R (R Z2857 u103 103) u120 120),Z3881⟩,⟨⟨Z770,(R (R Z7717 u44 44) u108 108),Z770,Z770⟩,(R Z1787 u36 36),Z3158,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6844 u34 34) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1106 18),(R Z2351 u38 38),Z3384⟩,⟨⟨Z496,(R (R Z7118 u34 34) u98 98),Z496,Z496⟩,(R (R Z1354 u82 82) u89 89),Z2623,Z3694⟩,⟨⟨Z686,(R (R Z7437 u44 44) u108 108),Z686,Z686⟩,(R u27 Z1558 27),Z2874,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z804,(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),Z804,Z804⟩,(R u37 Z1880 37),Z3210,Z5127⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6899,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R Z1147 u82 82),Z2427,Z3472⟩,⟨⟨(R u91 Z550 91),(R (R Z7155 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1400 27),Z2660,Z3780⟩,⟨⟨Z709,(R (R Z7636 u44 44) u108 108),Z709,Z709⟩,Z1606,(R u57 Z2950 57),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z7766 u34 34) u98 98),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,(R u37 Z1970 37),(R Z3263 u123 123),(R Z5467 u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6972 u34 34) u98 98),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1182,Z2455,Z3550⟩,⟨⟨(R Z613 u108 108),(R (R Z7249 u34 34) u98 98),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1470 u25 25),(R Z2776 u38 38),Z3830⟩,⟨⟨Z739,Z7674,Z739,Z739⟩,Z1643,Z3096,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u18 Z1002 18),(R (R Z7824 u44 44) u108 108),(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R u57 Z2080 57),Z3282,(R Z5747 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6783 u34 34) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1066 u5 5) 21),(R u37 Z2278 37),Z3341⟩,⟨⟨(R u65 Z437 65),(R (R Z7021 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R u18 Z2559 18),Z3644⟩,⟨⟨Z674,(R (R Z7357 u34 34) u98 98),Z674,Z674⟩,Z1529,Z2862,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z776,(R (R Z7737 u34 34) u98 98),Z776,Z776⟩,(R (R Z1813 u97 97) u103 103),Z3174,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6863 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1110,(R u102 Z2370 102),Z3403⟩,⟨⟨Z508,(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),Z508,Z508⟩,(R (R Z1358 u82 82) u89 89),Z2639,Z3719⟩,⟨⟨Z690,(R (R Z7448 u34 34) u98 98),Z690,Z690⟩,(R u27 Z1565 27),Z2878,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z813,(R (R Z7754 u34 34) u98 98),Z813,Z813⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3233 u59 59),Z5217⟩⟩,⟨⟨⟨Z175,(R (R Z6907 u34 34) u98 98),Z175,Z175⟩,(R u21 Z1152 21),(R Z2433 u103 103),Z3495⟩,⟨⟨Z565,Z7177,Z565,Z565⟩,(R u91 Z1421 91),(R Z2695 u120 120),Z3799⟩,⟨⟨Z714,(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),Z714,Z714⟩,Z1620,(R u57 Z2956 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7797 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1974 37),Z3267,(R Z5472 u36 36)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6982 u34 34) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1194,Z2470,Z3572⟩,⟨⟨Z618,(R (R Z7253 u34 34) u98 98),Z618,Z618⟩,Z1500,(R (R Z2801 u117 117) u120 120),Z3839⟩,⟨⟨Z751,(R (R Z7688 u34 34) u98 98),Z751,Z751⟩,Z1647,(R (R Z3102 u108 108) u123 123),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨⟨Z1014,(R (R Z7829 u44 44) u108 108),Z1014,Z1014⟩,(R (R Z2112 u97 97) u109 109),Z3291,(R Z5776 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18845 ok18845)
